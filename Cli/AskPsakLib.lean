import HalachaLib

/-!
# `Cli.AskPsak` — Zero-Dependency Deterministic *Halacha* Query & Receipt CLI

Evaluates structured Yoreh De'ah scenarios (`siman87`, `siman88`, `siman92`, `siman95`) and
built-in presets (`--preset <name>`), emitting proof-carrying 4-part `PsakReceipt`s
in Markdown (`--format md`, default) or canonical Schema v1 JSON (`--format json`).

Also provides `--smoke` for CI verification of all 9 built-in presets across
Simanim 66, 79, 81, 87, 88, 92, 95, 96, 98–101, 103, and Multi-Siman `Pipelines.CompoundPsak`.
-/

namespace Cli.AskPsak

open HalachaLib
open HalachaLib.Pipelines.BaselineKashrus
open HalachaLib.YorehDeah.Siman87
open HalachaLib.YorehDeah.Siman88
open HalachaLib.YorehDeah.Siman92
open HalachaLib.Pipelines.PotBitul
open HalachaLib.Pipelines.UtensilTransfer
open HalachaLib.Pipelines.CompoundPsak

/-! ## Output Format & Minimal JSON Escaping for Diff Wrapper -/

inductive OutputFormat where
  | md
  | json
  deriving DecidableEq, Repr

private def parseFormat (s : String) : Except String OutputFormat :=
  match s with
  | "md" | "markdown" => .ok .md
  | "json"            => .ok .json
  | other             => .error s!"Invalid --format '{other}' (expected: md | json)"

private def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _  => 'f'

private def jsonEscapeChar (c : Char) : String :=
  match c with
  | '"'  => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _    =>
    let n := c.toNat
    if n < 0x20 then
      String.ofList ['\\', 'u', '0', '0', hexDigit (n / 16), hexDigit (n % 16)]
    else
      String.singleton c

private def jsonStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map jsonEscapeChar) ++ "\""

private def jsonArr (items : List String) : String :=
  "[" ++ String.intercalate ", " items ++ "]"

private def renderDiffJson (base head : PsakReceipt) (d : ReceiptDiff) : String :=
  let pairArr := d.firstDivergingRules.map fun p =>
    "{" ++ s!"\"base_rule\": {jsonStr p.1}, \"head_rule\": {jsonStr p.2}" ++ "}"
  "{" ++
    s!"\"kind\": \"receipt_diff\", " ++
    s!"\"base_title\": {jsonStr d.baseTitle}, " ++
    s!"\"head_title\": {jsonStr d.headTitle}, " ++
    s!"\"has_changes\": {if d.hasChanges then "true" else "false"}, " ++
    s!"\"status_changes\": {jsonArr (d.statusChanges.map jsonStr)}, " ++
    s!"\"added_disputes\": {jsonArr (d.addedDisputes.map jsonStr)}, " ++
    s!"\"removed_disputes\": {jsonArr (d.removedDisputes.map jsonStr)}, " ++
    s!"\"added_findings\": {jsonArr (d.addedFindings.map jsonStr)}, " ++
    s!"\"removed_findings\": {jsonArr (d.removedFindings.map jsonStr)}, " ++
    s!"\"boundary_changes\": {jsonArr (d.boundaryChanges.map jsonStr)}, " ++
    s!"\"scope_changes\": {jsonArr (d.scopeChanges.map jsonStr)}, " ++
    s!"\"taint_changes\": {jsonArr (d.taintChanges.map jsonStr)}, " ++
    s!"\"first_diverging_rules\": {jsonArr pairArr}, " ++
    s!"\"base\": {base.renderJson}, " ++
    s!"\"head\": {head.renderJson}" ++
  "}"

private def renderReceipt (fmt : OutputFormat) (r : PsakReceipt) : String :=
  match fmt with
  | .md   => r.renderMarkdown
  | .json => r.renderJson

/-! ## Shared Primitive Parsers -/

private def parseBoolFlag (flag val : String) : Except String Bool :=
  match val with
  | "true" | "yes" | "1"  => .ok true
  | "false" | "no" | "0"  => .ok false
  | other                 => .error s!"Invalid boolean for {flag}: '{other}' (expected: true | false)"

private def parseNatFlag (flag val : String) : Except String Nat :=
  match val.toNat? with
  | some n => .ok n
  | none   => .error s!"Invalid non-negative integer for {flag}: '{val}'"

private def parseRulingContext (val : String) : Except String RulingContext :=
  match val with
  | "lchatchila" => .ok .lchatchila
  | "bdieved"    => .ok .bdieved
  | other        => .error s!"Invalid --ctx '{other}' (expected: lchatchila | bdieved)"

private def parseMappingStatus (val : String) : Except String MetziusMappingStatus :=
  match val with
  | "exact"     | "exact_geder"           => .ok .exactGeder
  | "justified" | "justified_abstraction" => .ok .justifiedAbstraction
  | "safek"     | "contested_safek"       => .ok .contestedSafek
  | other =>
    .error s!"Invalid --map status '{other}' (expected: exact | justified | safek)"

/-- Parse `--map "userDetail|mappedGeder|<exact|justified|safek>|justification"`. -/
private def parseMetziusMapping (raw : String) : Except String MetziusMapping :=
  match raw.splitOn "|" with
  | userDetail :: mappedGeder :: statusStr :: rest =>
    match rest with
    | [] =>
      .error s!"Invalid --map '{raw}': missing justification (expected 4 pipe-separated fields: userDetail|mappedGeder|exact/justified/safek|justification)"
    | _ => do
      let st ← parseMappingStatus statusStr
      let justification := String.intercalate "|" rest
      pure { userDetail := userDetail, mappedGeder := mappedGeder, status := st, justification := justification }
  | _ =>
    .error s!"Invalid --map '{raw}' (expected 4 pipe-separated fields: userDetail|mappedGeder|exact/justified/safek|justification)"

/-! ## Built-in Presets (9 Scenarios) -/

inductive PresetOutput where
  | single (receipt : PsakReceipt)
  | diff (base head : PsakReceipt)

private def evalPreset (name : String) : Except String PresetOutput :=
  match name with
  | "egg-meorah-bgidin" =>
    let egg : UnlaidEggState := { hasWhite := true, hasHardShell := true, attachedToGidin := true }
    let mix : FoodMixture :=
      ⟨⟨.ofTahor, .eggUnlaid egg, .kosher⟩, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
    let mapping : MetziusMapping :=
      { userDetail := "unlaid egg with white + hard shell still attached to hen's sinews (מעורה בגידין)"
        mappedGeder := "UnlaidEggState { hasWhite := true, hasHardShell := true, attachedToGidin := true }"
        status := .exactGeder
        justification := "Explicit SA YD 87:5 Machlokes: Mechaber permits complete egg (white + yolk) even while me'orah b'gidin, whereas Shach (s.k. 10) & Taz/Maharshal (s.k. 6) forbid eating with milk D'Rabbanan even b'dieved" }
    let r := (evalSiman87Receipt
      "YD 87:5 — Unlaid Egg Attached to Sinews (Me'orah B'Gidin, White + Yolk) Eaten Cold with Cow Milk"
      mix (.eat .cold)).withMetziusMappings [mapping]
    .ok (.single r)
  | "egg-soft-shell" =>
    let egg : UnlaidEggState := { hasWhite := true, hasHardShell := false, attachedToGidin := false }
    let mix : FoodMixture :=
      ⟨⟨.ofTahor, .eggUnlaid egg, .kosher⟩, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
    let mapping : MetziusMapping :=
      { userDetail := "detached unlaid egg with white + yolk but soft membrane (no hard shell)"
        mappedGeder := "UnlaidEggState { hasWhite := true, hasHardShell := false, attachedToGidin := false }"
        status := .exactGeder
        justification := "Explicit SA YD 87:5 vs. Shach (s.k. 10) Machlokes (detached soft-shelled egg forbidden l'chatchila per Shach vs. permitted per Mechaber)" }
    let r := (evalSiman87Receipt
      "YD 87:5 — Detached Soft-Shelled Unlaid Egg Eaten with Cow Milk (L'Chatchila)"
      mix (.eat .cold)).withMetziusMappings [mapping]
    .ok (.single r)
  | "almond-milk-diff" =>
    let almondNo  : FoodMixture := ⟨⟨.behemahTehorah .shor, .flesh, .kosher⟩, .pareveSubstitute, false, .lchatchila⟩
    let almondYes : FoodMixture := { almondNo with hasHeker := true }
    let rNo  := evalSiman87Receipt "Rema YD 87:3 — Beef in Almond Milk WITHOUT Visible Almonds (No Heker)" almondNo (.eat (.cooked .fire))
    let rYes := evalSiman87Receipt "Rema YD 87:3 — Beef in Almond Milk WITH Visible Almonds (Heker)" almondYes (.eat (.cooked .fire))
    .ok (.diff rNo rYes)
  | "chalav-zachar" =>
    let mix : FoodMixture :=
      ⟨⟨.behemahTehorah .shor, .flesh, .kosher⟩, .maleAnimalMilk (.behemahTehorah .shor), false, .bdieved⟩
    let r := evalSiman87Receipt
      "SA & Rema YD 87:6 — Beef Cooked in Male Cow Milk (Chalav Zachar)"
      mix (.eat (.cooked .fire))
    .ok (.single r)
  | "rennet-safek" =>
    let r := evalSiman87RennetReceipt
      "SA, Rema, Shach & Taz YD 87:11 — Neveilah Rennet + Permitted Coagulant (Safek Sufficiency, 60x Met)"
      .forbiddenStomachSkinNeveilah 1000 10 true .safek
    .ok (.single r)
  | "table-heker" =>
    let sc : TableScenario :=
      { role := .eatingTable
        meat := .kosherLivestock
        dairy := .dairy
        diners := .twoAcquainted
        heker := .unusualDrinkingVesselUsed
        shared := {} }
    let r := evalSiman88Receipt
      "SA, Rema, Shach (s.k. 6) & Bach YD 88:2 — Two Acquainted Diners With Unusual Drinking Vessel Heker"
      sc
    .ok (.single r)
  | "chanan-window" =>
    let sc : ChananDropScenario :=
      { dropKind := .otherTorahIssur, dropVol := 2, pieceVol := 50,
        restOfPotVol := 1000, stirredOrCovered := false, hefsedMerubah := false }
    let r := evalChananReceipt
      "SA & Rema YD 92:4 — Chanan Divergence Window (2mL Drop on 50mL Piece in 1000mL Unstirred Pot)"
      sc
    .ok (.single r)
  | "nat-bar-nat-charif" =>
    let cleanDairyPot : Utensil := ⟨.dairy, true, false⟩
    let r := evalNatBarNatReceipt
      "SA & Rema YD 95:2 / 96:4 — Sharp Onion (Davar Charif) Cooked in Clean Ben Yomo Dairy Pot Eaten with Meat"
      cleanDairyPot true .meat .lchatchila false
    .ok (.single r)
  | "compound-kitchen" =>
    let beefOatHeker : FoodMixture :=
      ⟨⟨.behemahTehorah .shor, .flesh, .kosher⟩, .pareveSubstitute, true, .lchatchila⟩
    let cleanDairyPot : Utensil := ⟨.dairy, true, false⟩
    let oatMapping : MetziusMapping :=
      { userDetail := "commercial oat milk served with visible carton/oats"
        mappedGeder := "MilkSubstance.pareveSubstitute with hasHeker := true (Rema YD 87:3)"
        status := .justifiedAbstraction
        justification := "Plant-based pareve milk substitute mapped analogously to Rema YD 87:3 almond milk with visible Heker" }
    let sc : KitchenScenario :=
      { siman87 := some (beefOatHeker, .eat (.cooked .fire))
        natBarNat := some (cleanDairyPot, false, .meat, .lchatchila)
        metziusMappings := [oatMapping] }
    let r := evalCompoundKitchenReceipt
      "Compound Kitchen (YD 87:3 Oat Milk + YD 95:2 Clean Ben Yomo Dairy Utensil)"
      sc
    .ok (.single r)
  | other =>
    .error s!"Unknown preset '{other}'. Available presets: egg-meorah-bgidin, egg-soft-shell, almond-milk-diff, chalav-zachar, rennet-safek, table-heker, chanan-window, nat-bar-nat-charif, compound-kitchen"

private def renderPreset (fmt : OutputFormat) : PresetOutput → String
  | .single r => renderReceipt fmt r
  | .diff base head =>
    let d := diffReceipts base head
    match fmt with
    | .md   => d.renderMarkdown
    | .json => renderDiffJson base head d

/-! ## `siman87` Subcommand -/

private structure Siman87Opts where
  title            : String := "Siman 87 Structured Query"
  meatKind         : AnimalKind := .behemahTehorah .shor
  meatKindExplicit : Bool := false
  meatStatus       : ShechitaStatus := .kosher
  meatPartTag      : String := "flesh"
  hasWhite         : Bool := true
  hasHardShell     : Bool := true
  attachedToGidin  : Bool := false
  eggFlagsExplicit : Bool := false
  milk             : MilkSubstance := .liveAnimalMilk (.behemahTehorah .shor) false
  milkStatus       : ShechitaStatus := .kosher
  action           : MixtureAction := .eat (.cooked .fire)
  ctx              : RulingContext := .lchatchila
  heker            : Bool := false
  mappings         : List MetziusMapping := []
  format           : OutputFormat := .md

private def parseShechitaStatus (flag val : String) : Except String ShechitaStatus :=
  match val with
  | "kosher" | "shechutah" => .ok .kosher
  | "neveilah"             => .ok .neveilah
  | "treifah"              => .ok .treifah
  | other => .error s!"Invalid {flag} '{other}' (expected: kosher | neveilah | treifah)"

private def parseMeatKind (val : String) : Except String (AnimalKind × Option ShechitaStatus) :=
  match val with
  | "cow" | "beef"                   => .ok (.behemahTehorah .shor, none)
  | "sheep"                          => .ok (.behemahTehorah .seh, none)
  | "goat"                           => .ok (.behemahTehorah .ez, none)
  | "cow_neveilah" | "beef_neveilah" => .ok (.behemahTehorah .shor, some .neveilah)
  | "sheep_neveilah"                 => .ok (.behemahTehorah .seh, some .neveilah)
  | "goat_neveilah"                  => .ok (.behemahTehorah .ez, some .neveilah)
  | "nonkosher"                      => .ok (.behemahTemeah, none)
  | "chayah"                         => .ok (.chayahTehorah, none)
  | "poultry"                        => .ok (.ofTahor, none)
  | "fish"                           => .ok (.dagTahor, none)
  | "locust"                         => .ok (.chagavTahor, none)
  | "human"                          => .ok (.human, none)
  | other =>
    .error s!"Invalid --meat-kind '{other}' (expected: cow | sheep | goat | nonkosher | chayah | poultry | fish | locust | human; combine with --meat-status kosher|neveilah|treifah)"

private def applyMilkStatus (sh : ShechitaStatus) : MilkSubstance → MilkSubstance
  | .liveAnimalMilk src mom _ => .liveAnimalMilk src mom sh
  | .deadAnimalMilk src _     => .deadAnimalMilk src sh
  | .maleAnimalMilk src _     => .maleAnimalMilk src sh
  | .rawWheyNesiuvai          => .rawWheyNesiuvai
  | .boiledClearWheyWater     => .boiledClearWheyWater
  | .stomachMilkTzalul        => .stomachMilkTzalul
  | .stomachMilkKarush        => .stomachMilkKarush
  | .pareveSubstitute         => .pareveSubstitute

private def validateMeatPartTag (val : String) : Except String String :=
  match val with
  | "flesh" | "shalil" | "structural" | "blood"
  | "egg_finished" | "egg_yolk_only" | "egg_unlaid" => .ok val
  | other => .error s!"Invalid --meat-part '{other}' (expected: flesh | shalil | structural | blood | egg_finished | egg_yolk_only | egg_unlaid)"

private def buildAnimalPart (o : Siman87Opts) : AnimalPart :=
  match o.meatPartTag with
  | "flesh"         => .flesh
  | "shalil"        => .shalilFetus
  | "structural"    => .nonFleshStructural
  | "blood"         => .blood
  | "egg_finished"  => .eggFinished
  | "egg_yolk_only" => .eggUnfinishedYolkOnly
  | "egg_unlaid"    => .eggUnlaid ⟨o.hasWhite, o.hasHardShell, o.attachedToGidin⟩
  | _               => .flesh

private def parseMilk (val : String) : Except String MilkSubstance :=
  match val with
  | "cow"            => .ok (.liveAnimalMilk (.behemahTehorah .shor) false)
  | "sheep"          => .ok (.liveAnimalMilk (.behemahTehorah .seh) false)
  | "goat"           => .ok (.liveAnimalMilk (.behemahTehorah .ez) false)
  | "chayah"         => .ok (.liveAnimalMilk .chayahTehorah false)
  | "nonkosher"      => .ok (.liveAnimalMilk .behemahTemeah false)
  | "human"          => .ok (.liveAnimalMilk .human false)
  | "dead_cow"       => .ok (.deadAnimalMilk (.behemahTehorah .shor))
  | "male_cow"       => .ok (.maleAnimalMilk (.behemahTehorah .shor))
  | "raw_whey"       => .ok .rawWheyNesiuvai
  | "boiled_whey"    => .ok .boiledClearWheyWater
  | "stomach_tzalul" => .ok .stomachMilkTzalul
  | "stomach_karush" => .ok .stomachMilkKarush
  | "pareve_sub"     => .ok .pareveSubstitute
  | other            => .error s!"Invalid --milk '{other}' (expected: cow | sheep | goat | chayah | nonkosher | human | dead_cow | male_cow | raw_whey | boiled_whey | stomach_tzalul | stomach_karush | pareve_sub)"

private def parseAction (val : String) : Except String MixtureAction :=
  match val with
  | "cook_fire"          => .ok (.cook .fire)
  | "cook_smoked"        => .ok (.cook .smoked)
  | "cook_hotsprings"    => .ok (.cook .hotSprings)
  | "eat_cold"           => .ok (.eat .cold)
  | "eat_fire"           => .ok (.eat (.cooked .fire))
  | "eat_smoked"         => .ok (.eat (.cooked .smoked))
  | "eat_hotsprings"     => .ok (.eat (.cooked .hotSprings))
  | "benefit_cold"       => .ok (.benefit .cold)
  | "benefit_fire"       => .ok (.benefit (.cooked .fire))
  | "benefit_smoked"     => .ok (.benefit (.cooked .smoked))
  | "benefit_hotsprings" => .ok (.benefit (.cooked .hotSprings))
  | other                => .error s!"Invalid --action '{other}' (expected: cook_fire | cook_smoked | cook_hotsprings | eat_cold | eat_fire | eat_smoked | eat_hotsprings | benefit_cold | benefit_fire | benefit_smoked | benefit_hotsprings)"

private def parseSiman87Args : List String → Siman87Opts → Except String Siman87Opts
  | [], opts => .ok opts
  | "--title" :: val :: rest, opts =>
    parseSiman87Args rest { opts with title := val }
  | "--meat-kind" :: val :: rest, opts => do
    let (k, sh?) ← parseMeatKind val
    let st := sh?.getD opts.meatStatus
    parseSiman87Args rest { opts with meatKind := k, meatStatus := st, meatKindExplicit := true }
  | "--meat-status" :: val :: rest, opts => do
    let st ← parseShechitaStatus "--meat-status" val
    parseSiman87Args rest { opts with meatStatus := st }
  | "--meat-part" :: val :: rest, opts => do
    let p ← validateMeatPartTag val
    parseSiman87Args rest { opts with meatPartTag := p }
  | "--has-white" :: val :: rest, opts => do
    let b ← parseBoolFlag "--has-white" val
    parseSiman87Args rest { opts with hasWhite := b, eggFlagsExplicit := true }
  | "--has-hard-shell" :: val :: rest, opts => do
    let b ← parseBoolFlag "--has-hard-shell" val
    parseSiman87Args rest { opts with hasHardShell := b, eggFlagsExplicit := true }
  | "--attached-to-gidin" :: val :: rest, opts => do
    let b ← parseBoolFlag "--attached-to-gidin" val
    parseSiman87Args rest { opts with attachedToGidin := b, eggFlagsExplicit := true }
  | "--milk" :: val :: rest, opts => do
    let m ← parseMilk val
    parseSiman87Args rest { opts with milk := m }
  | "--milk-status" :: val :: rest, opts => do
    let st ← parseShechitaStatus "--milk-status" val
    parseSiman87Args rest { opts with milkStatus := st }
  | "--action" :: val :: rest, opts => do
    let a ← parseAction val
    parseSiman87Args rest { opts with action := a }
  | "--ctx" :: val :: rest, opts => do
    let c ← parseRulingContext val
    parseSiman87Args rest { opts with ctx := c }
  | "--heker" :: val :: rest, opts => do
    let b ← parseBoolFlag "--heker" val
    parseSiman87Args rest { opts with heker := b }
  | "--map" :: val :: rest, opts => do
    let m ← parseMetziusMapping val
    parseSiman87Args rest { opts with mappings := opts.mappings ++ [m] }
  | "--format" :: val :: rest, opts => do
    let f ← parseFormat val
    parseSiman87Args rest { opts with format := f }
  | [flag], _ =>
    .error s!"Missing value for flag '{flag}' in `siman87`"
  | flag :: _, _ =>
    .error s!"Unknown flag '{flag}' for `siman87`"

private def runSiman87 (args : List String) : Except String String := do
  let opts ← parseSiman87Args args {}
  if opts.eggFlagsExplicit && opts.meatPartTag != "egg_unlaid" then
    throw "Flags --has-white / --has-hard-shell / --attached-to-gidin are only valid with --meat-part egg_unlaid"
  if (opts.meatPartTag == "egg_unlaid" || opts.meatPartTag == "egg_yolk_only" ||
      opts.meatPartTag == "egg_finished") && !opts.meatKindExplicit then
    throw "Egg queries (--meat-part egg_unlaid / egg_yolk_only / egg_finished) require explicit --meat-kind poultry (or nonkosher) — refusing to silently default to cow"
  if opts.meatPartTag == "egg_unlaid" || opts.meatPartTag == "egg_yolk_only" then
    match opts.meatKind with
    | .ofTahor | .behemahTemeah => pure ()
    | .behemahTehorah _ | .chayahTehorah | .human | .dagTahor | .chagavTahor =>
      throw "Unlaid poultry egg (YD 87:5) is incompatible with non-poultry species; pass --meat-kind poultry (or nonkosher)"
  let mix : FoodMixture :=
    { meat := ⟨opts.meatKind, buildAnimalPart opts, opts.meatStatus⟩
      liquid := applyMilkStatus opts.milkStatus opts.milk
      hasHeker := opts.heker
      ctx := opts.ctx }
  let r := (evalSiman87Receipt opts.title mix opts.action).withMetziusMappings opts.mappings
  pure (renderReceipt opts.format r)

/-! ## `siman92` Subcommand (Chanan, YD 92:1–4) -/

private structure Siman92Opts where
  title    : String := "Siman 92 (Chanan, YD 92:1–4) Structured Query"
  dropVol  : Nat := 2
  pieceVol : Nat := 50
  potVol   : Nat := 1000
  stirred  : Bool := false
  hefsed   : Bool := false
  issur    : DropIssurKind := .otherTorahIssur
  mappings : List MetziusMapping := []
  format   : OutputFormat := .md

private def parseDropIssurKind (val : String) : Except String DropIssurKind :=
  match val with
  | "bbc"   => .ok .milkOnMeat
  | "other" => .ok .otherTorahIssur
  | other   => .error s!"Invalid --issur '{other}' (expected: bbc | other)"

private def parseSiman92Args : List String → Siman92Opts → Except String Siman92Opts
  | [], opts => .ok opts
  | "--title" :: val :: rest, opts =>
    parseSiman92Args rest { opts with title := val }
  | "--drop-vol" :: val :: rest, opts => do
    let n ← parseNatFlag "--drop-vol" val
    parseSiman92Args rest { opts with dropVol := n }
  | "--piece-vol" :: val :: rest, opts => do
    let n ← parseNatFlag "--piece-vol" val
    parseSiman92Args rest { opts with pieceVol := n }
  | "--pot-vol" :: val :: rest, opts => do
    let n ← parseNatFlag "--pot-vol" val
    parseSiman92Args rest { opts with potVol := n }
  | "--stirred" :: val :: rest, opts => do
    let b ← parseBoolFlag "--stirred" val
    parseSiman92Args rest { opts with stirred := b }
  | "--hefsed" :: val :: rest, opts => do
    let b ← parseBoolFlag "--hefsed" val
    parseSiman92Args rest { opts with hefsed := b }
  | "--issur" :: val :: rest, opts => do
    let k ← parseDropIssurKind val
    parseSiman92Args rest { opts with issur := k }
  | "--map" :: val :: rest, opts => do
    let m ← parseMetziusMapping val
    parseSiman92Args rest { opts with mappings := opts.mappings ++ [m] }
  | "--format" :: val :: rest, opts => do
    let f ← parseFormat val
    parseSiman92Args rest { opts with format := f }
  | [flag], _ =>
    .error s!"Missing value for flag '{flag}' in `siman92`"
  | flag :: _, _ =>
    .error s!"Unknown flag '{flag}' for `siman92`"

private def runSiman92 (args : List String) : Except String String := do
  let opts ← parseSiman92Args args {}
  let sc : ChananDropScenario :=
    { dropKind := opts.issur
      dropVol := opts.dropVol
      pieceVol := opts.pieceVol
      restOfPotVol := opts.potVol
      stirredOrCovered := opts.stirred
      hefsedMerubah := opts.hefsed }
  let r := (evalChananReceipt opts.title sc).withMetziusMappings opts.mappings
  pure (renderReceipt opts.format r)

/-! ## `siman95` Subcommand (Nat bar Nat / Charif / Eino Ben Yomo, YD 95–96, 103) -/

private structure Siman95Opts where
  title      : String := "Siman 95–96 & 103 (Nat bar Nat / Utensil Transfer) Structured Query"
  potFlavor  : FlavorStatus := .dairy
  benYomo    : Bool := true
  residue    : Bool := false
  charif     : Bool := false
  eatenWith  : FlavorStatus := .meat
  cookedWith : Bool := false
  ctx        : RulingContext := .lchatchila
  mappings   : List MetziusMapping := []
  format     : OutputFormat := .md

private def parseFlavorStatus (flag val : String) : Except String FlavorStatus :=
  match val with
  | "pareve"    => .ok .pareve
  | "meat"      => .ok .meat
  | "dairy"     => .ok .dairy
  | "nonkosher" => .ok (.nonKosherIssur .maachalosAsuros)
  | other       => .error s!"Invalid {flag} '{other}' (expected: pareve | meat | dairy | nonkosher)"

private def parseSiman95Args : List String → Siman95Opts → Except String Siman95Opts
  | [], opts => .ok opts
  | "--title" :: val :: rest, opts =>
    parseSiman95Args rest { opts with title := val }
  | "--pot-flavor" :: val :: rest, opts => do
    let fl ← parseFlavorStatus "--pot-flavor" val
    parseSiman95Args rest { opts with potFlavor := fl }
  | "--ben-yomo" :: val :: rest, opts => do
    let b ← parseBoolFlag "--ben-yomo" val
    parseSiman95Args rest { opts with benYomo := b }
  | "--residue" :: val :: rest, opts => do
    let b ← parseBoolFlag "--residue" val
    parseSiman95Args rest { opts with residue := b }
  | "--charif" :: val :: rest, opts => do
    let b ← parseBoolFlag "--charif" val
    parseSiman95Args rest { opts with charif := b }
  | "--eaten-with" :: val :: rest, opts => do
    let fl ← parseFlavorStatus "--eaten-with" val
    parseSiman95Args rest { opts with eatenWith := fl }
  | "--cooked-with" :: val :: rest, opts => do
    let b ← parseBoolFlag "--cooked-with" val
    parseSiman95Args rest { opts with cookedWith := b }
  | "--ctx" :: val :: rest, opts => do
    let c ← parseRulingContext val
    parseSiman95Args rest { opts with ctx := c }
  | "--map" :: val :: rest, opts => do
    let m ← parseMetziusMapping val
    parseSiman95Args rest { opts with mappings := opts.mappings ++ [m] }
  | "--format" :: val :: rest, opts => do
    let f ← parseFormat val
    parseSiman95Args rest { opts with format := f }
  | [flag], _ =>
    .error s!"Missing value for flag '{flag}' in `siman95`"
  | flag :: _, _ =>
    .error s!"Unknown flag '{flag}' for `siman95`"

private def runSiman95 (args : List String) : Except String String := do
  let opts ← parseSiman95Args args {}
  let u : Utensil := ⟨opts.potFlavor, opts.benYomo, opts.residue⟩
  let r := (evalNatBarNatReceipt opts.title u opts.charif opts.eatenWith opts.ctx opts.cookedWith).withMetziusMappings opts.mappings
  pure (renderReceipt opts.format r)

/-! ## `siman88` Subcommand -/

private structure Siman88Opts where
  title          : String := "Siman 88 (Table Heker, YD 88:1–2) Structured Query"
  role           : TableRole := .eatingTable
  meat           : TableMeatPresence := .kosherLivestock
  dairy          : TableDairyPresence := .dairy
  diners         : DinerSetup := .singleDiner
  dinersExplicit : Bool := false
  heker          : TableHeker := .none
  hekerExplicit  : Bool := false
  sharedCup      : Bool := false
  sharedBread    : Bool := false
  sharedSalt     : Bool := false
  mappings       : List MetziusMapping := []
  format         : OutputFormat := .md

private def parseTableRole (val : String) : Except String TableRole :=
  match val with
  | "eating" | "eating_table" => .ok .eatingTable
  | "prep" | "staging" | "prep_table" => .ok .prepOrStagingTable
  | other => .error s!"Invalid --role '{other}' (expected: eating | prep)"

private def parseTableMeat (val : String) : Except String TableMeatPresence :=
  match val with
  | "none" => .ok .none
  | "livestock" | "behemah" | "beef" => .ok .kosherLivestock
  | "chayah_of" | "chayah" | "of" | "poultry" => .ok .chayahOrOf
  | "pareve_fish" | "pareve" | "fish" => .ok .pareveOrFish
  | other => .error s!"Invalid --meat '{other}' (expected: none | livestock | chayah_of | pareve_fish)"

private def parseTableDairy (val : String) : Except String TableDairyPresence :=
  match val with
  | "none" => .ok .none
  | "dairy" | "cheese" | "milk" => .ok .dairy
  | other => .error s!"Invalid --dairy '{other}' (expected: none | dairy)"

private def parseDinerSetup (val : String) : Except String DinerSetup :=
  match val with
  | "single" | "single_diner" => .ok .singleDiner
  | "strangers" | "two_strangers" => .ok .twoStrangers
  | "acquainted" | "two_acquainted" => .ok .twoAcquainted
  | "strict_non_siblings" | "makpidin" => .ok .twoAcquaintedStrictNonSiblings
  | other => .error s!"Invalid --diners '{other}' (expected: single | strangers | acquainted | strict_non_siblings)"

private def parseTableHeker (val : String) : Except String TableHeker :=
  match val with
  | "none" => .ok .none
  | "tablecloths" | "separate_tablecloths" => .ok .separateTablecloths
  | "unused_bread" | "dedicated_unused_bread" => .ok .dedicatedUnusedBread
  | "eaten_bread" | "bread_being_eaten" => .ok .breadBeingEaten
  | "unusual_vessel" | "drinking_vessel" | "unusual_drinking_vessel" => .ok .unusualDrinkingVesselUsed
  | "unusual_object" | "object_not_normally_there" => .ok .objectNotNormallyThere
  | "usual_object" | "object_normally_there" => .ok .objectNormallyThere
  | other => .error s!"Invalid --heker '{other}' (expected: none | tablecloths | unused_bread | eaten_bread | unusual_vessel | unusual_object | usual_object)"

private def parseSiman88Args : List String → Siman88Opts → Except String Siman88Opts
  | [], opts => .ok opts
  | "--title" :: val :: rest, opts =>
    parseSiman88Args rest { opts with title := val }
  | "--role" :: val :: rest, opts => do
    let r ← parseTableRole val
    parseSiman88Args rest { opts with role := r }
  | "--meat" :: val :: rest, opts => do
    let m ← parseTableMeat val
    parseSiman88Args rest { opts with meat := m }
  | "--dairy" :: val :: rest, opts => do
    let d ← parseTableDairy val
    parseSiman88Args rest { opts with dairy := d }
  | "--diners" :: val :: rest, opts => do
    let dn ← parseDinerSetup val
    parseSiman88Args rest { opts with diners := dn, dinersExplicit := true }
  | "--heker" :: val :: rest, opts => do
    let hk ← parseTableHeker val
    parseSiman88Args rest { opts with heker := hk, hekerExplicit := true }
  | "--shared-cup" :: val :: rest, opts => do
    let b ← parseBoolFlag "--shared-cup" val
    parseSiman88Args rest { opts with sharedCup := b }
  | "--shared-bread" :: val :: rest, opts => do
    let b ← parseBoolFlag "--shared-bread" val
    parseSiman88Args rest { opts with sharedBread := b }
  | "--shared-salt" :: val :: rest, opts => do
    let b ← parseBoolFlag "--shared-salt" val
    parseSiman88Args rest { opts with sharedSalt := b }
  | "--map" :: val :: rest, opts => do
    let m ← parseMetziusMapping val
    parseSiman88Args rest { opts with mappings := opts.mappings ++ [m] }
  | "--format" :: val :: rest, opts => do
    let f ← parseFormat val
    parseSiman88Args rest { opts with format := f }
  | [flag], _ =>
    .error s!"Missing value for flag '{flag}' in `siman88`"
  | flag :: _, _ =>
    .error s!"Unknown flag '{flag}' for `siman88`"

private def runSiman88 (args : List String) : Except String String := do
  let opts ← parseSiman88Args args {}
  if opts.role == .prepOrStagingTable && (opts.dinersExplicit || opts.hekerExplicit) then
    .error "--diners and --heker are not applicable when --role prep is specified (SA YD 88:1 prep/staging tables do not take diner/Heker parameters; omit them or pass --role eating)."
  else if opts.heker != .none && !opts.dinersExplicit then
    .error "--heker was supplied without --diners. Specify --diners <single|strangers|acquainted|strict_non_siblings> explicitly (default --diners is 'single', where a Heker does not permit eating meat and dairy together per SA YD 88:1)."
  else
    let sc : TableScenario :=
      { role := opts.role
        meat := opts.meat
        dairy := opts.dairy
        diners := opts.diners
        heker := opts.heker
        shared := { sharedCup := opts.sharedCup
                    sharedBread := opts.sharedBread
                    sharedSaltDish := opts.sharedSalt } }
    let r := (evalSiman88Receipt opts.title sc).withMetziusMappings opts.mappings
    pure (renderReceipt opts.format r)

/-! ## `--preset` Parser & `--smoke` Runner -/

private structure PresetOpts where
  presetName : Option String := none
  format     : OutputFormat := .md

private def parsePresetArgs : List String → PresetOpts → Except String PresetOpts
  | [], opts => .ok opts
  | "--preset" :: name :: rest, opts =>
    parsePresetArgs rest { opts with presetName := some name }
  | "--format" :: val :: rest, opts => do
    let f ← parseFormat val
    parsePresetArgs rest { opts with format := f }
  | [flag], _ =>
    .error s!"Missing value for flag '{flag}'"
  | flag :: _, _ =>
    .error s!"Unexpected argument '{flag}' with --preset"

private def smokePresets : List String :=
  [ "egg-meorah-bgidin"
  , "egg-soft-shell"
  , "almond-milk-diff"
  , "chalav-zachar"
  , "rennet-safek"
  , "table-heker"
  , "chanan-window"
  , "nat-bar-nat-charif"
  , "compound-kitchen" ]

private def checkOneSmoke (name : String) : IO Bool := do
  match evalPreset name with
  | .error err =>
    IO.eprintln s!"  [FAIL] {name}: {err}"
    return false
  | .ok out =>
    let md := renderPreset .md out
    let js := renderPreset .json out
    let mdOk := !md.isEmpty
    let jsOk := js.startsWith "{" && js.endsWith "}"
    if mdOk && jsOk then
      let summary :=
        match out with
        | .single r =>
          let statuses := String.intercalate " | " (r.positions.map (fun (p : CertifiedPosition) => p.status.pretty))
          let ka := if r.isKuliAlma then "L'Kuli Alma" else s!"{r.positions.length} positions"
          s!"{ka} :: {statuses} (md={md.length}B, json={js.length}B)"
        | .diff _ _ => s!"diff (md={md.length}B, json={js.length}B)"
      IO.println s!"  [PASS] {name}: {summary}"
      return true
    else
      IO.eprintln s!"  [FAIL] {name}: render validation failed (mdOk={mdOk}, jsOk={jsOk})"
      return false

private def runSmoke : IO UInt32 := do
  IO.println "=== AskPsak CLI Smoke Suite (9 Presets: Markdown + JSON) ==="
  let mut allOk := true
  for name in smokePresets do
    let ok ← checkOneSmoke name
    if !ok then
      allOk := false
  if allOk then
    IO.println s!"ASKPSAK SMOKE PASSED: {smokePresets.length}/{smokePresets.length} presets rendered valid Markdown and JSON."
    return 0
  else
    IO.eprintln "ASKPSAK SMOKE FAILED."
    return 1

/-! ## Usage Help & Top-Level Entrypoint -/

private def usageText : String :=
  String.intercalate "\n"
    [ "AskPsak — Proof-Carrying Yoreh De'ah Psak Receipt CLI (torah-lean)"
    , ""
    , "USAGE:"
    , "  lake exe AskPsak --help | -h"
    , "  lake exe AskPsak --smoke"
    , "  lake exe AskPsak --preset <name> [--format md|json]"
    , "  lake exe AskPsak siman87   [flags...]"
    , "  lake exe AskPsak siman88   [flags...]"
    , "  lake exe AskPsak siman92   [flags...]"
    , "  lake exe AskPsak siman95   [flags...]"
    , ""
    , "PRESETS (--preset <name>):"
    , "  egg-meorah-bgidin   YD 87:5 unlaid egg (white+yolk, attached to sinews) + cow milk (SA vs. Shach/Taz)"
    , "  egg-soft-shell      YD 87:5 detached soft-shelled unlaid egg + cow milk l'chatchila (SA vs. Shach)"
    , "  almond-milk-diff    Rema YD 87:3 Nafkah Minah diff (without vs. with visible almonds Heker)"
    , "  chalav-zachar       YD 87:6 beef cooked in male animal milk (Mechaber vs. Rema)"
    , "  rennet-safek        YD 87:11 neveilah rennet + permitted coagulant (safek, 60x met)"
    , "  table-heker         YD 88:2 two acquainted diners with unusual drinking vessel (Rema/Shach vs. Bach)"
    , "  chanan-window       YD 92:4 2mL drop on 50mL piece in 1000mL unstirred pot"
    , "  nat-bar-nat-charif  YD 95–96 sharp onion cooked in clean ben yomo dairy pot + meat"
    , "  compound-kitchen    Multi-Siman receipt: YD 87 oat milk + YD 95 utensil + Metzius→Geder bridge"
    , ""
    , "STRUCTURED QUERY FLAGS:"
    , "  siman87 (Basar B'Chalav + YD 66/79/81):"
    , "    --title <str>"
    , "    --meat-kind <cow|sheep|goat|nonkosher|chayah|poultry|fish|locust|human>"
    , "    --meat-status <kosher|neveilah|treifah> (default: kosher; orthogonal YD 1–60 status)"
    , "    --meat-part <flesh|shalil|structural|blood|egg_finished|egg_yolk_only|egg_unlaid>"
    , "    --has-white <true|false>  --has-hard-shell <true|false>  --attached-to-gidin <true|false>"
    , "    --milk <cow|sheep|goat|chayah|nonkosher|human|dead_cow|male_cow|raw_whey|boiled_whey|stomach_tzalul|stomach_karush|pareve_sub>"
    , "    --milk-status <kosher|neveilah|treifah> (default: kosher; SA YD 81:1)"
    , "    --action <cook_fire|cook_smoked|cook_hotsprings|eat_cold|eat_fire|eat_smoked|eat_hotsprings|benefit_cold|benefit_fire|benefit_smoked|benefit_hotsprings>"
    , "    --ctx <lchatchila|bdieved>  --heker <true|false>"
    , "    --map \"<userDetail>|<mappedGeder>|<exact|justified|safek>|<justification>\" (repeatable)"
    , "    --format <md|json> (default: md)"
    , ""
    , "  siman88 (Table Heker, YD 88:1–2):"
    , "    --title <str>  --role <eating|prep>  --meat <none|livestock|chayah_of|pareve_fish>"
    , "    --dairy <none|dairy>  --diners <single|strangers|acquainted|strict_non_siblings> (default: single)"
    , "    --heker <none|tablecloths|unused_bread|eaten_bread|unusual_vessel|unusual_object|usual_object>"
    , "    --shared-cup <true|false>  --shared-bread <true|false>  --shared-salt <true|false>"
    , "    --map \"<userDetail>|<mappedGeder>|<exact|justified|safek>|<justification>\" (repeatable)"
    , "    --format <md|json> (default: md)"
    , ""
    , "  siman92 (Chanan, YD 92:1–4):"
    , "    --title <str>  --drop-vol <nat>  --piece-vol <nat>  --pot-vol <nat>"
    , "    --stirred <true|false>  --hefsed <true|false>  --issur <bbc|other>  --format <md|json>"
    , ""
    , "  siman95 (Nat bar Nat / Charif / Eino Ben Yomo, YD 95–96, 103):"
    , "    --title <str>  --pot-flavor <pareve|meat|dairy|nonkosher>  --ben-yomo <true|false>"
    , "    --residue <true|false>  --charif <true|false>  --eaten-with <pareve|meat|dairy|nonkosher>"
    , "    --cooked-with <true|false>  --ctx <lchatchila|bdieved>  --format <md|json>"
    , ""
    , "EXAMPLES:"
    , "  lake exe AskPsak --preset table-heker --format md"
    , "  lake exe AskPsak --preset egg-meorah-bgidin --format json"
    , "  lake exe AskPsak siman87 --meat-kind poultry --meat-part egg_unlaid \\"
    , "    --has-white true --has-hard-shell true --attached-to-gidin true \\"
    , "    --milk cow --action eat_cold --ctx lchatchila \\"
    , "    --map \"egg attached to sinews (מעורה בגידין)|UnlaidEggState.attachedToGidin=true|exact|Explicit SA YD 87:5 geder\""
    , "  lake exe AskPsak siman88 --role eating --meat livestock --dairy dairy --diners acquainted --heker unusual_vessel"
    , "  lake exe AskPsak siman92 --drop-vol 2 --piece-vol 50 --pot-vol 1000 --stirred false --issur other"
    , "  lake exe AskPsak siman95 --pot-flavor dairy --ben-yomo true --charif true --eaten-with meat --ctx lchatchila" ]

def mainEntry (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] =>
    IO.println usageText
    return 0
  | ["--smoke"] =>
    runSmoke
  | "siman87" :: rest =>
    match runSiman87 rest with
    | .ok out =>
      IO.println out
      return 0
    | .error err =>
      IO.eprintln s!"Error: {err}\nRun `lake exe AskPsak --help` for usage."
      return 1
  | "siman88" :: rest =>
    match runSiman88 rest with
    | .ok out =>
      IO.println out
      return 0
    | .error err =>
      IO.eprintln s!"Error: {err}\nRun `lake exe AskPsak --help` for usage."
      return 1
  | "siman92" :: rest =>
    match runSiman92 rest with
    | .ok out =>
      IO.println out
      return 0
    | .error err =>
      IO.eprintln s!"Error: {err}\nRun `lake exe AskPsak --help` for usage."
      return 1
  | "siman95" :: rest =>
    match runSiman95 rest with
    | .ok out =>
      IO.println out
      return 0
    | .error err =>
      IO.eprintln s!"Error: {err}\nRun `lake exe AskPsak --help` for usage."
      return 1
  | allArgs =>
    if allArgs.contains "--preset" then
      match parsePresetArgs allArgs {} with
      | .error err =>
        IO.eprintln s!"Error: {err}\nRun `lake exe AskPsak --help` for usage."
        return 1
      | .ok opts =>
        match opts.presetName with
        | none =>
          IO.eprintln "Error: --preset requires a preset name.\nRun `lake exe AskPsak --help` for usage."
          return 1
        | some name =>
          match evalPreset name with
          | .error err =>
            IO.eprintln s!"Error: {err}"
            return 1
          | .ok out =>
            IO.println (renderPreset opts.format out)
            return 0
    else
      IO.eprintln s!"Error: unrecognized arguments: {String.intercalate " " allArgs}\nRun `lake exe AskPsak --help` for usage."
      return 1

end Cli.AskPsak
