import HalachaLib

/-!
# `Tests.ExhaustiveHarness` — Exhaustive Combinatorial & Primary-Source Golden Verifier

Automatically sweeps finite input grids across ALL unified 3-tier `HalachaLib` modules:
- `Siman87` + `Pipelines.BaselineKashrus` (YD 66, 79, 81, 87:1–9) including orthogonal `ShechitaStatus`
  and all 8 `UnlaidEggState` combinations
- Cheese Rennet (YD 87:10–11)
- `Siman88` (*Table Heker*, YD 88:1–2) across all 3,584 table combinations & all 8 `Shita88` triples
- `Siman89` (*Waiting Times, Cleansing, Tavshil & Knives*, YD 89:1–4) across all `NamedPosek89` shitos
- `Siman92` (*Chanan*, YD 92:2–4) & `Pipelines.PotBitul` (*Ta'aruvos*, YD 98–101)
- `Pipelines.UtensilTransfer` (*Nat bar Nat*, *Davar Charif*, *Eino Ben Yomo*, YD 95–96, 103)
- `Lomdus.Siman89WaitingModels` (all 64 boolean combinations × timing boundaries + all 3 *nafkah minos*)

Asserts:
1. **Zero empty citations** across every single position of every single input combination.
2. **Zero citation/wording bugs** (Audit #11: no `"beef"`/`"kosher livestock"` for poultry/game,
   no `"SA 87:10"`, no `"SA YD 87:3"` for *chalav chayah*, no `"Ramban/Rashba"` for human flesh).
3. **Exact `DisputeTree` ↔ typeclass equivalence** across all `Shita87` (256 configs),
   `Shita88` (8 triples), `NamedPosek89` (5 poskim), `ChananOnOtherIssurimRule` (2 configs),
   and `ShitaNatBarNat` (4 configs).
4. **Tier-ceiling invariants** (Siman 88, Siman 89, and Lomdus waiting models never emit `D'Oraisa`).
5. **All 14 external-audit golden regression checks** grounded directly in the verbatim
   *Shulchan Aruch*, *Rema*, and *Shach* texts.

Exits with non-zero status code on ANY failure so CI fails fast on any regression.
-/

open HalachaLib
open HalachaLib.Pipelines.BaselineKashrus
open HalachaLib.YorehDeah.Siman87
open HalachaLib.YorehDeah.Siman88
open HalachaLib.YorehDeah.Siman92
open HalachaLib.Pipelines.PotBitul
open HalachaLib.Pipelines.UtensilTransfer
open HalachaLib.Lomdus.Siman89

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private structure HarnessState where
  checks : Nat := 0
  failures : Array String := #[]

private abbrev HarnessM := StateT HarnessState IO

private def assertTrue (label : String) (cond : Bool) : HarnessM Unit := do
  modify fun st =>
    if cond then
      { st with checks := st.checks + 1 }
    else
      { st with checks := st.checks + 1, failures := st.failures.push label }

/-- All 256 boolean combinations of the 8 `Shita87` dispute axes. -/
private def allShitas87 : List Shita87 :=
  let bools := [false, true]
  bools.flatMap fun ma =>
  bools.flatMap fun tm =>
  bools.flatMap fun mm =>
  bools.flatMap fun rw =>
  bools.flatMap fun lsm =>
  bools.flatMap fun mb =>
  bools.flatMap fun ss =>
  bools.map fun nh =>
    { marisOnDerabanan     := ⟨ma⟩
      marisOnTemeah        := ⟨tm⟩
      maleMilk             := ⟨mm⟩
      rawWhey              := ⟨rw⟩
      stomachMilk          := ⟨lsm⟩
      meorahBgidinEgg      := ⟨mb⟩
      softShellEgg         := ⟨ss⟩
      neveilahInMilkHanaah := ⟨nh⟩ }

/-- All 8 `Shita88` boolean triples (`singleDinerHeker × strictNonSiblings × unusualDrinkingVessel`). -/
private def allShitas88 : List Shita88 :=
  let bools := [false, true]
  bools.flatMap fun sd =>
  bools.flatMap fun sn =>
  bools.map fun uv =>
    { singleDinerHeker      := ⟨sd⟩
      strictNonSiblings     := ⟨sn⟩
      unusualDrinkingVessel := ⟨uv⟩ }

private def allShitasNat : List ShitaNatBarNat :=
  [false, true].flatMap fun n =>
  [false, true].map fun c =>
    { natBarNatLchatchila := ⟨n⟩, charifEinoBenYomo := ⟨c⟩ }

/-- All 8 `UnlaidEggState` boolean combinations (`hasWhite × hasHardShell × attachedToGidin`). -/
private def allUnlaidEggStates : List UnlaidEggState :=
  let bools := [false, true]
  bools.flatMap fun hw =>
  bools.flatMap fun hs =>
  bools.map fun ag =>
    { hasWhite := hw, hasHardShell := hs, attachedToGidin := ag }

private def allMeatPortions : List MeatPortion :=
  [ .behemahTehorah .shor .flesh .kosher,
    .behemahTehorah .shor .flesh .neveilah,
    .behemahTehorah .shor .flesh .treifah,
    .behemahTehorah .seh .flesh .kosher,
    .behemahTehorah .ez .flesh .kosher,
    .behemahTehorah .shor .shalilFetus .kosher,
    .behemahTehorah .shor .shalilFetus .neveilah,
    .behemahTehorah .shor .nonFleshStructural .kosher,
    .behemahTehorah .shor .blood .kosher,
    .behemahTemeah .flesh,
    .behemahTemeah .shalilFetus,
    .behemahTemeah .nonFleshStructural,
    .behemahTemeah .blood,
    .chayahTehorah .flesh .kosher,
    .chayahTehorah .flesh .neveilah,
    .chayahTehorah .flesh .treifah,
    .chayahTehorah .shalilFetus .kosher,
    .chayahTehorah .nonFleshStructural .kosher,
    .chayahTehorah .blood .kosher,
    .ofTahor .flesh .kosher,
    .ofTahor .flesh .neveilah,
    .ofTahor .flesh .treifah,
    .ofTahor .blood .kosher,
    .ofTahor .eggFinished .kosher,
    .ofTahor .eggUnfinishedYolkOnly .kosher,
    .dagTahor .flesh,
    .dagTahor .blood,
    .chagavTahor .flesh,
    .chagavTahor .blood,
    .human .flesh,
    .human .blood ] ++
  allUnlaidEggStates.map (fun st => .ofTahor (.eggUnlaid st) .kosher)

private def allMilkSubstances : List MilkSubstance :=
  [ .liveAnimalMilk (.behemahTehorah .shor .kosher) false,
    .liveAnimalMilk (.behemahTehorah .shor .kosher) true,
    .liveAnimalMilk (.behemahTehorah .shor .neveilah) false,
    .liveAnimalMilk (.behemahTehorah .shor .treifah) false,
    .liveAnimalMilk .behemahTemeah false,
    .liveAnimalMilk .behemahTemeah true,
    .liveAnimalMilk (.chayahTehorah .kosher) false,
    .liveAnimalMilk (.chayahTehorah .kosher) true,
    .liveAnimalMilk (.chayahTehorah .treifah) false,
    .liveAnimalMilk .human false,
    .liveAnimalMilk .human true,
    .deadAnimalMilk (.behemahTehorah .shor .kosher),
    .deadAnimalMilk .behemahTemeah,
    .deadAnimalMilk (.chayahTehorah .kosher),
    .maleAnimalMilk (.behemahTehorah .shor .kosher),
    .maleAnimalMilk .behemahTemeah,
    .maleAnimalMilk (.chayahTehorah .kosher),
    .rawWheyNesiuvai,
    .boiledClearWheyWater,
    .stomachMilkTzalul,
    .stomachMilkKarush,
    .pareveSubstitute ]

private def allMixtureActions : List MixtureAction :=
  [ .cook .fire,
    .cook .smoked,
    .cook .hotSprings,
    .eat (.cooked .fire),
    .eat (.cooked .smoked),
    .eat .cold,
    .benefit (.cooked .fire),
    .benefit .cold ]

/-- Rule A exhaustive check: is this `MeatPortion` kosher domesticated livestock? -/
private def isKosherLivestockMeat : MeatPortion → Bool
  | .behemahTehorah _ _ _ => true
  | .behemahTemeah _ | .chayahTehorah _ _ | .ofTahor _ _
  | .dagTahor _ | .chagavTahor _ | .human _ => false

/-- Rule A exhaustive check: is this `MeatPortion` an unlaid poultry egg? -/
private def isUnlaidEggPortion : MeatPortion → Bool
  | .ofTahor (.eggUnlaid _) _ => true
  | .ofTahor .flesh _ | .ofTahor .blood _ | .ofTahor .eggFinished _ | .ofTahor .eggUnfinishedYolkOnly _
  | .behemahTehorah _ _ _ | .behemahTemeah _ | .chayahTehorah _ _
  | .dagTahor _ | .chagavTahor _ | .human _ => false

/-- Rule A exhaustive check: is this `MilkSubstance` live milk of a kosher wild game animal? -/
private def isChayahLiveMilk : MilkSubstance → Bool
  | .liveAnimalMilk (.chayahTehorah _) _ => true
  | .liveAnimalMilk (.behemahTehorah _ _) _
  | .liveAnimalMilk .behemahTemeah _
  | .liveAnimalMilk .human _
  | .deadAnimalMilk _ | .maleAnimalMilk _
  | .rawWheyNesiuvai | .boiledClearWheyWater
  | .stomachMilkTzalul | .stomachMilkKarush | .pareveSubstitute => false

/-- Part 1: Exhaustive sweep over all 27,456 Siman 87 + BaselineKashrus scenarios
(39 `MeatPortion` incl. orthogonal `ShechitaStatus` & all 8 `UnlaidEggState`s ×
 22 `MilkSubstance` incl. `treifah`/`neveilah` milk × 2 `hasHeker` × 2 `ctx` × 8 `MixtureAction`). -/
private def runSiman87Sweep : HarnessM Nat := do
  let mut count : Nat := 0
  let shitas := allShitas87
  for meat in allMeatPortions do
    -- Audit #11: non-livestock meat description must NEVER say "kosher livestock" or "beef"
    if !isKosherLivestockMeat meat then
      assertTrue s!"Wording bug: non-livestock meat '{meat.describe}' described as 'kosher livestock'"
        (!containsSubstr meat.describe "kosher livestock")
      assertTrue s!"Wording bug: non-livestock meat '{meat.describe}' described as 'beef'"
        (!containsSubstr meat.describe "beef")
    for liquid in allMilkSubstances do
      for heker in [false, true] do
        for ctx in [RulingContext.lchatchila, RulingContext.bdieved] do
          for act in allMixtureActions do
            count := count + 1
            let mix : FoodMixture := ⟨meat, liquid, heker, ctx⟩
            let tree := evalFullPsakTree mix act
            let res := tree.toResolution
            -- 1. Non-empty positions & zero empty citations (Audit #9)
            assertTrue s!"Siman87 empty positions on {repr mix} / {repr act}"
              (!res.positions.isEmpty)
            for pos in res.positions do
              assertTrue s!"Siman87 EMPTY CITATION on {repr mix} / {repr act}"
                (!pos.result.receipts.isEmpty)
              for c in pos.result.receipts do
                -- 2. Citation & wording integrity checks (Audit #11)
                assertTrue s!"Bad citation 'SA 87:10' in {c.source}"
                  (!containsSubstr c.source "SA 87:10")
                assertTrue s!"Bad attribution 'Ramban/Rashba' for human flesh in {c.principle}"
                  (!containsSubstr c.principle "Ramban/Rashba")
                if !isKosherLivestockMeat meat then
                  assertTrue s!"Wording bug: non-livestock meat '{meat.describe}' described as 'beef' in: {c.principle}"
                    (!containsSubstr c.principle "beef")
                if isChayahLiveMilk liquid then
                  assertTrue s!"Bad citation 'SA YD 87:3' on chayah milk in {c.source}: {c.principle}"
                    (!(containsSubstr c.source "87:3" &&
                       (containsSubstr c.principle "chayah milk" ||
                        containsSubstr c.principle "chayah) milk" ||
                        (isKosherLivestockMeat meat && containsSubstr c.principle "chayah"))))
            -- 3. Exact agreement across all named Poskim on EVERY scenario
            for p in allNamedPoskim do
              let expected := (evalFullPsakForPosek p mix act).outcomeKey
              let actual := (tree.eval p.shita87.toValuation).outcomeKey
              assertTrue s!"Siman87 tree/posek mismatch ({repr p}) on {repr mix} / {repr act}"
                (actual == expected)
            -- 4. Exact agreement across ALL 256 Shita87 valuations (8 axes) on representative slice
            if heker == false && (ctx == .lchatchila || isUnlaidEggPortion meat) then
              for s in shitas do
                let expected := (evalFullPsakWithShita s mix act).outcomeKey
                let actual := (tree.eval s.toValuation).outcomeKey
                assertTrue s!"Siman87 tree/256-shita mismatch on {repr mix} / {repr act}"
                  (actual == expected)
  -- Orthogonal ShechitaStatus & UnlaidEggState golden sweeps
  for st in [ShechitaStatus.neveilah, ShechitaStatus.treifah] do
    for m in [MeatPortion.behemahTehorah .shor .flesh st, .chayahTehorah .flesh st, .ofTahor .flesh st] do
      let mix : FoodMixture := ⟨m, .pareveSubstitute, true, .bdieved⟩
      let res := evalResolution mix (.eat .cold)
      assertTrue s!"ShechitaStatus {repr st} eating must be ASSUR D'Oraisa L'Kuli Alma on {repr m}"
        (res.isKuliAlma && res.positions.all (fun p => p.result.ruling == .assur .doraisa))
    let mixMilk : FoodMixture := ⟨.dagTahor .flesh, .liveAnimalMilk (.behemahTehorah .shor st) false, false, .bdieved⟩
    let resMilk := evalResolution mixMilk (.eat .cold)
    assertTrue s!"ShechitaStatus {repr st} cow milk eating must be ASSUR D'Oraisa L'Kuli Alma"
      (resMilk.isKuliAlma && resMilk.positions.all (fun p => p.result.ruling == .assur .doraisa))
  return count

/-- Part 2: Exhaustive sweep over `evalSiman87CheeseRennetBdieved` (YD 87:10–11, Audits #8 & #11). -/
private def runRennetSweep : HarnessM Nat := do
  let mut count : Nat := 0
  let rTypes : List CheeseRennet :=
    [ .stomachMilkSaltedCurdledKarush,
      .stomachMilkSaltedLiquidTzalul,
      .kosherStomachSkinOrHaKeivah,
      .forbiddenStomachSkinNeveilah ]
  let epStates : List Epistemic := [.vadaiTrue, .safek, .vadaiFalse]
  for rt in rTypes do
    for mVol in [0, 59, 60, 100] do
      for rVol in [0, 1, 2] do
        for permCoag in [false, true] do
          for ep in epStates do
            count := count + 1
            let v := evalSiman87CheeseRennetBdieved rt mVol rVol permCoag ep
            -- Audit #8: zero forbidden rennet MUST ALWAYS be MUTAR!
            if rVol == 0 then
              assertTrue s!"Rennet vol=0 must be MUTAR, got {repr v.floorRuling} on {repr rt}/{repr ep}"
                (v.floorRuling == .mutar)
            -- Audit #11: Rema 87:10 must NOT say "SA 87:10"
            let cit := v.citation
            assertTrue s!"Bad citation 'SA 87:10' in rennet: {cit.source}"
              (!containsSubstr cit.source "SA 87:10")
            assertTrue s!"Rennet empty citation source on {repr rt}" (!cit.source.isEmpty)
  return count

/-- Part 3: Exhaustive sweep over `ChananDropScenario` (YD 92:2–4) + `CookedPot` (YD 98–101). -/
private def runTaaruvosSweep : HarnessM Nat := do
  let mut count : Nat := 0
  let kinds : List DropIssurKind := [.milkOnMeat, .otherTorahIssur]
  let stirrings : List StirringState :=
    [.stirredOrCoveredInitially, .stirredLaterOnly, .neverStirredOrCovered]
  for dk in kinds do
    for st in stirrings do
      for davuk in [false, true] do
        for hefsed in [false, true] do
          for dVol in [0, 1, 2] do
            for pVol in [30, 50, 60] do
              for rVol in [0, 59, 60, 120, 1000, 3120] do
                count := count + 1
                let sc : ChananDropScenario :=
                  { dropKind := dk, dropVol := dVol, pieceVol := pVol,
                    restOfPotVol := rVol, stirring := st,
                    isDavukOrFullyOutOfGravy := davuk, hefsedMerubah := hefsed }
                let treeRest := evalChananRestOfPotTree sc
                let treeHit  := evalChananHitPieceTree sc
                let resRest  := evalChananResolution sc
                let resHit   := evalChananHitPieceResolution sc
                assertTrue s!"Chanan rest empty positions on {repr sc}" (!resRest.positions.isEmpty)
                assertTrue s!"Chanan hit empty positions on {repr sc}" (!resHit.positions.isEmpty)
                for p in resRest.positions do
                  assertTrue s!"Chanan rest EMPTY CITATION on {repr sc}" (!p.result.receipts.isEmpty)
                for p in resHit.positions do
                  assertTrue s!"Chanan hit EMPTY CITATION on {repr sc}" (!p.result.receipts.isEmpty)
                for chRule in [false, true] do
                  let valFn : String → Bool := fun id =>
                    if id == disputeChananOnOtherIssurim.id then chRule else false
                  let expRest := (letI : ChananOnOtherIssurimRule := ⟨chRule⟩; evalChananRestOfPot sc).floorRuling
                  let expHit  := (letI : ChananOnOtherIssurimRule := ⟨chRule⟩; evalChananHitPiece sc).floorRuling
                  assertTrue s!"Chanan rest tree/rule mismatch on {repr sc}"
                    ((treeRest.eval valFn).floorRuling == expRest)
                  assertTrue s!"Chanan hit tree/rule mismatch on {repr sc}"
                    ((treeHit.eval valFn).floorRuling == expHit)

  -- Golden YD 92:2 & 92:4 checks (Audit #2)
  let neverStirredMilk : ChananDropScenario :=
    { dropKind := .milkOnMeat, dropVol := 1, pieceVol := 30, restOfPotVol := 1000,
      stirring := .neverStirredOrCovered }
  assertTrue "Audit #2a (Rema 92:2): 1mL milk on 30mL piece, 1000mL pot NEVER stirred -> rest MUTAR"
    ((letI : ChananOnOtherIssurimRule := ⟨true⟩; (evalChananRestOfPot neverStirredMilk).floorRuling == .mutar) &&
     (evalChananResolution neverStirredMilk).isKuliAlma)
  assertTrue "Audit #2a (Rema 92:2): hit piece in never-stirred milk drop -> ASSUR D'Oraisa"
    (letI : ChananOnOtherIssurimRule := ⟨true⟩; (evalChananHitPiece neverStirredMilk).floorRuling == .assur .doraisa)

  let mechaber92_4 : ChananDropScenario :=
    { dropKind := .otherTorahIssur, dropVol := 1, pieceVol := 30, restOfPotVol := 1000,
      stirring := .stirredLaterOnly, isDavukOrFullyOutOfGravy := true }
  assertTrue "Audit #2b (Mechaber 92:4): with 60x vs drop, hit piece returns to MUTAR (חוזרת להיות מותרת)"
    (letI : ChananOnOtherIssurimRule := ⟨false⟩; (evalChananHitPiece mechaber92_4).floorRuling == .mutar)
  assertTrue "Audit #2b (Rema & Shach 92:4): hit piece remains ASSUR D'Rabbanan under Rema"
    (letI : ChananOnOtherIssurimRule := ⟨true⟩; (evalChananHitPiece mechaber92_4).floorRuling == .assur .derabanan)

  let nonDavukInGravy : ChananDropScenario :=
    { dropKind := .otherTorahIssur, dropVol := 1, pieceVol := 30, restOfPotVol := 1000,
      stirring := .stirredLaterOnly, isDavukOrFullyOutOfGravy := false }
  assertTrue "Audit #2c (Rema 92:4): non-davuk & partly in gravy -> NO Chanan on rest of pot (MUTAR)"
    (letI : ChananOnOtherIssurimRule := ⟨true⟩; (evalChananRestOfPot nonDavukInGravy).floorRuling == .mutar)

  -- Golden YD 98–101 checks (Audits #1, #3a, #5)
  let pot98_9 : CookedPot :=
    { ingredients := [
        ⟨"soup",    .permitted, 59, false, false, false⟩,
        ⟨"blood",   .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"cheilev", .forbidden .maachalosAsuros .doraisa, 1, false, false, false⟩ ] }
  assertTrue "Audit #1a (SA 98:9): 59mL soup + 1mL blood + 1mL cheilev -> MUTAR"
    ((evalCookedPotBitul pot98_9).floorRuling == .mutar)

  let potMixedTierDistinctAssur : CookedPot :=
    { ingredients := [
        ⟨"soup",      .permitted, 500, false, false, false⟩,
        ⟨"blood",     .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"derabanan", .forbidden .basarBeChalav .derabanan, 10, false, false, false⟩ ] }
  assertTrue "Audit #1b (SA 98:9 tier): 500 soup + 1 D'Oraisa + 10 D'Rabbanan -> ASSUR D'Rabbanan (not D'Oraisa!)"
    ((evalCookedPotBitul potMixedTierDistinctAssur).floorRuling == .assur .derabanan)

  let potMixedTierDistinctMutar : CookedPot :=
    { ingredients := [
        ⟨"soup",      .permitted, 600, false, false, false⟩,
        ⟨"blood",     .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"derabanan", .forbidden .basarBeChalav .derabanan, 10, false, false, false⟩ ] }
  assertTrue "Audit #1b' (SA 98:9): 600 soup + 1 D'Oraisa + 10 D'Rabbanan -> 601 >= 600 -> MUTAR"
    ((evalCookedPotBitul potMixedTierDistinctMutar).floorRuling == .mutar)

  let potMixedTierSame : CookedPot :=
    { ingredients := [
        ⟨"soup",       .permitted, 500, false, false, false⟩,
        ⟨"damTorah",   .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"damRabanan", .forbidden .dam .derabanan, 10, false, false, false⟩ ] }
  assertTrue "Audit #1c (SA 98:9 same-issur tier): 500 soup + 1 D'Oraisa + 10 D'Rabbanan -> ASSUR D'Rabbanan"
    ((evalCookedPotBitul potMixedTierSame).floorRuling == .assur .derabanan)

  let potMixedTierOrderCheck : CookedPot :=
    { ingredients := [
        ⟨"soup",      .permitted, 50, false, false, false⟩,
        ⟨"derabanan", .forbidden .basarBeChalav .derabanan, 10, false, false, false⟩,
        ⟨"blood",     .forbidden .dam .doraisa, 2, false, false, false⟩ ] }
  assertTrue "Audit #1d (SA 98:9 strictest failing tier): failing D'Oraisa wins even when listed after failing D'Rabbanan"
    ((evalCookedPotBitul potMixedTierOrderCheck).floorRuling == .assur .doraisa)

  let potAccidental60 : CookedPot :=
    { ingredients := [⟨"soup", .permitted, 60, false, false, false⟩,
                      ⟨"drop", .forbidden .dam .doraisa, 1, false, false, false⟩],
      queryKind := .eatAccidentalMixture }
  let potDelibLchatchila : CookedPot := { potAccidental60 with queryKind := .deliberateMixLchatchila }
  let potDelibNullifier : CookedPot := { potAccidental60 with queryKind := .eatAfterDeliberateBitul true }
  let potDelibOthers : CookedPot := { potAccidental60 with queryKind := .eatAfterDeliberateBitul false }
  assertTrue "Audit #3a (SA 99:5): accidental 60x -> MUTAR"
    ((evalCookedPotBitul potAccidental60).floorRuling == .mutar)
  assertTrue "Audit #3a (SA 99:5): deliberate l'chatchila -> ASSUR D'Rabbanan"
    ((evalCookedPotBitul potDelibLchatchila).floorRuling == .assur .derabanan)
  assertTrue "Audit #3a (SA 99:5): after deliberate bitul for nullifier -> ASSUR D'Rabbanan"
    ((evalCookedPotBitul potDelibNullifier).floorRuling == .assur .derabanan)
  assertTrue "Audit #3a (SA 99:5): after deliberate bitul for others -> MUTAR (ולשאר כל אדם מותר)"
    ((evalCookedPotBitul potDelibOthers).floorRuling == .mutar)

  let potBeryah0 : CookedPot :=
    { ingredients := [
        ⟨"soup", .permitted, 5000, false, false, false⟩,
        ⟨"fly",  .forbidden .maachalosAsuros .doraisa, 0, true, false, false⟩ ] }
  assertTrue "Audit #5 (YD 100:1): Beryah at volume=0 in 5000mL soup -> ASSUR D'Oraisa"
    ((evalCookedPotBitul potBeryah0).floorRuling == .assur .doraisa)

  let potBoundary59 : CookedPot :=
    { ingredients := [⟨"soup", .permitted, 59, false, false, false⟩,
                      ⟨"drop", .forbidden .dam .doraisa, 1, false, false, false⟩] }
  assertTrue "Boundary 59:1 -> ASSUR D'Oraisa"
    ((evalCookedPotBitul potBoundary59).floorRuling == .assur .doraisa)

  return count

/-- Part 4: Exhaustive sweep over `UtensilTransfer` (YD 95–96, 103) across 3,840 scenarios. -/
private def runNatBarNatSweep : HarnessM Nat := do
  let mut count : Nat := 0
  let flavors : List FlavorKind :=
    [.pareve, .meat, .dairy, .nonKosherIssur .maachalosAsuros]
  let queries : List UtensilQuery :=
    [.cookLchatchilaInPot, .eatAlreadyCookedFood .lchatchila, .eatAlreadyCookedFood .bdieved]
  let shitas := allShitasNat
  for abs in flavors do
    for byo in [false, true] do
      for dirty in [false, true] do
        for isCharif in [false, true] do
          for comp in flavors do
            for q in queries do
              for cooked in [false, true] do
                for fVol in [10, 59, 60, 119, 120] do
                  count := count + 1
                  let pot : Utensil := ⟨abs, byo, dirty⟩
                  let vols : UtensilCookingVols := { foodVol := fVol, residueVol := 1, absorbedPotVol := 1 }
                  let tree := evalEatCookedPareveWithTree pot isCharif comp q cooked vols
                  let res := (combineVerdictTrees [tree]).toResolution
                  assertTrue s!"NatBarNat empty positions on {repr pot}" (!res.positions.isEmpty)
                  for p in res.positions do
                    assertTrue s!"NatBarNat EMPTY CITATION on {repr pot}" (!p.result.receipts.isEmpty)
                  if fVol == 10 || fVol == 60 then
                    for s in shitas do
                      let expected :=
                        letI := s.natBarNatLchatchila
                        letI := s.charifEinoBenYomo
                        (evalEatCookedPareveWith pot isCharif comp q cooked vols).floorRuling
                      let actual := (tree.eval s.toValuation).floorRuling
                      assertTrue s!"NatBarNat tree/shita mismatch on {repr pot}"
                        (actual == expected)
  -- Golden YD 95, 96, 103 checks (Audits #3b, #4, #10)
  let cleanOldTreif : Utensil := ⟨.nonKosherIssur .maachalosAsuros, false, false⟩
  assertTrue "Audit #3b (SA 103:5): already-cooked food in clean Eino Ben Yomo treif pot -> MUTAR even w/ lchatchila eat ctx"
    (letI : NatBarNatLchatchilaRule := ⟨false⟩; letI : CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     (evalEatCookedPareveWith cleanOldTreif false .pareve (.eatAlreadyCookedFood .lchatchila)).floorRuling == .mutar)
  assertTrue "Audit #3b (SA 103:5): cooking l'chatchila in clean Eino Ben Yomo treif pot -> ASSUR D'Rabbanan"
    (letI : NatBarNatLchatchilaRule := ⟨false⟩; letI : CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     (evalEatCookedPareveWith cleanOldTreif false .pareve .cookLchatchilaInPot).floorRuling == .assur .derabanan)

  let dirtyDairy : Utensil := ⟨.dairy, true, true⟩
  assertTrue "Audit #4a (SA 95:1): dirty dairy pot w/ 59x -> ASSUR; w/ 60x -> MUTAR b'dieved"
    (letI : NatBarNatLchatchilaRule := ⟨false⟩; letI : CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     (evalEatCookedPareveWith dirtyDairy false .meat (.eatAlreadyCookedFood .bdieved) false ⟨59, 1, 1⟩).floorRuling == .assur .derabanan &&
     (evalEatCookedPareveWith dirtyDairy false .meat (.eatAlreadyCookedFood .bdieved) false ⟨60, 1, 1⟩).floorRuling == .mutar)

  let cleanDairy : Utensil := ⟨.dairy, true, false⟩
  assertTrue "Audit #4b (Rema 95:2 / SA 96:1): charif in Ben Yomo dairy pot w/ 59x -> ASSUR; w/ 60x -> MUTAR b'dieved"
    (letI : NatBarNatLchatchilaRule := ⟨false⟩; letI : CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     (evalEatCookedPareveWith cleanDairy true .meat (.eatAlreadyCookedFood .bdieved) true ⟨59, 1, 1⟩).floorRuling == .assur .doraisa &&
     (evalEatCookedPareveWith cleanDairy true .meat (.eatAlreadyCookedFood .bdieved) true ⟨60, 1, 1⟩).floorRuling == .mutar)

  let dirtyOldTreif : Utensil := ⟨.nonKosherIssur .maachalosAsuros, false, true⟩
  assertTrue "Audit #4c (Rema 103:5): dirty Eino Ben Yomo treif pot w/ 59x -> ASSUR D'Oraisa; w/ 60x -> MUTAR"
    (letI : NatBarNatLchatchilaRule := ⟨false⟩; letI : CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     (evalEatCookedPareveWith dirtyOldTreif false .pareve (.eatAlreadyCookedFood .bdieved) false ⟨59, 1, 1⟩).floorRuling == .assur .doraisa &&
     (evalEatCookedPareveWith dirtyOldTreif false .pareve (.eatAlreadyCookedFood .bdieved) false ⟨60, 1, 1⟩).floorRuling == .mutar)

  assertTrue "Audit #10 (Mechaber SA 103:6): Mechaber is listed on stringent (trueAnchors) side, NOT lenient side"
    (disputeCharifEinoBenYomo.trueAnchors.any (fun a => containsSubstr a "Mechaber") &&
     !(disputeCharifEinoBenYomo.falseAnchors.any (fun a => containsSubstr a "Mechaber")))

  return count

/-- Part 5: Exhaustive sweep over `Siman88` (SA & Rema YD 88:1–2) across ALL 3,584 table combinations
and ALL 8 `Shita88` triples. -/
private def runSiman88Sweep : HarnessM Nat := do
  let mut count : Nat := 0
  let roles : List TableRole := [.eatingTable, .prepOrStagingTable]
  let meats : List TableMeatPresence := [.none, .kosherLivestock, .chayahOrOf, .pareveOrFish]
  let dairies : List TableDairyPresence := [.none, .dairy]
  let dinersList : List DinerSetup :=
    [.singleDiner, .twoStrangers, .twoAcquainted, .twoAcquaintedStrictNonSiblings]
  let hekers : List TableHeker :=
    [ .none, .separateTablecloths, .dedicatedUnusedBread, .breadBeingEaten,
      .unusualDrinkingVesselUsed, .objectNotNormallyThere, .objectNormallyThere ]
  let sharedList : List SharedConsumables :=
    [false, true].flatMap fun c =>
    [false, true].flatMap fun b =>
    [false, true].map fun s =>
      { sharedCup := c, sharedBread := b, sharedSaltDish := s }
  let shitas := allShitas88
  for role in roles do
    for meatPres in meats do
      for dairyPres in dairies do
        for diners in dinersList do
          for heker in hekers do
            for shared in sharedList do
              count := count + 1
              let sc : TableScenario := ⟨role, meatPres, dairyPres, diners, heker, shared⟩
              let stepTree := deriveSiman88StepTree sc
              let res := (combineVerdictTrees [stepTree.map (·.verdict)]).toResolution
              assertTrue s!"Siman88 empty positions on {repr sc}" (!res.positions.isEmpty)
              for p in res.positions do
                assertTrue s!"Siman88 EMPTY CITATION on {repr sc}" (!p.result.receipts.isEmpty)
                assertTrue s!"Siman88 tier-ceiling violation (D'Oraisa) on {repr sc}"
                  (p.result.ruling != .assur .doraisa)
              for s in shitas do
                let expected :=
                  letI := s.singleDinerHeker
                  letI := s.strictNonSiblings
                  letI := s.unusualDrinkingVessel
                  (evalSiman88Verdict sc).floorRuling
                let actual := (stepTree.eval s.toValuation).verdict.floorRuling
                assertTrue s!"Siman88 tree/shita mismatch on {repr sc}" (actual == expected)
  return count

/-- Part 6: Exhaustive sweep over `Siman89` (SA & Rema YD 89:1–4):
`AfterMeatScenario` + `AfterDairyScenario` + `SurfaceOrKnifeQuery`, checking
`derive*StepTree` ↔ `eval*Verdict` across all `NamedPosek89` shitos + zero empty citations + D'Rabbanan tier ceiling. -/
private def runSiman89Sweep : HarnessM Nat := do
  let mut count : Nat := 0
  let poskim := YorehDeah.Siman89.allNamedPoskim89
  -- 6a. AfterMeatScenario sweep (2,688 scenarios)
  let priorMeats : List YorehDeah.Siman89.PriorMeatItem :=
    [ .none, .solidMeatLivestockOrChayah, .solidMeatPoultry, .chewedMeatForInfant,
      .meatFat, .meatDishOrBroth, .pareveCookedInMeatPot ]
  let nextDairies : List YorehDeah.Siman89.NextDairyTarget :=
    [.actualCheeseOrMilk, .dairyTavshil]
  let teethStates : List (Bool × Bool × Bool) :=
    [(false, false, false), (true, false, false), (false, true, false), (false, true, true)]
  for pm in priorMeats do
    for nd in nextDairies do
      for mins in [0, 30, 60, 90, 359, 360] do
        for bentched in [false, true] do
          for kh in [(false, false), (true, true)] do
            for (rem, removed, rinsed) in teethStates do
              for hw in [false, true] do
                count := count + 1
                let sc : YorehDeah.Siman89.AfterMeatScenario :=
                  { priorMeat := pm
                    nextDairy := nd
                    minutesElapsed := mins
                    clearedAndBentched := bentched
                    didKinuach := kh.1
                    didHadachah := kh.2
                    meatBetweenTeethRemaining := rem
                    removedMeatFromTeeth := removed
                    rinsedAfterRemovingTeethMeat := rinsed
                    handsWashed := hw }
                let stepTree := YorehDeah.Siman89.deriveAfterMeatStepTree sc
                let res := YorehDeah.Siman89.evalAfterMeatResolution sc
                assertTrue s!"Siman89 AfterMeat empty positions on {repr sc}" (!res.positions.isEmpty)
                for p in res.positions do
                  assertTrue s!"Siman89 AfterMeat EMPTY CITATION on {repr sc}" (!p.result.receipts.isEmpty)
                  assertTrue s!"Siman89 AfterMeat tier-ceiling violation on {repr sc}"
                    (p.result.ruling != .assur .doraisa)
                for pk in poskim do
                  let s := pk.shita89
                  let expected :=
                    letI := s.waitSixHours
                    letI := s.oneHourVsTosafos
                    letI := s.tavshilBasarWait
                    (YorehDeah.Siman89.evalAfterMeatVerdict sc).floorRuling
                  let actual := (stepTree.eval s.toValuation).verdict.floorRuling
                  assertTrue s!"Siman89 AfterMeat tree/posek mismatch ({repr pk}) on {repr sc}"
                    (actual == expected)
  -- 6b. AfterDairyScenario sweep (7,680 scenarios)
  let priorDairies : List YorehDeah.Siman89.PriorDairyItem :=
    [.none, .softCheeseOrMilk, .hardAgedCheese, .dairyDishTavshil]
  let nextMeats : List YorehDeah.Siman89.NextMeatTarget :=
    [.livestockOrChayah, .poultry]
  let handStates : List YorehDeah.Siman89.HandCleanState :=
    [ .unwashedUninspected, .inspectedCleanDaytime, .inspectedCleanNighttime,
      .washedWithWater, .washedWithNonWaterLiquid ]
  let kinuachs : List YorehDeah.Siman89.KinuachFood :=
    [.none, .breadOrValidSolid, .flourDatesOrLeafyVeg]
  for pd in priorDairies do
    for nm in nextMeats do
      for mins in [0, 30, 60, 360] do
        for bentched in [false, true] do
          for hst in handStates do
            for kin in kinuachs do
              for had in [false, true] do
                for touched in [false, true] do
                  for shamash in [false, true] do
                    count := count + 1
                    let sc : YorehDeah.Siman89.AfterDairyScenario :=
                      { priorDairy := pd
                        nextMeat := nm
                        minutesElapsed := mins
                        clearedAndBentched := bentched
                        hands := hst
                        kinuach := kin
                        hadachahWaterOrWine := had
                        touchedByHand := touched
                        isServerShamashOnly := shamash }
                    let stepTree := YorehDeah.Siman89.deriveAfterDairyStepTree sc
                    let res := YorehDeah.Siman89.evalAfterDairyResolution sc
                    assertTrue s!"Siman89 AfterDairy empty positions on {repr sc}" (!res.positions.isEmpty)
                    for p in res.positions do
                      assertTrue s!"Siman89 AfterDairy EMPTY CITATION on {repr sc}" (!p.result.receipts.isEmpty)
                      assertTrue s!"Siman89 AfterDairy tier-ceiling violation on {repr sc}"
                        (p.result.ruling != .assur .doraisa)
                    for pk in poskim do
                      let s := pk.shita89
                      let expected :=
                        letI := s.waitSixHours
                        letI := s.oneHourVsTosafos
                        letI := s.hardCheeseWait
                        letI := s.shamashWash
                        (YorehDeah.Siman89.evalAfterDairyVerdict sc).floorRuling
                      let actual := (stepTree.eval s.toValuation).verdict.floorRuling
                      assertTrue s!"Siman89 AfterDairy tree/posek mismatch ({repr pk}) on {repr sc}"
                        (actual == expected)
  -- 6c. SurfaceOrKnifeQuery sweep (all 8 cases)
  let surfaceQueries : List YorehDeah.Siman89.SurfaceOrKnifeQuery :=
    [ .leftoverDairyBreadOnTableBeforeMeat false,
      .leftoverDairyBreadOnTableBeforeMeat true,
      .eatOppositeOnUsedTablecloth false,
      .eatOppositeOnUsedTablecloth true,
      .cutColdOppositeFoodWithUsedKnife false,
      .cutColdOppositeFoodWithUsedKnife true,
      .cutBreadForDairyWithMeatKnife false,
      .cutBreadForDairyWithMeatKnife true ]
  for q in surfaceQueries do
    count := count + 1
    let stepTree := YorehDeah.Siman89.deriveSurfaceOrKnifeStepTree q
    let res := YorehDeah.Siman89.evalSurfaceOrKnifeResolution q
    assertTrue s!"Siman89 SurfaceOrKnife empty positions on {repr q}" (!res.positions.isEmpty)
    for p in res.positions do
      assertTrue s!"Siman89 SurfaceOrKnife EMPTY CITATION on {repr q}" (!p.result.receipts.isEmpty)
      assertTrue s!"Siman89 SurfaceOrKnife tier-ceiling violation on {repr q}"
        (p.result.ruling != .assur .doraisa)
    for pk in poskim do
      let s := pk.shita89
      let expected :=
        letI := s.knifeNeitzah
        (YorehDeah.Siman89.evalSurfaceOrKnifeVerdict q).floorRuling
      let actual := (stepTree.eval s.toValuation).verdict.floorRuling
      assertTrue s!"Siman89 SurfaceOrKnife tree/posek mismatch ({repr pk}) on {repr q}"
        (actual == expected)
  return count

/-- Part 7: Exhaustive sweep over `Lomdus.Siman89WaitingModels`:
all 64 boolean combinations of `WaitingMetzius` × `[0, 60, 359, 360]` min (256 states),
verifying `saRemaSynthesisModel` dominates both `rashiMoshachTaamModel` and `rambamBeinHaShinayimModel`,
plus all 3 canonical *nafkah minah* assertions! -/
private def runLomdus89Sweep : HarnessM Nat := do
  let mut count : Nat := 0
  for fibers in [false, true] do
    for chewed in [false, true] do
      for fat in [false, true] do
        for hardCheese in [false, true] do
          for teeth in [false, true] do
            for kh in [false, true] do
              for mins in [0, 60, 359, 360] do
                count := count + 1
                let m : WaitingMetzius :=
                  { solidMeatFibersInMouth := fibers
                    chewedWithoutSwallowing := chewed
                    lingeringMeatFatOrTaste := fat
                    hardAgedCheeseLingeringFat := hardCheese
                    visibleMeatBetweenTeeth := teeth
                    minutesElapsed := mins
                    performedKinuachAndHadachah := kh }
                let rRashi  := rashiMoshachTaamModel.evaluate m
                let rRambam := rambamBeinHaShinayimModel.evaluate m
                let rSynth  := saRemaSynthesisModel.evaluate m
                assertTrue s!"Lomdus89 saRema must dominate Rashi on {repr m}"
                  (rRashi.severity ≤ rSynth.severity)
                assertTrue s!"Lomdus89 saRema must dominate Rambam on {repr m}"
                  (rRambam.severity ≤ rSynth.severity)
                assertTrue s!"Lomdus89 tier-ceiling (never D'Oraisa) on {repr m}"
                  (rRashi != .assur .doraisa && rRambam != .assur .doraisa && rSynth != .assur .doraisa)
  -- All 3 Nafkah Minah assertions between Rashi & Rambam
  let mBroth : WaitingMetzius :=
    { solidMeatFibersInMouth := false, chewedWithoutSwallowing := false,
      lingeringMeatFatOrTaste := true, minutesElapsed := 60 }
  let dBroth := compareWaitingModels rashiMoshachTaamModel rambamBeinHaShinayimModel mBroth
  assertTrue "Lomdus89 Nafkah Minah 1 (Clear fatty broth): Rashi ASSUR vs. Rambam MUTAR"
    (dBroth.rulingA == .assur .derabanan && dBroth.rulingB == .mutar && dBroth.diverges)

  let mCheese : WaitingMetzius :=
    { hardAgedCheeseLingeringFat := true, minutesElapsed := 60, performedKinuachAndHadachah := true }
  let dCheese := compareWaitingModels rashiMoshachTaamModel rambamBeinHaShinayimModel mCheese
  assertTrue "Lomdus89 Nafkah Minah 2 (Hard aged cheese, Taz 89:4): Rashi ASSUR vs. Rambam MUTAR"
    (dCheese.rulingA == .assur .derabanan && dCheese.rulingB == .mutar && dCheese.diverges)

  let mInfant : WaitingMetzius :=
    { solidMeatFibersInMouth := true, chewedWithoutSwallowing := true,
      lingeringMeatFatOrTaste := false, minutesElapsed := 60 }
  let dInfant := compareWaitingModels rashiMoshachTaamModel rambamBeinHaShinayimModel mInfant
  assertTrue "Lomdus89 Nafkah Minah 3 (Lean chewed meat for infant): Rambam ASSUR vs. Rashi MUTAR"
    (dInfant.rulingA == .mutar && dInfant.rulingB == .assur .derabanan && dInfant.diverges)

  return count

/-- Part 8: Remaining Primary-Source Golden Checks (Audits #6, #7, #10 Shach, #11). -/
private def runGoldenSourceChecks : HarnessM Unit := do
  -- Audit #6: Human blood in kosher milk mixture vs standalone (SA & Rema YD 66:10)
  let humanBloodInMilk : FoodMixture :=
    ⟨.human .blood, .liveAnimalMilk (.behemahTehorah .shor) false, false, .bdieved⟩
  assertTrue "Audit #6 (Rema 66:10): human blood in kosher milk mixture -> MUTAR L'Kuli Alma"
    (let res := evalResolution humanBloodInMilk (.eat (.cooked .fire))
     res.isKuliAlma && res.positions.all (fun p => p.result.ruling == .mutar))
  assertTrue "Audit #6 (SA 66:10): standalone human blood -> ASSUR D'Rabbanan (Mar'is Ayin)"
    ((YorehDeah.Siman66.evalHumanBloodVerdict false).floorRuling == .assur .derabanan)

  -- Audit #7: Cold beef + almond milk without almonds (Shach YD 87:6)
  let coldBeefAlmond : FoodMixture :=
    ⟨.behemahTehorah .shor .flesh, .pareveSubstitute, false, .lchatchila⟩
  let remaCold := evalFullPsakWithShita ShitaRema.bundle coldBeefAlmond (.eat .cold)
  let shachCold := evalFullPsakWithShita ShitaShach.bundle coldBeefAlmond (.eat .cold)
  assertTrue "Audit #7 (Shach 87:6): cold beef + almond milk -> MUTAR under Rema (almonds only needed when cooked)"
    (remaCold.ruling == .mutar)
  assertTrue "Audit #7 (Shach 87:6): cold beef + almond milk -> ASSUR D'Rabbanan under Shach"
    (shachCold.ruling == .assur .derabanan)

  -- Audit #10: Shach holds chicken cooked in almond milk requires almonds (YD 87 s.k. 6)
  let cookedChickenAlmond : FoodMixture :=
    ⟨.ofTahor .flesh, .pareveSubstitute, false, .lchatchila⟩
  let shachChicken := evalFullPsakWithShita ShitaShach.bundle cookedChickenAlmond (.eat (.cooked .fire))
  assertTrue "Audit #10 (Shach 87 s.k. 6): Shach forbids chicken cooked in almond milk without almonds"
    (shachChicken.ruling == .assur .derabanan)
  assertTrue "Audit #10 (Shach 87 s.k. 6): Shach listed in trueAnchors of disputeMarisAyinOnDerabanan"
    (disputeMarisAyinOnDerabanan.trueAnchors.any (fun a => containsSubstr a "Shach") &&
     !(disputeMarisAyinOnDerabanan.falseAnchors.any (fun a => containsSubstr a "Shach")))

  -- Audit #11: Rema 87:10 citation check (NOT "SA 87:10") & Rambam chayah milk anchor ID
  let vRema87_10 := evalSiman87CheeseRennetBdieved .stomachMilkSaltedCurdledKarush 10 1 false
  assertTrue "Audit #11 (Rema 87:10): salted curdled stomach milk cites Rema YD 87:10"
    (match vRema87_10 with
     | .notApplicable _ c => containsSubstr c.source "Rema YD 87:10"
     | .applies _ _ _ | .needsPosek _ _ _ _ => false)
  assertTrue "Audit #11: anchorChayahMilk.id is RAMBAM.MA.9.4.chayah_milk"
    (Seif03a.anchorChayahMilk.id == "RAMBAM.MA.9.4.chayah_milk")
  assertTrue "Audit #11: Seif10.anchorKarushRennet.id is REMA.YD.87.10.karush"
    (Seif10.anchorKarushRennet.id == "REMA.YD.87.10.karush")

  -- Audit #11: Human flesh cites Tosafos & Rosh (Rema 79:1), NOT Ramban/Rashba
  let humanFleshV := YorehDeah.Siman79.evalFleshEatingVerdict (.human .flesh)
  assertTrue "Audit #11 (Rema 79:1): human flesh cites Tosafos/Rosh"
    (match humanFleshV with
     | .applies _ _ c => containsSubstr c.principle "Tosafos" && containsSubstr c.principle "Rosh"
     | .notApplicable _ _ | .needsPosek _ _ _ _ => false)

  -- Round-2 Regressions:
  -- (a) Pork & non-kosher fetus cooked in pig milk under Rema 87:4 -> ASSUR D'Rabbanan (not MUTAR!)
  let porkInPigMilk : FoodMixture :=
    ⟨.behemahTemeah .flesh, .liveAnimalMilk .behemahTemeah false, false, .lchatchila⟩
  let fetusInPigMilk : FoodMixture :=
    ⟨.behemahTemeah .shalilFetus, .liveAnimalMilk .behemahTemeah false, false, .lchatchila⟩
  assertTrue "Round-2 (Rema 87:4): pork cooked in pig milk -> ASSUR D'Rabbanan (Rema), MUTAR (Mechaber)"
    ((evalFullPsakForPosek .rema porkInPigMilk (.cook .fire)).ruling == .assur .derabanan &&
     (evalFullPsakForPosek .mechaber porkInPigMilk (.cook .fire)).ruling == .mutar &&
     (evalFullPsakForPosek .rema fetusInPigMilk (.cook .fire)).ruling == .assur .derabanan)

  -- (b) Fish + almond milk receipt is truthful (does not claim "Heker present")
  let fishAlmond : FoodMixture := ⟨.dagTahor .flesh, .pareveSubstitute, false, .lchatchila⟩
  let fishRes := evalFullPsakForPosek .rema fishAlmond (.eat (.cooked .fire))
  assertTrue "Round-2 (Receipt Truthfulness): fish + almond milk does not falsely cite Heker present"
    (fishRes.ruling == .mutar &&
     fishRes.receipts.all (fun c => !containsSubstr c.principle "Heker present"))

  -- (c) Chanan edge case: piece=50, rest=30, drop=1 -> restOfPot <= hitPiece (never D'Oraisa!)
  let chananEdge : ChananDropScenario :=
    { dropKind := .otherTorahIssur, dropVol := 1, pieceVol := 50, restOfPotVol := 30,
      stirring := .stirredLaterOnly, isDavukOrFullyOutOfGravy := true }
  assertTrue "Round-2 (YD 92:4 Hit-Piece Dominance): piece=50 + rest=30 >= 60*1 -> rest D'Rabbanan under Rema, MUTAR under Mechaber"
    ((@evalChananRestOfPot ⟨false⟩ chananEdge).floorRuling == .mutar &&
     (@evalChananRestOfPot ⟨true⟩ chananEdge).floorRuling == .assur .derabanan &&
     (@evalChananHitPiece ⟨true⟩ chananEdge).floorRuling == .assur .derabanan)

private def maxRuling (a b : Ruling) : Ruling :=
  if a.severity ≥ b.severity then a else b

/-- Clean-room reference oracle for SA & Rema YD 92:1–4 (*Chanan*). -/
private def oracleChanan (appliesOther : Bool) (sc : ChananDropScenario) : Ruling × Ruling :=
  let has60 (perm forb : Nat) : Bool := forb == 0 || perm ≥ 60 * forb
  if sc.dropVol == 0 || has60 sc.pieceVol sc.dropVol then
    (.mutar, .mutar)
  else
    let wholeHas60 := has60 (sc.pieceVol + sc.restOfPotVol) sc.dropVol
    let restHas60Drop := has60 sc.restOfPotVol sc.dropVol
    let restHas60Chanan := has60 sc.restOfPotVol (sc.pieceVol + sc.dropVol)
    match sc.stirring with
    | .stirredOrCoveredInitially =>
      if wholeHas60 then (.mutar, .mutar) else (.assur .doraisa, .assur .doraisa)
    | .neverStirredOrCovered =>
      (.assur .doraisa, if restHas60Drop then .mutar else .assur .doraisa)
    | .stirredLaterOnly =>
      match sc.dropKind with
      | .milkOnMeat =>
        (.assur .doraisa, if restHas60Chanan then .mutar else .assur .doraisa)
      | .otherTorahIssur =>
        if !wholeHas60 then
          let rest :=
            if !appliesOther || !sc.isDavukOrFullyOutOfGravy then .assur .doraisa
            else if restHas60Chanan then .mutar
            else .assur .doraisa
          (.assur .doraisa, rest)
        else
          let hit := if appliesOther then .assur .derabanan else .mutar
          let rest :=
            if !appliesOther || !sc.isDavukOrFullyOutOfGravy then .mutar
            else if restHas60Chanan then .mutar
            else .assur .derabanan
          (hit, rest)

/-- Clean-room reference oracle for SA YD 98:1/9, 99:5, 100:1, 101:1, 87:11 (*CookedPot*). -/
private def oracleCookedPot (pot : CookedPot) : Ruling :=
  let ings := pot.ingredients
  let totalVol : Nat := ings.foldl (fun acc x => acc + x.volume) 0
  let rSpecial := ings.foldl (fun acc x =>
    match x.status with
    | .permitted => acc
    | .forbidden _ t =>
      if x.isBeryah || x.isDavarChashuv || (x.volume > 0 && x.isSoleMaamid) then
        maxRuling acc (.assur t)
      else acc) .mutar
  let activeForb := ings.filter (fun x => x.isForbidden && x.volume > 0)
  let issIds := activeForb.foldl (fun acc x =>
    match x.status with
    | .forbidden id _ => if id ∈ acc then acc else acc ++ [id]
    | .permitted => acc) []
  let rBitul := issIds.foldl (fun acc id =>
    let matching := activeForb.filter (fun x =>
      match x.status with | .forbidden id' _ => id' == id | .permitted => false)
    let issVol : Nat := matching.foldl (fun s x => s + x.volume) 0
    let dorVol : Nat := matching.foldl (fun s x =>
      match x.status with | .forbidden _ .doraisa => s + x.volume | .forbidden _ .derabanan | .permitted => s) 0
    let otherVol : Nat := totalVol - issVol
    if otherVol ≥ 60 * issVol then acc
    else if dorVol > 0 && !(otherVol ≥ 60 * dorVol) then maxRuling acc (.assur .doraisa)
    else maxRuling acc (.assur .derabanan)) .mutar
  let rIntrinsic := maxRuling rSpecial rBitul
  if rIntrinsic != .mutar then
    rIntrinsic
  else if activeForb.isEmpty then
    .mutar
  else
    match pot.queryKind with
    | .eatAccidentalMixture | .eatAfterDeliberateBitul false => .mutar
    | .deliberateMixLchatchila | .eatAfterDeliberateBitul true => .assur .derabanan

/-- Clean-room reference oracle for SA & Rema YD 95:1–2, 96:1, 103:5–6 (*UtensilTransfer*). -/
private def oracleUtensilTransfer
    (s : ShitaNatBarNat) (pot : Utensil) (isCharif : Bool) (comp : FlavorKind)
    (q : UtensilQuery) (cooked : Bool) (vols : UtensilCookingVols) : Ruling :=
  let has60 (perm forb : Nat) : Bool := forb == 0 || perm ≥ 60 * forb
  match comp with
  | .nonKosherIssur _ => .assur .doraisa
  | .pareve | .meat | .dairy =>
    match pot.absorbed with
    | .pareve => .mutar
    | .nonKosherIssur _ =>
      if pot.hasActualResidueBein && !has60 vols.foodVol vols.residueVol then
        .assur .doraisa
      else
        let effRes := if pot.hasActualResidueBein then vols.residueVol else 0
        let base :=
          if pot.benYomo then
            if has60 vols.foodVol (effRes + vols.absorbedPotVol) then
              match q with | .cookLchatchilaInPot => .assur .derabanan | .eatAlreadyCookedFood _ => .mutar
            else .assur .doraisa
          else if isCharif && s.charifEinoBenYomo.rejuvenatesStaleTaste then
            if has60 vols.foodVol (effRes + vols.absorbedPotVol) then
              match q with | .cookLchatchilaInPot => .assur .derabanan | .eatAlreadyCookedFood _ => .mutar
            else .assur .doraisa
          else
            match q with | .cookLchatchilaInPot => .assur .derabanan | .eatAlreadyCookedFood _ => .mutar
        if pot.hasActualResidueBein && q == .cookLchatchilaInPot && base == .mutar then
          .assur .derabanan
        else base
    | .meat | .dairy =>
      if !pot.absorbed.conflictsBasarBeChalav comp then .mutar
      else if pot.hasActualResidueBein && !has60 vols.foodVol vols.residueVol then
        if cooked then .assur .doraisa else .assur .derabanan
      else
        let effRes := if pot.hasActualResidueBein then vols.residueVol else 0
        let base :=
          if pot.benYomo then
            if isCharif then
              if has60 vols.foodVol (effRes + vols.absorbedPotVol) then
                match q with
                | .cookLchatchilaInPot => .assur .derabanan
                | .eatAlreadyCookedFood .lchatchila =>
                  if !s.natBarNatLchatchila.permitsLchatchila then .assur .derabanan else .mutar
                | .eatAlreadyCookedFood .bdieved => .mutar
              else
                if cooked then .assur .doraisa else .assur .derabanan
            else
              match q with
              | .eatAlreadyCookedFood .bdieved => .mutar
              | .cookLchatchilaInPot | .eatAlreadyCookedFood .lchatchila =>
                if s.natBarNatLchatchila.permitsLchatchila then .mutar else .assur .derabanan
          else if isCharif && s.charifEinoBenYomo.rejuvenatesStaleTaste then
            if has60 vols.foodVol (effRes + vols.absorbedPotVol) then
              match q with | .cookLchatchilaInPot => .assur .derabanan | .eatAlreadyCookedFood _ => .mutar
            else .assur .derabanan
          else .mutar
        if pot.hasActualResidueBein && q == .cookLchatchilaInPot && base == .mutar then
          .assur .derabanan
        else base

/-- Part 9: Layer-2 Universal Metamorphic Invariants + Layer-3 Clean-Room Reference Oracles
across Siman 87, Siman 89, Siman 92 (3,360 scenarios × 2 shitas), Multi-Ingredient CookedPot
(5,784 pots), and UtensilTransfer (15,360 scenarios × 4 shitas). -/
private def runMetamorphicAndOracleAudit : HarnessM (Nat × Nat × Nat) := do
  -- 9A. Siman 87 universal metamorphic monotonicity + activeIssurim consistency + receipt truthfulness
  for meat in allMeatPortions do
    for liquid in allMilkSubstances do
      for pk in allNamedPoskim do
        for act in allMixtureActions do
          let resL := evalFullPsakForPosek pk ⟨meat, liquid, false, .lchatchila⟩ act
          let resB := evalFullPsakForPosek pk ⟨meat, liquid, false, .bdieved⟩ act
          let resH := evalFullPsakForPosek pk ⟨meat, liquid, true, .lchatchila⟩ act
          assertTrue s!"Siman87 bdieved > lchatchila on {repr meat}/{repr liquid}/{repr pk}/{repr act}"
            (resB.ruling.severity ≤ resL.ruling.severity)
          assertTrue s!"Siman87 heker=true > heker=false on {repr meat}/{repr liquid}/{repr pk}/{repr act}"
            (resH.ruling.severity ≤ resL.ruling.severity)
          assertTrue s!"Siman87 activeIssurim mismatch on {repr meat}/{repr liquid}/{repr pk}/{repr act}"
            ((resL.ruling == .mutar) == resL.activeIssurim.isEmpty)
          match act with
          | .benefit _ =>
            assertTrue s!"Siman87 benefit returned D'Rabbanan on {repr meat}/{repr liquid}/{repr pk}"
              (resL.ruling != .assur .derabanan)
          | .cook _ | .eat _ => pure ()
        let rCold := (evalFullPsakForPosek pk ⟨meat, liquid, false, .lchatchila⟩ (.eat .cold)).ruling.severity
        let rFire := (evalFullPsakForPosek pk ⟨meat, liquid, false, .lchatchila⟩ (.eat (.cooked .fire))).ruling.severity
        assertTrue s!"Siman87 cold > cooked .fire on {repr meat}/{repr liquid}/{repr pk}" (rCold ≤ rFire)
        let rBenF := (evalFullPsakForPosek pk ⟨meat, liquid, false, .lchatchila⟩ (.benefit (.cooked .fire))).ruling.severity
        assertTrue s!"Siman87 benefit > eat on {repr meat}/{repr liquid}/{repr pk}" (rBenF ≤ rFire)
        let rCSm := (evalFullPsakForPosek pk ⟨meat, liquid, false, .lchatchila⟩ (.cook .smoked)).ruling.severity
        let rCHs := (evalFullPsakForPosek pk ⟨meat, liquid, false, .lchatchila⟩ (.cook .hotSprings)).ruling.severity
        let rCFi := (evalFullPsakForPosek pk ⟨meat, liquid, false, .lchatchila⟩ (.cook .fire)).ruling.severity
        assertTrue s!"Siman87 cook smoked/hotSprings > fire on {repr meat}/{repr liquid}/{repr pk}"
          (rCSm ≤ rCFi && rCHs ≤ rCFi)

  -- 9B. Chanan (YD 92:2-4): 3,360 scenarios × 2 shitas — Hit-Piece Dominance + Clean-Room Oracle
  let mut nCh : Nat := 0
  for dk in [DropIssurKind.milkOnMeat, DropIssurKind.otherTorahIssur] do
    for st in [StirringState.stirredOrCoveredInitially, StirringState.stirredLaterOnly, StirringState.neverStirredOrCovered] do
      for davuk in [false, true] do
        for hefsed in [false, true] do
          for dVol in [0, 1, 2, 5] do
            for pVol in [0, 1, 30, 50, 60] do
              for rVol in [0, 1, 30, 59, 60, 120, 3120] do
                nCh := nCh + 1
                let sc : ChananDropScenario :=
                  { dropKind := dk, dropVol := dVol, pieceVol := pVol,
                    restOfPotVol := rVol, stirring := st,
                    isDavukOrFullyOutOfGravy := davuk, hefsedMerubah := hefsed }
                for ap in [false, true] do
                  let vRest := (@evalChananRestOfPot ⟨ap⟩ sc).floorRuling
                  let vHit  := (@evalChananHitPiece ⟨ap⟩ sc).floorRuling
                  assertTrue s!"Chanan HIT-PIECE DOMINANCE VIOLATED on {repr sc} (ap={ap}): rest={repr vRest} > hit={repr vHit}"
                    (vRest.severity ≤ vHit.severity)
                  let (oHit, oRest) := oracleChanan ap sc
                  assertTrue s!"Chanan hit oracle mismatch on {repr sc} (ap={ap}): got {repr vHit}, expected {repr oHit}"
                    (vHit == oHit)
                  assertTrue s!"Chanan rest oracle mismatch on {repr sc} (ap={ap}): got {repr vRest}, expected {repr oRest}"
                    (vRest == oRest)

  -- 9C. Multi-Ingredient CookedPot (YD 98-101): 5,784 pots — Reversal Invariance + Anti-Masking + Oracle
  let mut nPot : Nat := 0
  let forbBasis : List PotIngredient :=
    [ ⟨"dam0",      .forbidden .dam .doraisa, 0, false, false, false⟩,
      ⟨"dam1",      .forbidden .dam .doraisa, 1, false, false, false⟩,
      ⟨"dam5",      .forbidden .dam .doraisa, 5, false, false, false⟩,
      ⟨"damDrb10",  .forbidden .dam .derabanan, 10, false, false, false⟩,
      ⟨"chel1",     .forbidden .maachalosAsuros .doraisa, 1, false, false, false⟩,
      ⟨"bbcDrb10",  .forbidden .basarBeChalav .derabanan, 10, false, false, false⟩,
      ⟨"berDor0",   .forbidden .maachalosAsuros .doraisa, 0, true, false, false⟩,
      ⟨"berDrb0",   .forbidden .maachalosAsuros .derabanan, 0, true, false, false⟩,
      ⟨"berDor1",   .forbidden .dam .doraisa, 1, true, false, false⟩,
      ⟨"chashDrb1", .forbidden .basarBeChalav .derabanan, 1, false, true, false⟩,
      ⟨"chashDor1", .forbidden .maachalosAsuros .doraisa, 1, false, true, false⟩,
      ⟨"chashDor0", .forbidden .maachalosAsuros .doraisa, 0, false, true, false⟩,
      ⟨"maamDor1",  .forbidden .maachalosAsuros .doraisa, 1, false, false, true⟩,
      ⟨"maamDrb1",  .forbidden .basarBeChalav .derabanan, 1, false, false, true⟩,
      ⟨"maamDor0",  .forbidden .maachalosAsuros .doraisa, 0, false, false, true⟩ ]
  let forbCombos : List (List PotIngredient) :=
    [[]] ++ forbBasis.map (fun x => [x]) ++
    (forbBasis.flatMap fun x => forbBasis.map fun y => [x, y])
  let queryKinds : List PotQueryKind :=
    [ .eatAccidentalMixture, .deliberateMixLchatchila,
      .eatAfterDeliberateBitul true, .eatAfterDeliberateBitul false ]
  for soupVol in [0, 10, 59, 60, 500, 600] do
    let soup : PotIngredient := ⟨"soup", .permitted, soupVol, false, false, false⟩
    for combo in forbCombos do
      let ings := soup :: combo
      let rAcc := (evalCookedPotBitul ⟨ings, .eatAccidentalMixture⟩).floorRuling
      let rOth := (evalCookedPotBitul ⟨ings, .eatAfterDeliberateBitul false⟩).floorRuling
      let rNul := (evalCookedPotBitul ⟨ings, .eatAfterDeliberateBitul true⟩).floorRuling
      let rDel := (evalCookedPotBitul ⟨ings, .deliberateMixLchatchila⟩).floorRuling
      assertTrue s!"CookedPot queryKind monotonicity violated on soup={soupVol}"
        (rAcc == rOth && rNul == rDel && rAcc.severity ≤ rNul.severity)
      for qk in queryKinds do
        nPot := nPot + 1
        let pot : CookedPot := ⟨ings, qk⟩
        let v := (evalCookedPotBitul pot).floorRuling
        let vRev := (evalCookedPotBitul ⟨ings.reverse, qk⟩).floorRuling
        assertTrue s!"CookedPot REVERSAL INVARIANCE VIOLATED on soup={soupVol}/{repr qk}: fwd={repr v}, rev={repr vRev}"
          (v == vRev)
        let expected := oracleCookedPot pot
        assertTrue s!"CookedPot oracle mismatch on soup={soupVol}/{repr qk}: got {repr v}, expected {repr expected}"
          (v == expected)

  -- 9D. UtensilTransfer (YD 95-96, 103): 15,360 scenarios × 4 shitas — 6-Axis Monotonicity + Oracle
  let mut nNatFull : Nat := 0
  let flavors : List FlavorKind := [.pareve, .meat, .dairy, .nonKosherIssur .maachalosAsuros]
  let queries : List UtensilQuery :=
    [.cookLchatchilaInPot, .eatAlreadyCookedFood .lchatchila, .eatAlreadyCookedFood .bdieved]
  for abs in flavors do
    for byo in [false, true] do
      for dirty in [false, true] do
        for isCharif in [false, true] do
          for comp in flavors do
            for q in queries do
              for cooked in [false, true] do
                for fVol in [0, 10, 59, 60, 120] do
                  for rVol in [0, 1] do
                    for pVol in [0, 1] do
                      nNatFull := nNatFull + 1
                      let pot : Utensil := ⟨abs, byo, dirty⟩
                      let vols : UtensilCookingVols := ⟨fVol, rVol, pVol⟩
                      for s in allShitasNat do
                        let actual := (@evalEatCookedPareveWith s.natBarNatLchatchila s.charifEinoBenYomo
                          pot isCharif comp q cooked vols).floorRuling
                        let expected := oracleUtensilTransfer s pot isCharif comp q cooked vols
                        assertTrue s!"UtensilTransfer oracle mismatch on {repr pot}/{repr comp}/{repr q}: got {repr actual}, expected {repr expected}"
                          (actual == expected)
  for s in allShitasNat do
    let evalSev (pot : Utensil) (isCharif : Bool) (comp : FlavorKind)
        (q : UtensilQuery) (cooked : Bool) (vols : UtensilCookingVols) : Nat :=
      (@evalEatCookedPareveWith s.natBarNatLchatchila s.charifEinoBenYomo
        pot isCharif comp q cooked vols).floorRuling.severity
    for abs in flavors do
      for comp in flavors do
        for cooked in [false, true] do
          for byo in [false, true] do
            for dirty in [false, true] do
              for isCharif in [false, true] do
                let pot : Utensil := ⟨abs, byo, dirty⟩
                let v120 := evalSev pot isCharif comp (.eatAlreadyCookedFood .bdieved) cooked ⟨120, 1, 1⟩
                let v60  := evalSev pot isCharif comp (.eatAlreadyCookedFood .bdieved) cooked ⟨60, 1, 1⟩
                let v59  := evalSev pot isCharif comp (.eatAlreadyCookedFood .bdieved) cooked ⟨59, 1, 1⟩
                let v0   := evalSev pot isCharif comp (.eatAlreadyCookedFood .bdieved) cooked ⟨0, 1, 1⟩
                assertTrue "UtensilTransfer foodVol monotonicity violated"
                  (v120 ≤ v60 && v60 ≤ v59 && v59 ≤ v0)
                let rBd := evalSev pot isCharif comp (.eatAlreadyCookedFood .bdieved) cooked ⟨59, 1, 1⟩
                let rLc := evalSev pot isCharif comp (.eatAlreadyCookedFood .lchatchila) cooked ⟨59, 1, 1⟩
                let rCk := evalSev pot isCharif comp .cookLchatchilaInPot cooked ⟨59, 1, 1⟩
                assertTrue "UtensilTransfer query monotonicity violated" (rBd ≤ rLc && rLc ≤ rCk)

  -- 9E. Siman 89 waiting-time monotonicity (more elapsed minutes -> never stricter)
  for pk in YorehDeah.Siman89.allNamedPoskim89 do
    let s := pk.shita89
    for pm in [YorehDeah.Siman89.PriorMeatItem.solidMeatLivestockOrChayah, .solidMeatPoultry, .meatDishOrBroth, .pareveCookedInMeatPot] do
      for bentched in [false, true] do
        let evalM (mins : Nat) : Nat :=
          (@YorehDeah.Siman89.evalAfterMeatVerdict s.waitSixHours s.oneHourVsTosafos s.tavshilBasarWait
            { priorMeat := pm, nextDairy := .actualCheeseOrMilk, minutesElapsed := mins,
              clearedAndBentched := bentched, didKinuach := false, didHadachah := false,
              meatBetweenTeethRemaining := false, removedMeatFromTeeth := false,
              rinsedAfterRemovingTeethMeat := false, handsWashed := true }).floorRuling.severity
        assertTrue s!"Siman89 waiting monotonicity violated on {repr pk}/{repr pm}"
          (evalM 360 ≤ evalM 301 && evalM 301 ≤ evalM 180 && evalM 180 ≤ evalM 60 && evalM 60 ≤ evalM 0)

  return (nCh, nPot, nNatFull)

def main : IO Unit := do
  let ((n87, nRen, nTaar, nNat, n88, n89, nLom, (nCh, nPot, nNatFull)), st) ← (do
    let n87  ← runSiman87Sweep
    let nRen ← runRennetSweep
    let nTaar ← runTaaruvosSweep
    let nNat ← runNatBarNatSweep
    let n88  ← runSiman88Sweep
    let n89  ← runSiman89Sweep
    let nLom ← runLomdus89Sweep
    runGoldenSourceChecks
    let nMeta ← runMetamorphicAndOracleAudit
    return (n87, nRen, nTaar, nNat, n88, n89, nLom, nMeta)).run {}
  if st.failures.isEmpty then
    IO.println s!"3-LAYER EXHAUSTIVE HARNESS PASSED: {st.checks} assertions verified clean across:"
    IO.println s!"  - Siman 87 + BaselineKashrus: {n87} scenarios (ShechitaStatus + 8 UnlaidEggStates, 256-shita tree equiv, metamorphic + receipts)"
    IO.println s!"  - Rennet (YD 87:10-11):       {nRen} scenarios (vol=0 always MUTAR, Rema 87:10 citation)"
    IO.println s!"  - Ta'aruvos & Chanan:         {nTaar} base + {nCh} Chanan×2 (hit-piece dominance + oracle) + {nPot} CookedPot (reversal invariance + oracle)"
    IO.println s!"  - UtensilTransfer (95-96,103):{nNat} base + {nNatFull}×4 (6-axis monotonicity + clean-room oracle)"
    IO.println s!"  - Siman 88 (Table Heker):     {n88} scenarios (all 8 Shita88 triples, 0 empty citations, D'Rabbanan ceiling)"
    IO.println s!"  - Siman 89 (Waiting/Cleanse): {n89} scenarios (AfterMeat + AfterDairy + Surface/Knife + waiting monotonicity)"
    IO.println s!"  - Lomdus Siman 89 Models:     {nLom} states (all 64 boolean combos x 4 times + all 3 Rashi vs. Rambam nafkah minos)"
    IO.println s!"  - All Round-1 (14) + Round-2 regressions verified!"
  else
    IO.eprintln s!"EXHAUSTIVE HARNESS FAILED: {st.failures.size} failure(s) out of {st.checks} assertions:"
    for msg in st.failures.extract 0 25 do
      IO.eprintln s!"  FAIL: {msg}"
    IO.Process.exit 1
