import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.YorehDeah.Siman98
import HalachaLib.YorehDeah.Siman99
import HalachaLib.YorehDeah.Siman100
import HalachaLib.YorehDeah.Siman101

/-!
# `HalachaLib.Pipelines.PotBitul` — Cross-Siman Multi-Ingredient Pot *Bitul* Pipeline (YD 98–101)

Thin cross-Siman orchestration pipeline composing four standalone 1-Siman-per-file modules
(defining NO new halachic law—only orchestrating their rules with severity-preserving priority):
- `HalachaLib.YorehDeah.Siman98` — Per-*issur* 60× *Bitul b'Shishim* where distinct *issurim*
  join *heter* (`SA YD 98:1 & 98:9`) with exact *D'Oraisa*/*D'Rabbanan* tier separation
- `HalachaLib.YorehDeah.Siman99` — *Ein Mevatlin Issur L'Chatchila* & *ולשאר כל אדם מותר*
  (`SA YD 99:5` on `PotQueryKind`) and *Sole Ma'amid* (`SA & Rema YD 87:11 / 99`)
- `HalachaLib.YorehDeah.Siman100` — Zero-volume-inclusive *Beryah Lo Batlah* (`SA YD 100:1 & 100:3`)
- `HalachaLib.YorehDeah.Siman101` — *Chatichah Ha'Re'uyah L'Hiskabed / Davar Chashuv* (`SA & Rema YD 101:1`)

Severity-preserving orchestration:
1. Evaluate ALL active non-nullifiability mechanisms (`Siman100` *Beryah* at ANY volume incl. 0,
   `Siman101` *Davar Chashuv*, `Siman99` *Sole Ma'amid*, and `Siman98` per-*issur* `< 60×`) and
   select the strictly highest `ProhibitionSeverity` (*Kares* > *Lav* > *D'Rabbanan*), guaranteeing
   that a Rabbinic lock can NEVER downgrade an un-nullified *D'Oraisa — Kares* *issur*, and a
   nullified *D'Oraisa* *issur* can NEVER upgrade a Rabbinic lock or failing *D'Rabbanan* *issur*!
2. If no lock or `< 60×` failure applies:
   - If no positive-volume forbidden items remain → `.noForbidden` (`Siman98`)
   - Otherwise apply `Siman99.Seif05.seif_99_5_einMevatlin pot.queryKind` (`SA YD 99:5`).
-/

namespace HalachaLib.Pipelines.PotBitul

open HalachaLib
open HalachaLib.YorehDeah

/-! ## 1. Cross-Siman Prohibition Candidate & Pure Outcome Composition -/

/-- Non-nullifiable lock preventing 60× *Bitul* (composing YD 100:1, 101:1, and 87:11 / 99). -/
inductive NonNullifiableLock where
  | beryah
  | davarChashuv
  | soleMaamid
  deriving DecidableEq, Repr

/-- Active prohibition candidate detected on a pot's ingredients prior to *Ein Mevatlin* (YD 99:5). -/
inductive PotProhibitionCandidate where
  | beryah (locked : List PotIngredient) (iss : IssurId) (tier : NormTier)
  | davarChashuv (locked : List PotIngredient) (iss : IssurId) (tier : NormTier)
  | soleMaamid (locked : List PotIngredient) (iss : IssurId) (tier : NormTier)
  | belowSixtyFold (failing : List Siman98.FailingIssur) (strictest : Siman98.FailingIssur)
  deriving DecidableEq, Repr

/-- `NormTier` of an active `PotProhibitionCandidate`. -/
def PotProhibitionCandidate.tier : PotProhibitionCandidate → NormTier
  | .beryah _ _ t         => t
  | .davarChashuv _ _ t   => t
  | .soleMaamid _ _ t     => t
  | .belowSixtyFold _ s   => s.tier

/-- Fine-grained `ProhibitionSeverity` of an active `PotProhibitionCandidate`
(preserving *Kares* > *Lav* > *Unspecified D'Oraisa* > *D'Rabbanan*). -/
def PotProhibitionCandidate.severity : PotProhibitionCandidate → ProhibitionSeverity
  | .beryah _ iss t       => issurSeverityForPot iss t
  | .davarChashuv _ iss t => issurSeverityForPot iss t
  | .soleMaamid _ iss t   => issurSeverityForPot iss t
  | .belowSixtyFold _ s   => s.severity

/-- Collect all active prohibition candidates across `Siman100`, `Siman101`, `Siman99`, and `Siman98`. -/
def activePotProhibitions (xs : List PotIngredient) : List PotProhibitionCandidate :=
  let ber :=
    let locked := Siman100.beryahLockedItems xs
    if locked.isEmpty then []
    else [.beryah locked (primaryForbiddenIssur locked) (strictestForbiddenTier locked)]
  let ch :=
    let locked := Siman101.davarChashuvLockedItems xs
    if locked.isEmpty then []
    else [.davarChashuv locked (primaryForbiddenIssur locked) (strictestForbiddenTier locked)]
  let ma :=
    let locked := Siman99.soleMaamidLockedItems xs
    if locked.isEmpty then []
    else [.soleMaamid locked (primaryForbiddenIssur locked) (strictestForbiddenTier locked)]
  let b60 :=
    let failing := Siman98.failingIssurim xs
    match Siman98.strictestFailingIssur? failing with
    | some s => [.belowSixtyFold failing s]
    | none   => []
  ber ++ ch ++ ma ++ b60

/-- Select the strictly highest-severity candidate from `cands` (ties preserve order:
`Beryah > DavarChashuv > SoleMaamid > Below60`). -/
def pickStrictestCandidate (cands : List PotProhibitionCandidate) :
    Option PotProhibitionCandidate :=
  cands.foldl (fun acc c =>
    match acc with
    | none      => some c
    | some best => if c.severity.rank > best.severity.rank then some c else some best) none

/-- Pure halachic outcome for multi-ingredient pot *Bitul b'Shishim* (SA YD 98–101). -/
inductive PotBitulOutcome where
  | prohibited (cand : PotProhibitionCandidate)
  | noForbidden
  | einMevatlinDeliberateLchatchila (iss : IssurId)
  | einMevatlinKnasNullifier (iss : IssurId)
  | einMevatlinThirdPartyOk (iss : IssurId)
  | bitulOk (iss : IssurId)
  deriving DecidableEq, Repr

/-- Pure evaluation of a multi-ingredient `CookedPot` under SA YD 98–101. -/
def evalCookedPotBitulOutcome (pot : CookedPot) : PotBitulOutcome :=
  match pickStrictestCandidate (activePotProhibitions pot.ingredients) with
  | some cand => .prohibited cand
  | none =>
    let forbItems := Siman98.positiveForbiddenItems pot.ingredients
    if forbItems.isEmpty then
      .noForbidden
    else
      let iss := primaryForbiddenIssur forbItems
      match Siman99.seif_99_5_einMevatlin pot.queryKind with
      | .permittedAccidental           => .bitulOk iss
      | .forbiddenDeliberateLchatchila => .einMevatlinDeliberateLchatchila iss
      | .forbiddenKnasNullifier        => .einMevatlinKnasNullifier iss
      | .permittedThirdParty           => .einMevatlinThirdPartyOk iss

/-- Map legacy `(ctx : RulingContext, intentional : Bool)` parameters to `PotQueryKind`
(Rule A exhaustive over `RulingContext`). -/
def queryKindOfContext : RulingContext → Bool → PotQueryKind
  | .lchatchila, _     => .deliberateMixLchatchila
  | .bdieved,    true  => .eatAfterDeliberateBitul true
  | .bdieved,    false => .eatAccidentalMixture

/-- Pure legacy functional entrypoint delegating to `evalCookedPotBitulOutcome`. -/
def evalPotBitulOutcome
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) : PotBitulOutcome :=
  evalCookedPotBitulOutcome ⟨pot, queryKindOfContext ctx intentional⟩

/-! ## 2. Display Helpers, Scope Cards & Citation Adapters -/

def potBitulCheckedDomains : List String :=
  [ "Ta'aruvos & Bitul b'Shishim (SA YD 98–101)" ]

def potBitulUncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)"
  , "Chanan — Chatichah Na'asis Neveilah (SA & Rema YD 92:2–4)"
  , "Utensil Bliyos & Nat bar Nat (SA YD 95–96, 103)"
  , "Tola'im / Insects & Bedikas Tola'im (SA YD 84)"
  , "Bishul Akum, Chalav Akum & Tevilas Keilim (SA YD 113–120)" ]

def potBitulAssumedMetzius : List String :=
  [ "All ingredient volumes are measured accurately in identical units."
  , "Non-nullifiable flags (Beryah — checked at any volume including 0, Davar Chashuv, Sole Ma'amid) reflect verified physical metzius."
  , "Distinct IssurId categories do not share identical taste (SA YD 98:9, Shach s.k. 33)."
  , "No unlisted forbidden ingredients or utensil bliyos are present." ]

/-- Render a `CookedPot` into deterministic `PsakReceipt.scenarioFacts`. -/
def cookedPotToScenarioFacts (pot : CookedPot) : List (String × String) :=
  let totalV := totalPotVol pot.ingredients
  let permV  := totalPermittedVol pot.ingredients
  let forbV  := totalForbiddenVol pot.ingredients
  let distinctCount := (distinctActiveIssurIds pot.ingredients).length
  [ ("Pot Ingredients", String.intercalate "; " (pot.ingredients.map HalachaLib.PotIngredient.pretty))
  , ("Total Pot Volume", s!"{totalV} units (permitted={permV}, forbidden={forbV})")
  , ("Distinct Active Issurim (SA YD 98:9)", toString distinctCount)
  , ("Query Kind (SA YD 99:5)", pot.queryKind.pretty) ]

/-- Legacy wrapper rendering `(pot, ctx, intentional)` into `PsakReceipt.scenarioFacts`. -/
def potToScenarioFacts
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) :
    List (String × String) :=
  cookedPotToScenarioFacts ⟨pot, queryKindOfContext ctx intentional⟩

/-- Render a `PotProhibitionCandidate` into its citation-bearing `ScopedVerdict`. -/
def renderCandidateVerdict : PotProhibitionCandidate → ScopedVerdict
  | .beryah _ iss tier =>
    Siman100.Seif01.evalBeryahLockVerdict iss tier
  | .davarChashuv _ iss tier =>
    Siman101.Seif01.evalDavarChashuvLockVerdict iss tier
  | .soleMaamid _ iss tier =>
    Siman99.Seif05.evalSoleMaamidLockVerdict iss tier
  | .belowSixtyFold _ strictest =>
    match strictest.tier with
    | .doraisa =>
      .applies strictest.issur .doraisa
        ⟨Siman98.anchorYD98_9_distinct_issurim.ref,
         s!"Insufficient 60x for D'Oraisa volume ({strictest.forbVol}) against non-same-issur volume ({strictest.otherVol})"⟩
    | .derabanan =>
      .applies strictest.issur .derabanan
        ⟨Siman98.anchorYD98_9_distinct_issurim.ref,
         s!"Insufficient 60x for D'Rabbanan/remaining issur volume ({strictest.forbVol}) against non-same-issur volume ({strictest.otherVol})"⟩

/-- Citation-bearing evaluation of a multi-ingredient `CookedPot` under SA YD 98–101. -/
def evalCookedPotBitul (pot : CookedPot) : ScopedVerdict :=
  match evalCookedPotBitulOutcome pot with
  | .prohibited cand =>
    renderCandidateVerdict cand
  | .noForbidden =>
    .notApplicable (.custom "Taaruvos") Siman98.anchorYD98_no_issur.toCitation
  | .einMevatlinDeliberateLchatchila iss =>
    Siman99.Seif05.evalEinMevatlinVerdict iss .deliberateMixLchatchila
  | .einMevatlinKnasNullifier iss =>
    Siman99.Seif05.evalEinMevatlinVerdict iss (.eatAfterDeliberateBitul true)
  | .einMevatlinThirdPartyOk iss =>
    Siman99.Seif05.evalEinMevatlinVerdict iss (.eatAfterDeliberateBitul false)
  | .bitulOk iss =>
    Siman99.Seif05.evalEinMevatlinVerdict iss .eatAccidentalMixture

/-- Legacy functional entrypoint delegating to `evalCookedPotBitul`. -/
def evalPotBitul
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) : ScopedVerdict :=
  evalCookedPotBitul ⟨pot, queryKindOfContext ctx intentional⟩

/-! ## 3. Constructive `Type`-Valued Derivation (`PotBitulDeriv`) & 4-Part `PsakReceipt` -/

/-- Emit distinct `IssurFinding`s for every forbidden item in `items`, preserving
all active *shemos issur* and fine-grained `ProhibitionSeverity` rungs (e.g., BOTH
`Ma'achalos Asuros [Lav]` AND `Dam [Kares]`). -/
def findingsForPotItems (items : List PotIngredient) (anchor : SourceAnchor) : List IssurFinding :=
  (items.filterMap fun x =>
    match x.status with
    | .permitted => none
    | .forbidden iss tier => some ⟨iss, issurSeverityForPot iss tier, anchor⟩).eraseDups

/-- Emit distinct `IssurFinding`s for every failing distinct *issur* in `Siman98.failingIssurim`,
preserving exact per-*issur* tiers (nullified *D'Oraisa* items are NEVER included!). -/
def findingsForFailingIssurim
    (failing : List Siman98.FailingIssur) (anchor : SourceAnchor) : List IssurFinding :=
  (failing.map fun f => ⟨f.issur, f.severity, anchor⟩).eraseDups

/-- Constructive `Type`-valued derivation for multi-ingredient `CookedPot` *Bitul b'Shishim*
(SA YD 98–101), preserving *Kares* > *Lav* > *D'Rabbanan*, distinct-*issur* independence (YD 98:9),
zero-volume *Beryah* (YD 100:1), and `PotQueryKind` *Ein Mevatlin* / third-party scope (YD 99:5). -/
inductive PotBitulDeriv (pot : CookedPot) : ScopedVerdict → Type where
  | beryah_lock
      (locked : List PotIngredient) (iss : IssurId) (tier : NormTier)
      (h_pick : pickStrictestCandidate (activePotProhibitions pot.ingredients) =
        some (.beryah locked iss tier)) :
      PotBitulDeriv pot (Siman100.Seif01.evalBeryahLockVerdict iss tier)
  | davar_chashuv_lock
      (locked : List PotIngredient) (iss : IssurId) (tier : NormTier)
      (h_pick : pickStrictestCandidate (activePotProhibitions pot.ingredients) =
        some (.davarChashuv locked iss tier)) :
      PotBitulDeriv pot (Siman101.Seif01.evalDavarChashuvLockVerdict iss tier)
  | sole_maamid_lock
      (locked : List PotIngredient) (iss : IssurId) (tier : NormTier)
      (h_pick : pickStrictestCandidate (activePotProhibitions pot.ingredients) =
        some (.soleMaamid locked iss tier)) :
      PotBitulDeriv pot (Siman99.Seif05.evalSoleMaamidLockVerdict iss tier)
  | below_sixty_fold
      (failing : List Siman98.FailingIssur) (strictest : Siman98.FailingIssur)
      (h_pick : pickStrictestCandidate (activePotProhibitions pot.ingredients) =
        some (.belowSixtyFold failing strictest)) :
      PotBitulDeriv pot (renderCandidateVerdict (.belowSixtyFold failing strictest))
  | no_forbidden
      (h_none : pickStrictestCandidate (activePotProhibitions pot.ingredients) = none)
      (h_empty : (Siman98.positiveForbiddenItems pot.ingredients).isEmpty = true) :
      PotBitulDeriv pot (.notApplicable (.custom "Taaruvos") Siman98.anchorYD98_no_issur.toCitation)
  | ein_mevatlin_deliberate_lchatchila
      (h_none : pickStrictestCandidate (activePotProhibitions pot.ingredients) = none)
      (forbItems : List PotIngredient)
      (h_forb : forbItems = Siman98.positiveForbiddenItems pot.ingredients)
      (h_ne : forbItems.isEmpty = false)
      (h_qk : pot.queryKind = .deliberateMixLchatchila) :
      PotBitulDeriv pot
        (Siman99.Seif05.evalEinMevatlinVerdict (primaryForbiddenIssur forbItems) .deliberateMixLchatchila)
  | ein_mevatlin_knas_nullifier
      (h_none : pickStrictestCandidate (activePotProhibitions pot.ingredients) = none)
      (forbItems : List PotIngredient)
      (h_forb : forbItems = Siman98.positiveForbiddenItems pot.ingredients)
      (h_ne : forbItems.isEmpty = false)
      (h_qk : pot.queryKind = .eatAfterDeliberateBitul true) :
      PotBitulDeriv pot
        (Siman99.Seif05.evalEinMevatlinVerdict (primaryForbiddenIssur forbItems) (.eatAfterDeliberateBitul true))
  | ein_mevatlin_third_party_ok
      (h_none : pickStrictestCandidate (activePotProhibitions pot.ingredients) = none)
      (forbItems : List PotIngredient)
      (h_forb : forbItems = Siman98.positiveForbiddenItems pot.ingredients)
      (h_ne : forbItems.isEmpty = false)
      (h_qk : pot.queryKind = .eatAfterDeliberateBitul false) :
      PotBitulDeriv pot
        (Siman99.Seif05.evalEinMevatlinVerdict (primaryForbiddenIssur forbItems) (.eatAfterDeliberateBitul false))
  | bitul_bshishim_ok
      (h_none : pickStrictestCandidate (activePotProhibitions pot.ingredients) = none)
      (forbItems : List PotIngredient)
      (h_forb : forbItems = Siman98.positiveForbiddenItems pot.ingredients)
      (h_ne : forbItems.isEmpty = false)
      (h_qk : pot.queryKind = .eatAccidentalMixture) :
      PotBitulDeriv pot
        (Siman99.Seif05.evalEinMevatlinVerdict (primaryForbiddenIssur forbItems) .eatAccidentalMixture)

def PotBitulDeriv.findings {pot : CookedPot} {v : ScopedVerdict} :
    PotBitulDeriv pot v → List IssurFinding
  | .beryah_lock locked _ _ _ =>
    findingsForPotItems locked Siman100.anchorYD100_1_beryah
  | .davar_chashuv_lock locked _ _ _ =>
    findingsForPotItems locked Siman101.anchorYD101_1_davar_chashuv
  | .sole_maamid_lock locked _ _ _ =>
    findingsForPotItems locked Siman99.anchorYD99_maamid_sole
  | .below_sixty_fold failing _ _ =>
    findingsForFailingIssurim failing Siman98.anchorYD98_9_distinct_issurim
  | .no_forbidden _ _ => []
  | .ein_mevatlin_deliberate_lchatchila _ forbItems _ _ _ =>
    [⟨primaryForbiddenIssur forbItems, .derabanan, Siman99.anchorYD99_5_ein_mevatlin⟩]
  | .ein_mevatlin_knas_nullifier _ forbItems _ _ _ =>
    [⟨primaryForbiddenIssur forbItems, .derabanan, Siman99.anchorYD99_5_ein_mevatlin⟩]
  | .ein_mevatlin_third_party_ok _ _ _ _ _ => []
  | .bitul_bshishim_ok _ _ _ _ _ => []

def PotBitulDeriv.toDerivationNode {pot : CookedPot} {v : ScopedVerdict} :
    PotBitulDeriv pot v → DerivationNode
  | .beryah_lock _ iss tier _ =>
    let sev := issurSeverityForPot iss tier
    .node "PotBitul.beryah_lock"
      s!"Whole forbidden creature (Beryah, SA YD 100:1 & 100:3) is never nullified at any volume -> ASSUR ({sev.pretty})"
      Siman100.anchorYD100_1_beryah
      [("totalPotVol", toString (totalPotVol pot.ingredients)),
       ("lock", "Beryah (YD 100:1 & 100:3, zero-volume inclusive)")] [] []
  | .davar_chashuv_lock _ iss tier _ =>
    let sev := issurSeverityForPot iss tier
    .node "PotBitul.davar_chashuv_lock"
      s!"Dignified forbidden piece (Davar Chashuv, SA & Rema YD 101:1) is never nullified -> ASSUR ({sev.pretty})"
      Siman101.anchorYD101_1_davar_chashuv
      [("totalPotVol", toString (totalPotVol pot.ingredients)),
       ("lock", "Davar Chashuv (YD 101:1)")] [] []
  | .sole_maamid_lock _ iss tier _ =>
    let sev := issurSeverityForPot iss tier
    .node "PotBitul.sole_maamid_lock"
      s!"Intrinsically forbidden sole Ma'amid (SA & Rema YD 87:11) is never nullified -> ASSUR ({sev.pretty})"
      Siman99.anchorYD99_maamid_sole
      [("totalPotVol", toString (totalPotVol pot.ingredients)),
       ("lock", "Davar HaMa'amid (YD 87:11 / 99)")] [] []
  | .below_sixty_fold _ strictest _ =>
    let sev := strictest.severity
    .node "PotBitul.below_sixty_fold"
      s!"Insufficient 60x non-same-issur volume (SA YD 98:1 & 98:9) -> ASSUR ({sev.pretty})"
      Siman98.anchorYD98_9_distinct_issurim
      [("issur", strictest.issur.pretty),
       ("nonSameIssurVol", toString strictest.otherVol),
       ("issurVol", toString strictest.forbVol),
       ("threshold_60x", s!"60 * {strictest.forbVol} = {60 * strictest.forbVol}"),
       ("witness", s!"{strictest.otherVol} < {60 * strictest.forbVol}")] [] []
  | .no_forbidden _ _ =>
    .node "PotBitul.no_forbidden"
      "No forbidden ingredients (and no zero-volume Beryah / Davar Chashuv) in pot -> Not Applicable"
      Siman98.anchorYD98_no_issur
      [("totalPotVol", toString (totalPotVol pot.ingredients)), ("forbiddenVol", "0")] [] []
  | .ein_mevatlin_deliberate_lchatchila _ _ _ _ _ =>
    .node "PotBitul.ein_mevatlin_deliberate_lchatchila"
      "60x exists, but Ein Mevatlin Issur L'Chatchila (SA YD 99:5) forbids deliberate nullification -> ASSUR (D'Rabbanan)"
      Siman99.anchorYD99_5_ein_mevatlin
      [("queryKind", pot.queryKind.pretty),
       ("totalPotVol", toString (totalPotVol pot.ingredients))] [] []
  | .ein_mevatlin_knas_nullifier _ _ _ _ _ =>
    .node "PotBitul.ein_mevatlin_knas_nullifier"
      "Deliberate (b'meizid) nullification is forbidden (k'nas, SA YD 99:5) to nullifier/beneficiary -> ASSUR (D'Rabbanan)"
      Siman99.anchorYD99_5_ein_mevatlin
      [("queryKind", pot.queryKind.pretty),
       ("totalPotVol", toString (totalPotVol pot.ingredients))] [] []
  | .ein_mevatlin_third_party_ok _ _ _ _ _ =>
    .node "PotBitul.ein_mevatlin_third_party_ok"
      "After deliberate nullification in 60x, permitted to all other people (ולשאר כל אדם מותר, SA YD 99:5) -> Not Applicable"
      Siman99.anchorYD99_5_others_permitted
      [("queryKind", pot.queryKind.pretty),
       ("totalPotVol", toString (totalPotVol pot.ingredients))] [] []
  | .bitul_bshishim_ok _ _ _ _ _ =>
    .node "PotBitul.bitul_bshishim_ok"
      "Accidental mixture nullified in 60x per distinct issur (SA YD 98:1 & 98:9) with no non-nullifiable lock -> Not Applicable"
      Siman98.anchorYD98_1_bitul_ok
      [("queryKind", pot.queryKind.pretty),
       ("totalPotVol", toString (totalPotVol pot.ingredients))] [] []

/-- Exhaustive constructive deriver for multi-ingredient `CookedPot` *Bitul b'Shishim* (SA YD 98–101). -/
def deriveCookedPotBitul (pot : CookedPot) : Σ v : ScopedVerdict, PotBitulDeriv pot v :=
  match h_pick : pickStrictestCandidate (activePotProhibitions pot.ingredients) with
  | some (.beryah locked iss tier) =>
    ⟨_, .beryah_lock locked iss tier h_pick⟩
  | some (.davarChashuv locked iss tier) =>
    ⟨_, .davar_chashuv_lock locked iss tier h_pick⟩
  | some (.soleMaamid locked iss tier) =>
    ⟨_, .sole_maamid_lock locked iss tier h_pick⟩
  | some (.belowSixtyFold failing strictest) =>
    ⟨_, .below_sixty_fold failing strictest h_pick⟩
  | none =>
    let forbItems := Siman98.positiveForbiddenItems pot.ingredients
    if h_empty : forbItems.isEmpty = true then
      ⟨_, .no_forbidden h_pick h_empty⟩
    else
      have h_ne : forbItems.isEmpty = false := Bool.eq_false_iff.mpr h_empty
      match h_qk : pot.queryKind with
      | .eatAccidentalMixture =>
        ⟨_, .bitul_bshishim_ok h_pick forbItems rfl h_ne h_qk⟩
      | .deliberateMixLchatchila =>
        ⟨_, .ein_mevatlin_deliberate_lchatchila h_pick forbItems rfl h_ne h_qk⟩
      | .eatAfterDeliberateBitul true =>
        ⟨_, .ein_mevatlin_knas_nullifier h_pick forbItems rfl h_ne h_qk⟩
      | .eatAfterDeliberateBitul false =>
        ⟨_, .ein_mevatlin_third_party_ok h_pick forbItems rfl h_ne h_qk⟩

/-- Package a `PotBitulDeriv` into a proof-carrying `CertifiedStep`. -/
def deriveCookedPotBitulStep (pot : CookedPot) : CertifiedStep :=
  let d := deriveCookedPotBitul pot
  { verdict := d.1, findings := d.2.findings, derivation := d.2.toDerivationNode }

/-- Legacy wrapper delegating to `deriveCookedPotBitulStep`. -/
def derivePotBitulStep
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) : CertifiedStep :=
  deriveCookedPotBitulStep ⟨pot, queryKindOfContext ctx intentional⟩

/-- **4-Part `PsakReceipt` Entrypoint (`CookedPot`, SA YD 98–101).** -/
def evalCookedPotBitulReceipt (title : String) (pot : CookedPot) : PsakReceipt :=
  composeCompoundReceipt
    title
    (cookedPotToScenarioFacts pot)
    [.leaf (deriveCookedPotBitulStep pot)]
    potBitulCheckedDomains
    potBitulUncheckedDomains
    potBitulAssumedMetzius

/-- Legacy 4-Part `PsakReceipt` entrypoint delegating to `evalCookedPotBitulReceipt`. -/
def evalPotBitulReceipt
    (title : String) (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) :
    PsakReceipt :=
  evalCookedPotBitulReceipt title ⟨pot, queryKindOfContext ctx intentional⟩

/-! ## 4. Multi-Ingredient Pot *Bitul*, *Kares*, Zero-Volume *Beryah* & Audit Theorems (SA YD 98–101) -/

/-- **Pot Bitul Monotonicity Theorem:** Adding any permitted ingredient to a pot
that already has 60× volume ALWAYS preserves 60× nullification! -/
theorem pot_bitul_monotone_in_permitted
    (x : PotIngredient) (xs : List PotIngredient)
    (h_perm : x.isForbidden = false)
    (h_60 : hasSixtyFold (totalPermittedVol xs) (totalForbiddenVol xs) = true) :
    hasSixtyFold (totalPermittedVol (x :: xs)) (totalForbiddenVol (x :: xs)) = true :=
  Siman98.pot_bitul_monotone_in_permitted x xs h_perm h_60

private theorem foldl_pickStrictest_ge
    (cs : List PotProhibitionCandidate) (init : Option PotProhibitionCandidate) :
    match cs.foldl (fun acc c =>
      match acc with
      | none => some c
      | some best => if c.severity.rank > best.severity.rank then some c else some best) init with
    | none => init = none ∧ cs = []
    | some best =>
      (∀ i, init = some i → i.severity.rank ≤ best.severity.rank) ∧
      (∀ c ∈ cs, c.severity.rank ≤ best.severity.rank) := by
  induction cs generalizing init with
  | nil =>
    cases init with
    | none => simp
    | some i => simp
  | cons c rest ih =>
    simp only [List.foldl_cons]
    cases init with
    | none =>
      have h := ih (some c)
      cases hres : rest.foldl (fun acc g =>
        match acc with
        | none => some g
        | some best => if g.severity.rank > best.severity.rank then some g else some best) (some c) with
      | none =>
        rw [hres] at h
        cases h.1
      | some best =>
        rw [hres] at h
        refine ⟨(fun i hi => by cases hi), fun g hg => ?_⟩
        cases List.mem_cons.mp hg with
        | inl heq => rw [heq]; exact h.1 c rfl
        | inr hmem => exact h.2 g hmem
    | some i =>
      by_cases hgt : c.severity.rank > i.severity.rank
      · simp only [hgt, ↓reduceIte]
        have h := ih (some c)
        cases hres : rest.foldl (fun acc g =>
          match acc with
          | none => some g
          | some best => if g.severity.rank > best.severity.rank then some g else some best) (some c) with
        | none =>
          rw [hres] at h
          cases h.1
        | some best =>
          rw [hres] at h
          refine ⟨fun i' hi' => ?_, fun g hg => ?_⟩
          · cases hi'
            have hc := h.1 c rfl
            omega
          · cases List.mem_cons.mp hg with
            | inl heq => rw [heq]; exact h.1 c rfl
            | inr hmem => exact h.2 g hmem
      · simp only [hgt, ↓reduceIte]
        have h := ih (some i)
        cases hres : rest.foldl (fun acc g =>
          match acc with
          | none => some g
          | some best => if g.severity.rank > best.severity.rank then some g else some best) (some i) with
        | none =>
          rw [hres] at h
          cases h.1
        | some best =>
          rw [hres] at h
          refine ⟨fun i' hi' => ?_, fun g hg => ?_⟩
          · cases hi'
            exact h.1 i rfl
          · cases List.mem_cons.mp hg with
            | inl heq =>
              rw [heq]
              have hi_le := h.1 i rfl
              omega
            | inr hmem => exact h.2 g hmem

private theorem pickStrictestCandidate_dominates_all
    (cs : List PotProhibitionCandidate) (c : PotProhibitionCandidate) (hmem : c ∈ cs) :
    ∃ best, pickStrictestCandidate cs = some best ∧ c.severity.rank ≤ best.severity.rank := by
  unfold pickStrictestCandidate
  have h := foldl_pickStrictest_ge cs none
  cases hres : cs.foldl (fun acc g =>
    match acc with
    | none => some g
    | some best => if g.severity.rank > best.severity.rank then some g else some best) none with
  | none =>
    rw [hres] at h
    rcases h with ⟨_, hnil⟩
    subst hnil
    cases hmem
  | some best =>
    rw [hres] at h
    exact ⟨best, rfl, h.2 c hmem⟩

private theorem renderCandidateVerdict_floorRuling (c : PotProhibitionCandidate) :
    (renderCandidateVerdict c).floorRuling = .assur c.tier := by
  cases c with
  | beryah _ _ _ => rfl
  | davarChashuv _ _ _ => rfl
  | soleMaamid _ _ _ => rfl
  | belowSixtyFold _ s =>
    cases ht : s.tier <;> simp [renderCandidateVerdict, PotProhibitionCandidate.tier, ht, ScopedVerdict.floorRuling]

private theorem tier_le_strictest
    (x : PotIngredient) (xs : List PotIngredient) (iss : IssurId) (tier : NormTier)
    (hmem : x ∈ xs) (hforb : x.status = .forbidden iss tier) :
    (Ruling.assur tier).severity ≤ (Ruling.assur (strictestForbiddenTier xs)).severity := by
  cases tier with
  | derabanan =>
    cases strictestForbiddenTier xs <;> simp [Ruling.severity]
  | doraisa =>
    have h_st : strictestForbiddenTier xs = .doraisa := by
      unfold strictestForbiddenTier
      split
      · rfl
      · next h =>
        exfalso
        apply h
        rw [List.any_eq_true]
        exact ⟨x, hmem, by simp [hforb]⟩
    rw [h_st]
    exact Nat.le_refl _

private theorem candidate_rank_le_implies_tier_le
    (c1 c2 : PotProhibitionCandidate) (h : c1.severity.rank ≤ c2.severity.rank) :
    (Ruling.assur c1.tier).severity ≤ (Ruling.assur c2.tier).severity := by
  cases ht1 : c1.tier with
  | derabanan =>
    cases c2.tier <;> simp [Ruling.severity]
  | doraisa =>
    have hc1_gt : c1.severity.rank > 1 := by
      cases c1 with
      | beryah _ iss t =>
        simp only [PotProhibitionCandidate.tier] at ht1; subst ht1
        cases iss <;> simp [PotProhibitionCandidate.severity, issurSeverityForPot, ProhibitionSeverity.rank, DoraisaRung.rank]
      | davarChashuv _ iss t =>
        simp only [PotProhibitionCandidate.tier] at ht1; subst ht1
        cases iss <;> simp [PotProhibitionCandidate.severity, issurSeverityForPot, ProhibitionSeverity.rank, DoraisaRung.rank]
      | soleMaamid _ iss t =>
        simp only [PotProhibitionCandidate.tier] at ht1; subst ht1
        cases iss <;> simp [PotProhibitionCandidate.severity, issurSeverityForPot, ProhibitionSeverity.rank, DoraisaRung.rank]
      | belowSixtyFold _ s =>
        simp only [PotProhibitionCandidate.tier] at ht1
        rcases s with ⟨iss, t, _, _⟩
        simp only at ht1; subst ht1
        cases iss <;> simp [PotProhibitionCandidate.severity, Siman98.Seif09.FailingIssur.severity, issurSeverityForPot, ProhibitionSeverity.rank, DoraisaRung.rank]
    have ht2 : c2.tier = .doraisa := by
      cases ht2' : c2.tier with
      | doraisa => rfl
      | derabanan =>
        have hc2_eq : c2.severity.rank = 1 := by
          cases c2 with
          | beryah _ iss t =>
            simp only [PotProhibitionCandidate.tier] at ht2'; subst ht2'; rfl
          | davarChashuv _ iss t =>
            simp only [PotProhibitionCandidate.tier] at ht2'; subst ht2'; rfl
          | soleMaamid _ iss t =>
            simp only [PotProhibitionCandidate.tier] at ht2'; subst ht2'; rfl
          | belowSixtyFold _ s =>
            simp only [PotProhibitionCandidate.tier] at ht2'
            rcases s with ⟨iss, t, _, _⟩
            simp only at ht2'; subst ht2'; rfl
        omega
    rw [ht2]
    exact Nat.le_refl _

/-- **Beryah Invariant Theorem (SA YD 100:1 & 100:3 — PR #5 Audit #5):**
If a pot contains ANY whole forbidden *Beryah* — **AT ANY VOLUME INCLUDING `0`!** —
`evalCookedPotBitul` ALWAYS forbids the pot at a tier at least as strict as the *Beryah*'s
own tier, regardless of permitted volume, other ingredients, or `queryKind`! -/
theorem beryah_never_nullified_at_any_volume
    (b : PotIngredient) (others : List PotIngredient)
    (iss : IssurId) (tier : NormTier) (qk : PotQueryKind)
    (h_forb : b.status = .forbidden iss tier)
    (h_beryah : b.isBeryah = true) :
    ∃ t, (evalCookedPotBitul ⟨b :: others, qk⟩).floorRuling = .assur t ∧
      (Ruling.assur tier).severity ≤ (Ruling.assur t).severity := by
  have hb_forb : b.isForbidden = true := by
    rcases b with ⟨n, st, v, ber, ch, ma⟩
    simp only at h_forb
    subst h_forb
    rfl
  let locked := Siman100.beryahLockedItems (b :: others)
  have hb_mem : b ∈ locked :=
    Siman100.mem_beryahLockedItems_of_mem (List.mem_cons_self ..) hb_forb h_beryah
  have hne : locked.isEmpty = false := by
    cases h : locked with
    | nil => rw [h] at hb_mem; cases hb_mem
    | cons _ _ => rfl
  let berCand : PotProhibitionCandidate :=
    .beryah locked (primaryForbiddenIssur locked) (strictestForbiddenTier locked)
  have hmem_cand : berCand ∈ activePotProhibitions (b :: others) := by
    unfold activePotProhibitions
    simp [locked, hne, berCand]
  rcases pickStrictestCandidate_dominates_all _ berCand hmem_cand with ⟨best, hbest, hrank⟩
  have htier_b : (Ruling.assur tier).severity ≤ (Ruling.assur berCand.tier).severity :=
    tier_le_strictest b locked iss tier hb_mem h_forb
  have htier_best : (Ruling.assur berCand.tier).severity ≤ (Ruling.assur best.tier).severity :=
    candidate_rank_le_implies_tier_le berCand best hrank
  refine ⟨best.tier, ?_, Nat.le_trans htier_b htier_best⟩
  unfold evalCookedPotBitul evalCookedPotBitulOutcome
  simp only [hbest]
  exact renderCandidateVerdict_floorRuling best

/-- **SA YD 98:9 Verification (PR #5 Audit #1 Part 1):**
59mL soup + 1mL blood (`.dam`) + 1mL cheilev (`.maachalosAsuros`) → **`MUTAR`**
(each distinct *issur* joins the 59mL of *heter* to reach 60× against the other!),
whereas 59mL soup + 1mL blood + 1mL blood (same *issur*) → **`ASSUR (D'Oraisa)`**! -/
theorem sa_98_9_distinct_issurim_join_heter :
    let potDistinct : CookedPot :=
      { ingredients :=
          [ ⟨"soup",    .permitted, 59, false, false, false⟩,
            ⟨"blood",   .forbidden .dam .doraisa, 1, false, false, false⟩,
            ⟨"cheilev", .forbidden .maachalosAsuros .doraisa, 1, false, false, false⟩ ]
        queryKind := .eatAccidentalMixture }
    let potSame : CookedPot :=
      { ingredients :=
          [ ⟨"soup",    .permitted, 59, false, false, false⟩,
            ⟨"blood 1", .forbidden .dam .doraisa, 1, false, false, false⟩,
            ⟨"blood 2", .forbidden .dam .doraisa, 1, false, false, false⟩ ]
        queryKind := .eatAccidentalMixture }
    (evalCookedPotBitul potDistinct).floorRuling = .mutar ∧
    (evalCookedPotBitul potSame).floorRuling = .assur .doraisa := by
  decide

/-- **SA YD 98:9 Tier-Separation Verification (PR #5 Audit #1 Part 2):**
When a *D'Oraisa* item is nullified in 60× (`1` mL in `500 + 10` mL), a non-nullified
*D'Rabbanan* item (`10` mL in `501` mL) yields **`ASSUR (D'Rabbanan)`**, NOT `D'Oraisa`
(both for distinct *issurim* and for mixed-tier items of the same *issur*)! -/
theorem sa_98_9_batel_doraisa_does_not_upgrade_derabanan :
    let potDistinct : CookedPot :=
      { ingredients :=
          [ ⟨"soup",      .permitted, 500, false, false, false⟩,
            ⟨"blood",     .forbidden .dam .doraisa, 1, false, false, false⟩,
            ⟨"poultry+m", .forbidden .basarBeChalav .derabanan, 10, false, false, false⟩ ]
        queryKind := .eatAccidentalMixture }
    let potSameIssur : CookedPot :=
      { ingredients :=
          [ ⟨"soup",      .permitted, 600, false, false, false⟩,
            ⟨"beef+milk", .forbidden .basarBeChalav .doraisa, 1, false, false, false⟩,
            ⟨"chick+m",   .forbidden .basarBeChalav .derabanan, 10, false, false, false⟩ ]
        queryKind := .eatAccidentalMixture }
    (evalCookedPotBitul potDistinct).floorRuling = .assur .derabanan ∧
    (evalCookedPotBitul potSameIssur).floorRuling = .assur .derabanan := by
  decide

/-- **SA YD 99:5 Verification (PR #5 Audit #3a — *Ein Mevatlin* & *ולשאר כל אדם מותר*):**
With 60× present:
- Accidental drop (`eatAccidentalMixture`) → **`MUTAR`**
- Deliberate nullification *l'chatchila* (`deliberateMixLchatchila`) → **`ASSUR (D'Rabbanan)`**
- Eating after deliberate nullification for nullifier (`eatAfterDeliberateBitul true`) → **`ASSUR (D'Rabbanan)`**
- Eating after deliberate nullification for others (`eatAfterDeliberateBitul false`) → **`MUTAR`**! -/
theorem sa_99_5_ein_mevatlin_and_others_permitted :
    let ings : List PotIngredient :=
      [ ⟨"soup",  .permitted, 60, false, false, false⟩,
        ⟨"blood", .forbidden .dam .doraisa, 1, false, false, false⟩ ]
    (evalCookedPotBitul ⟨ings, .eatAccidentalMixture⟩).floorRuling = .mutar ∧
    (evalCookedPotBitul ⟨ings, .deliberateMixLchatchila⟩).floorRuling = .assur .derabanan ∧
    (evalCookedPotBitul ⟨ings, .eatAfterDeliberateBitul true⟩).floorRuling = .assur .derabanan ∧
    (evalCookedPotBitul ⟨ings, .eatAfterDeliberateBitul false⟩).floorRuling = .mutar := by
  decide

/-- **Systemic No-Downgrade Invariant (*Ein Mevatlin*):**
Switching from `eatAccidentalMixture` to `deliberateMixLchatchila` or
`eatAfterDeliberateBitul true` can NEVER weaken a pot's ruling severity! -/
theorem deliberate_bitul_never_weakens_pot_ruling (ings : List PotIngredient) :
    (evalCookedPotBitul ⟨ings, .eatAccidentalMixture⟩).floorRuling.severity ≤
      (evalCookedPotBitul ⟨ings, .deliberateMixLchatchila⟩).floorRuling.severity ∧
    (evalCookedPotBitul ⟨ings, .eatAccidentalMixture⟩).floorRuling.severity ≤
      (evalCookedPotBitul ⟨ings, .eatAfterDeliberateBitul true⟩).floorRuling.severity := by
  constructor <;>
  · unfold evalCookedPotBitul evalCookedPotBitulOutcome
    cases pickStrictestCandidate (activePotProhibitions ings) with
    | some _ => exact Nat.le_refl _
    | none =>
      dsimp only
      by_cases h_emp : (Siman98.positiveForbiddenItems ings).isEmpty = true
      · simp [h_emp]
      · simp [h_emp, Siman99.seif_99_5_einMevatlin, Siman99.Seif05.evalEinMevatlinVerdict,
              ScopedVerdict.floorRuling, Ruling.severity]

/-- **Strong Soundness Theorem (`PotBitulDeriv`):**
`deriveCookedPotBitul` produces the EXACT same `floorRuling` as `evalCookedPotBitul`
across ALL `CookedPot`s and `PotQueryKind`s! -/
theorem deriveCookedPotBitul_eq_eval (pot : CookedPot) :
    (deriveCookedPotBitul pot).1.floorRuling = (evalCookedPotBitul pot).floorRuling := by
  rcases pot with ⟨ings, qk⟩
  unfold deriveCookedPotBitul evalCookedPotBitul evalCookedPotBitulOutcome
  dsimp only
  split
  · next locked iss tier h_pick => simp [h_pick, renderCandidateVerdict]
  · next locked iss tier h_pick => simp [h_pick, renderCandidateVerdict]
  · next locked iss tier h_pick => simp [h_pick, renderCandidateVerdict]
  · next failing strictest h_pick => simp [h_pick, renderCandidateVerdict]
  · next h_pick =>
    simp only [h_pick]
    by_cases h_emp : (Siman98.positiveForbiddenItems ings).isEmpty = true
    · simp [h_emp]
    · simp only [h_emp, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl

/-- Legacy soundness theorem matching `derivePotBitulStep` / `evalPotBitul`. -/
theorem derivePotBitul_eq_eval
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) :
    (deriveCookedPotBitul ⟨pot, queryKindOfContext ctx intentional⟩).1.floorRuling =
      (evalPotBitul pot ctx intentional).floorRuling :=
  deriveCookedPotBitul_eq_eval ⟨pot, queryKindOfContext ctx intentional⟩

/-- **H1 Regression 1 (Pork before Blood Preserves *Kares* & All Active *Shemos Issur*):**
In `[broth 50, pork 1, blood 1]`, list order NEVER drops *Dam* (*Kares*):
the receipt emits `.assurFloor (.doraisa .kares)` AND preserves findings for BOTH
`.maachalosAsuros` and `.dam`! -/
theorem pot_bitul_pork_before_blood_preserves_kares :
    let pot : List PotIngredient :=
      [ ⟨"broth", .permitted, 50, false, false, false⟩,
        ⟨"pork",  .forbidden .maachalosAsuros .doraisa, 1, false, false, false⟩,
        ⟨"blood", .forbidden .dam .doraisa, 1, false, false, false⟩ ]
    let r := evalPotBitulReceipt "H1a: Pork + Blood (<60x)" pot .bdieved false
    let issurs := r.positions.flatMap (fun p => p.activeFindings.map (fun f => f.issur))
    (r.positions.map (·.status)) = [.assurFloor (.doraisa .kares)] ∧
    .dam ∈ issurs ∧
    .maachalosAsuros ∈ issurs := by
  decide

/-- **H1 Regression 2 (Rabbinic *Beryah* Does NOT Escalate Nullified Blood):**
In `[broth 1000, blood 1, rabbinic_beryah 1]`, blood is nullified in 60× while only the
Rabbinic *Beryah* remains locked: the receipt emits `.assurFloor .derabanan`
(NOT `D'Oraisa — Kares`) with finding strictly for `.maachalosAsuros` (NOT `.dam`)! -/
theorem pot_bitul_rabbinic_beryah_does_not_escalate_nullified_blood :
    let pot : List PotIngredient :=
      [ ⟨"broth", .permitted, 1000, false, false, false⟩,
        ⟨"blood", .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"rabbinic_beryah", .forbidden .maachalosAsuros .derabanan, 1, true, false, false⟩ ]
    let r := evalPotBitulReceipt "H1b: Nullified Blood + Rabbinic Beryah (>=60x)" pot .bdieved false
    let issurs := r.positions.flatMap (fun p => p.activeFindings.map (fun f => f.issur))
    (r.positions.map (·.status)) = [.assurFloor .derabanan] ∧
    issurs = [.maachalosAsuros] := by
  decide

/-- **H1 Regression 3 (Rabbinic *Beryah* NEVER Downgrades Un-Nullified *D'Oraisa — Kares* Blood):**
In `[broth 50, blood 1 (D'Oraisa Kares), rabbinic_beryah 1 (D'Rabbanan)]`, blood fails 60×
(`51 < 60`), so the receipt emits `.assurFloor (.doraisa .kares)` (NEVER downgraded to `D'Rabbanan`)! -/
theorem pot_bitul_unnullified_blood_not_downgraded_by_rabbinic_beryah :
    let pot : CookedPot :=
      { ingredients :=
          [ ⟨"broth", .permitted, 50, false, false, false⟩,
            ⟨"blood", .forbidden .dam .doraisa, 1, false, false, false⟩,
            ⟨"rabbinic_beryah", .forbidden .maachalosAsuros .derabanan, 1, true, false, false⟩ ]
        queryKind := .eatAccidentalMixture }
    let r := evalCookedPotBitulReceipt "H1c: Un-nullified Blood + Rabbinic Beryah" pot
    (r.positions.map (·.status)) = [.assurFloor (.doraisa .kares)] := by
  decide

/-- **Audit #5 Regression (Zero-Volume *Beryah* 4-Part `PsakReceipt`):**
A `volume = 0` forbidden ant in 100,000 units of soup emits `.assurFloor (.doraisa .lav)`
citing `SA.YD.100.1.beryah`! -/
theorem pot_bitul_zero_volume_beryah_receipt_assur :
    let pot : CookedPot :=
      { ingredients :=
          [ ⟨"soup", .permitted, 100000, false, false, false⟩,
            ⟨"tiny ant", .forbidden .maachalosAsuros .doraisa, 0, true, false, false⟩ ]
        queryKind := .eatAccidentalMixture }
    let r := evalCookedPotBitulReceipt "Audit #5: Zero-Volume Beryah" pot
    (r.positions.map (·.status)) = [.assurFloor (.doraisa .lav)] ∧
    (r.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["SA.YD.100.1.beryah"] := by
  decide

end HalachaLib.Pipelines.PotBitul
