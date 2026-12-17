import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.YorehDeah.Siman95
import HalachaLib.YorehDeah.Siman96
import HalachaLib.YorehDeah.Siman103

/-!
# `HalachaLib.Pipelines.UtensilTransfer` — Multi-Siman Utensil-Transfer Pipeline (SA YD 95, 96, 103)

Thin cross-Siman composition layer combining three strict 1-Siman-per-file 3-tier modules:
- `HalachaLib.YorehDeah.Siman95` (`Seif01`: `seif_95_1_dirtyPotResidue`, `seif_95_1_natBarNatDIssura`,
  `seif_95_1_dirtyPotLchatchilaBan`; `Seif02`: `seif_95_2_natBarNatDHeteira`, `seif_95_2_charifInCleanPot`)
- `HalachaLib.YorehDeah.Siman96` (`Seif01`: `seif_96_1_charif`; `Seif03`: `seif_96_3_charifInUtensil`)
- `HalachaLib.YorehDeah.Siman103` (`Seif05`: `seif_103_5_einoBenYomo`; `Seif06`: `seif_103_6_charifInEinoBenYomoTreif`)

Provides the unified multi-hop kitchen pipeline with `UtensilQuery` (SA YD 103:5 separation of
`cookLchatchilaInPot` vs. `eatAlreadyCookedFood`) and exact `UtensilCookingVols` 60× limits
(SA YD 95:1, Rema 95:2 / SA 96:1, Rema 103:5, SA 103:6), trace-guided `DisputeTree` evaluation
(`evalEatCookedPareveWithTree`, `evalNatBarNatResolution`), constructive `Type`-valued derivations
(`NatBarNatDeriv`), 4-part `PsakReceipt` entrypoint (`evalNatBarNatReceipt`), named *shita*
namespaces (`ShitaMechaberNat`, `ShitaRemaNat`, `ShitaLenientCharifNat`), and the full suite of
soundness, safety, monotonicity, 60× boundary, tier-ceiling, *L'Kuli Alma*, and *machlokes* theorems.
-/

namespace HalachaLib.Pipelines.UtensilTransfer

open HalachaLib
open HalachaLib.YorehDeah

-- Re-export the two Siman-owned dispute typeclasses & metadata for convenient pipeline access
abbrev NatBarNatLchatchilaRule            := Siman95.NatBarNatLchatchilaRule
abbrev CharifRejuvenatesEinoBenYomoRule   := Siman96.CharifRejuvenatesEinoBenYomoRule
abbrev disputeNatBarNatLchatchila         := Siman95.disputeNatBarNatLchatchila
abbrev disputeCharifRejuvenatesEinoBenYomo := Siman96.disputeCharifRejuvenatesEinoBenYomo
abbrev disputeCharifEinoBenYomo           := Siman96.disputeCharifEinoBenYomo

/-! ## 1. Cross-Siman *Shita* Bundle & Named *Poskim* -/

/-- Bundled configuration for the two Nat-bar-Nat (YD 95) / Charif (YD 96 / 103:6) disputes. -/
structure ShitaNatBarNat where
  natBarNatLchatchila : Siman95.NatBarNatLchatchilaRule
  charifEinoBenYomo   : Siman96.CharifRejuvenatesEinoBenYomoRule

/-- Map a `ShitaNatBarNat` bundle to a dispute valuation `String → Bool`. -/
def ShitaNatBarNat.toValuation (s : ShitaNatBarNat) (id : String) : Bool :=
  if id == Siman95.disputeNatBarNatLchatchila.id then s.natBarNatLchatchila.permitsLchatchila
  else if id == Siman96.disputeCharifRejuvenatesEinoBenYomo.id then s.charifEinoBenYomo.rejuvenatesStaleTaste
  else false

-- Mechaber: permits Nat bar Nat d'Heteira l'chatchila (SA YD 95:1–2) AND follows
-- his own hachra'ah in Beis Yosef on Davar Charif in an Eino Ben Yomo pot (SA YD 103:6).
namespace ShitaMechaberNat
scoped instance instNatBarNatLchatchila : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
scoped instance instCharifEinoBenYomo   : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
def bundle : ShitaNatBarNat := ⟨⟨true⟩, ⟨true⟩⟩
end ShitaMechaberNat

-- Rema / Ashkenaz: forbids Nat bar Nat d'Heteira l'chatchila (Rema YD 95:2) AND
-- holds Davar Charif rejuvenates Eino Ben Yomo bliyos (Rema YD 95:2, 96:1, 96:3).
namespace ShitaRemaNat
scoped instance instNatBarNatLchatchila : Siman95.NatBarNatLchatchilaRule := ⟨false⟩
scoped instance instCharifEinoBenYomo   : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
def bundle : ShitaNatBarNat := ⟨⟨false⟩, ⟨true⟩⟩
end ShitaRemaNat

-- Lenient Rishonim / Sefardic poskim lenient on heter non-knife Davar Charif in an
-- Eino Ben Yomo pot while permitting Nat bar Nat d'Heteira l'chatchila.
namespace ShitaLenientCharifNat
scoped instance instNatBarNatLchatchila : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
scoped instance instCharifEinoBenYomo   : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
def bundle : ShitaNatBarNat := ⟨⟨true⟩, ⟨false⟩⟩
end ShitaLenientCharifNat

/-! ## 2. Pipeline-Level Anchor (Non-Kosher Companion) & Scope Cards -/

/-- Pipeline-level non-kosher companion anchor (SA YD 79:1). -/
def anchorYD79_1_non_kosher_companion : SourceAnchor :=
  { id := "SA.YD.79.1", corpus := .shulchanAruch, division := "YD"
    ref := "Vayikra 11 / SA YD 79"
    principle := "Consuming food alongside or cooked with a non-kosher companion is Assur D'Oraisa" }

/-- Render a *Nat bar Nat* utensil scenario into deterministic `PsakReceipt.scenarioFacts`. -/
def natBarNatScenarioFacts
    (u : Utensil) (isCharif : Bool) (companion : FlavorStatus)
    (query : UtensilQuery) (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) :
    List (String × String) :=
  [ ("Utensil", u.pretty)
  , ("Cooked Food Pungent / Sharp (Davar Charif)", if isCharif then "Yes" else "No")
  , ("Companion Food", companion.pretty)
  , ("Cooked Together With Companion", if cookedWithCompanion then "Yes" else "No (eaten alongside)")
  , ("Query", query.pretty)
  , ("Cooking Volumes (60x)", vols.pretty) ]

def natBarNatCheckedDomains : List String :=
  [ "Utensil Bliyos & Nat bar Nat with 60x Limits (SA YD 95–96, 103)" ]

def natBarNatUncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)"
  , "Waiting Times Between Meat & Dairy (SA YD 89)"
  , "Chanan — Chatichah Na'asis Neveilah (SA & Rema YD 92:1–4)"
  , "Ta'aruvos & Bitul b'Shishim in Multi-Ingredient Pots (SA YD 98–101)"
  , "Bishul Akum, Chalav Akum & Tevilas Keilim (SA YD 113–120)" ]

def natBarNatAssumedMetzius : List String :=
  [ "Utensil absorption status, 24-hour Ben Yomo recency, cleanliness (b'ein residue), and volume ratios reflect verified metzius."
  , "Davar Charif classification (sharp/pungent vs. bland) reflects halachic food properties (YD 96:1–3)."
  , "Where exact volumes are omitted, default UtensilCookingVols (foodVol=10 < 60x) conservatively assumes < 60x." ]

/-! ## 3. Composed Utensil Pipeline Outcome & Evaluators -/

/-- Pure halachic outcome composing `Siman95`, `Siman96`, and `Siman103` for utensil-mediated transfer. -/
inductive NatBarNatOutcome where
  | nonKosherCompanion (iss : IssurId)
  | pareveNoConflict
  | dirtyResidue (out : Siman95.DirtyResidueOutcome)
  | natBarNatDIssura (out : Siman95.NatBarNatDIssuraOutcome)
  | natBarNatDHeteira (out : Siman95.SecondDegreeOutcome)
  | charifBbc (out : Siman96.CharifBbcOutcome)
  | charifEinoBenYomoTreif (out : Siman103.CharifEinoBenYomoTreifOutcome)
  | einoBenYomo (out : Siman103.EinoBenYomoOutcome)
  | dirtyLchatchilaBan (out : Siman95.DirtyLchatchilaBanOutcome)
  deriving DecidableEq, Repr

/-- Step 1 transfer classification helper (delegates to `Siman103.Seif06.classifyUtensilTransfer`). -/
def cookPareveInUtensil
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (isCharif : Bool) : TransferredFlavor :=
  Siman103.Seif06.classifyUtensilTransfer pot isCharif

/-- Pure *Ein Mevatlin* enforcement on `NatBarNatOutcome` (Rule A exhaustive, zero wildcards):
When `pot.hasActualResidueBein = true` and `query = .cookLchatchilaInPot`, even if 60× would
nullify the residue *b'dieved*, any permitted outcome is upgraded to `.dirtyLchatchilaBan`
(SA YD 95:1 & 99:5). -/
def enforceDirtyLchatchilaBanOutcome
    (pot : Utensil) (companion : FlavorKind) (query : UtensilQuery)
    (base : NatBarNatOutcome) : NatBarNatOutcome :=
  match Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan pot companion query with
  | none => base
  | some ban =>
    match base with
    | .pareveNoConflict
    | .natBarNatDIssura (.sixtyFoldAlreadyCooked _)
    | .natBarNatDHeteira .dheteiraBdieved
    | .natBarNatDHeteira .dheteiraMechaberLchatchila
    | .charifBbc .sixtyFoldPermittedLchatchila
    | .charifBbc .sixtyFoldPermittedBdieved
    | .charifEinoBenYomoTreif (.sixtyFoldAlreadyCooked _)
    | .einoBenYomo (.issurAlreadyCookedClean _)
    | .einoBenYomo (.issurAlreadyCookedDirtySixtyFold _)
    | .einoBenYomo .pareveNoConflict
    | .einoBenYomo .bbcCleanPermitted
    | .einoBenYomo .bbcDirtySixtyFoldPermitted =>
      .dirtyLchatchilaBan ban
    | .nonKosherCompanion _
    | .dirtyResidue _
    | .natBarNatDIssura (.sixtyFoldCookLchatchila _)
    | .natBarNatDIssura (.belowSixtyFold _)
    | .natBarNatDHeteira .dheteiraRemaLchatchila
    | .charifBbc (.sixtyFoldCookLchatchila _)
    | .charifBbc .sixtyFoldRemaLchatchila
    | .charifBbc .benYomoCooked
    | .charifBbc .benYomoCold
    | .charifBbc .einoBenYomo
    | .charifEinoBenYomoTreif (.sixtyFoldCookLchatchila _)
    | .charifEinoBenYomoTreif (.belowSixtyFold _)
    | .einoBenYomo (.issurCookLchatchila _)
    | .dirtyLchatchilaBan _ =>
      base

/-- Attach canonical Siman 95 / 96 / 103 citations to a pure `NatBarNatOutcome`. -/
def NatBarNatOutcome.toScopedVerdict : NatBarNatOutcome → ScopedVerdict
  | .nonKosherCompanion iss     => .applies iss .doraisa anchorYD79_1_non_kosher_companion.toCitation
  | .pareveNoConflict           => .notApplicable .basarBeChalav Siman95.anchorYD95_pareve_pot.toCitation
  | .dirtyResidue out           => out.toScopedVerdict
  | .natBarNatDIssura out       => out.toScopedVerdict
  | .natBarNatDHeteira out      => out.toScopedVerdict
  | .charifBbc out              =>
    out.toScopedVerdict
      Siman95.anchorYD95_2_charif_60x_cook_lchatchila
      Siman95.anchorYD95_2_charif_60x_rema_lchatchila
      Siman95.anchorYD95_2_charif_60x_permitted_lchatchila
      Siman95.anchorYD95_2_charif_60x_permitted_bdieved
      Siman95.anchorYD95_2_96_4_charif_ben_yomo_cooked
      Siman95.anchorYD95_2_96_4_charif_ben_yomo_cold
  | .charifEinoBenYomoTreif out => out.toScopedVerdict
  | .einoBenYomo out            => out.toScopedVerdict
  | .dirtyLchatchilaBan out     => out.toScopedVerdict

/-- Pure multi-hop utensil cooking & consumption evaluator composing the per-se'if functions
of `Siman95`, `Siman96`, and `Siman103` (Rule A exhaustive, zero wildcards). -/
def evalEatCookedPareveWithOutcome
    [Siman95.NatBarNatLchatchilaRule]
    [charifRule : Siman96.CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (query : UtensilQuery)
    (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) : NatBarNatOutcome :=
  match companion with
  | .nonKosherIssur iss => .nonKosherCompanion iss
  | .pareve | .meat | .dairy =>
    match pot.absorbed with
    | .pareve => .pareveNoConflict
    | .nonKosherIssur iss =>
      match Siman95.Seif01.seif_95_1_dirtyPotResidue pot companion cookedWithCompanion vols with
      | some out => .dirtyResidue out
      | none =>
        let effRes := if pot.hasActualResidueBein then vols.residueVol else 0
        let base :=
          if pot.benYomo then
            .natBarNatDIssura (Siman95.Seif01.seif_95_1_natBarNatDIssura iss query vols effRes)
          else if isCharif && charifRule.rejuvenatesStaleTaste then
            .charifEinoBenYomoTreif (Siman103.Seif06.seif_103_6_charifInEinoBenYomoTreif iss query vols effRes)
          else
            .einoBenYomo (Siman103.Seif05.seif_103_5_einoBenYomo pot query)
        enforceDirtyLchatchilaBanOutcome pot companion query base
    | .meat | .dairy =>
      if !pot.absorbed.conflictsBasarBeChalav companion then
        .pareveNoConflict
      else
        match Siman95.Seif01.seif_95_1_dirtyPotResidue pot companion cookedWithCompanion vols with
        | some out => .dirtyResidue out
        | none =>
          let effRes := if pot.hasActualResidueBein then vols.residueVol else 0
          let base :=
            if pot.benYomo then
              if isCharif then
                .charifBbc (Siman96.Seif01.seif_96_1_charif true query cookedWithCompanion vols effRes)
              else
                .natBarNatDHeteira (Siman95.Seif02.seif_95_2_natBarNatDHeteira query)
            else if isCharif && charifRule.rejuvenatesStaleTaste then
              .charifBbc (Siman96.Seif01.seif_96_1_charif false query cookedWithCompanion vols effRes)
            else
              .einoBenYomo (Siman103.Seif05.seif_103_5_einoBenYomo pot query)
          enforceDirtyLchatchilaBanOutcome pot companion query base

/-- Full multi-hop utensil cooking & consumption evaluator returning a citation-bearing `ScopedVerdict`.
Composes `seif_95_1_dirtyPotResidue`, `seif_95_1_natBarNatDIssura`, `seif_95_2_natBarNatDHeteira`,
`seif_96_1_charif`, `seif_103_5_einoBenYomo`, `seif_103_6_charifInEinoBenYomoTreif`, and
`seif_95_1_dirtyPotLchatchilaBan`. -/
def evalEatCookedPareveWith
    [Siman95.NatBarNatLchatchilaRule]
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (query : UtensilQuery)
    (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) : ScopedVerdict :=
  (evalEatCookedPareveWithOutcome pot isCharif companion query cookedWithCompanion vols).toScopedVerdict

/-- Alias for `evalEatCookedPareveWith`. -/
def evalCookAndEat
    [Siman95.NatBarNatLchatchilaRule]
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (query : UtensilQuery) (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) : ScopedVerdict :=
  evalEatCookedPareveWith u isCharif eatenWith query cookedWithCompanion vols

/-- Trace-guided `DisputeTree` evaluator for the multi-hop utensil pipeline.
Queries ONLY the single dispute axis actually reached by control flow (0 branches on
settled paths, at most 1 branch on contested paths — including *Charif* in a *Ben Yomo*
pot with 60× when `query = .eatAlreadyCookedFood .lchatchila`!). -/
def evalEatCookedPareveWithTree
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (query : UtensilQuery)
    (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) : DisputeTree ScopedVerdict :=
  match companion with
  | .nonKosherIssur _ =>
    .leaf (letI : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
           letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
           evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)
  | .pareve | .meat | .dairy =>
    match pot.absorbed with
    | .pareve =>
      .leaf (letI : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
             letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
             evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)
    | .nonKosherIssur _ =>
      if (Siman95.Seif01.seif_95_1_dirtyPotResidue pot companion cookedWithCompanion vols).isNone &&
         !pot.benYomo && isCharif then do
        let rej ← DisputeTree.ask Siman96.disputeCharifRejuvenatesEinoBenYomo
        letI : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
        letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨rej⟩
        pure (evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)
      else
        .leaf (letI : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
               letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
               evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)
    | .meat | .dairy =>
      if pot.absorbed.conflictsBasarBeChalav companion &&
         (Siman95.Seif01.seif_95_1_dirtyPotResidue pot companion cookedWithCompanion vols).isNone then
        if !pot.benYomo && isCharif then do
          let rej ← DisputeTree.ask Siman96.disputeCharifRejuvenatesEinoBenYomo
          letI : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
          letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨rej⟩
          pure (evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)
        else if pot.benYomo &&
                ((!isCharif && (query == .cookLchatchilaInPot || query == .eatAlreadyCookedFood .lchatchila)) ||
                 (isCharif && query == .eatAlreadyCookedFood .lchatchila &&
                  hasSixtyFold vols.foodVol ((if pot.hasActualResidueBein then vols.residueVol else 0) + vols.absorbedPotVol))) then do
          let perm ← DisputeTree.ask Siman95.disputeNatBarNatLchatchila
          letI : Siman95.NatBarNatLchatchilaRule := ⟨perm⟩
          letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
          pure (evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)
        else
          .leaf (letI : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
                 letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
                 evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)
      else
        .leaf (letI : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
               letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
               evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)

/-- Alias for `evalEatCookedPareveWithTree`. -/
def evalCookAndEatTree
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (query : UtensilQuery) (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) : DisputeTree ScopedVerdict :=
  evalEatCookedPareveWithTree u isCharif eatenWith query cookedWithCompanion vols

/-- Primary dispute-driven `HalachicResolution` for the multi-hop utensil pipeline. -/
def evalNatBarNatResolution
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (query : UtensilQuery)
    (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) : HalachicResolution :=
  (combineVerdictTrees
    [evalEatCookedPareveWithTree pot isCharif companion query cookedWithCompanion vols]).toResolution

/-! ## 4. Trace Equivalence, Non-Empty Receipts & Universal *L'Kuli Alma* Soundness -/

/-- **Exact Trace Equivalence Theorem (`UtensilTransfer`):**
Evaluating `evalEatCookedPareveWithTree` under ANY valuation `v` yields the
exact same `ScopedVerdict` as `evalEatCookedPareveWith` under those two rules —
for ALL pots, `isCharif`, companions, `UtensilQuery`s, cooking modes, and `UtensilCookingVols`! -/
theorem evalEatCookedPareveWithTree_eval
    (pot : Utensil) (isCharif : Bool) (companion : FlavorKind)
    (query : UtensilQuery) (cookedWithCompanion : Bool) (vols : UtensilCookingVols)
    (v : String → Bool) :
    (evalEatCookedPareveWithTree pot isCharif companion query cookedWithCompanion vols).eval v =
      (letI : Siman95.NatBarNatLchatchilaRule := ⟨v Siman95.disputeNatBarNatLchatchila.id⟩
       letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨v Siman96.disputeCharifRejuvenatesEinoBenYomo.id⟩
       evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols) := by
  rcases pot with ⟨abs, byo, dirty⟩
  cases companion with
  | nonKosherIssur iss =>
    simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome]
  | pareve | meat | dairy =>
    cases abs with
    | pareve =>
      simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome]
    | nonKosherIssur iss =>
      cases dirty
      · cases byo
        · cases isCharif
          · simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                  Siman95.Seif01.seif_95_1_dirtyPotResidue]
          · cases h_cr : v Siman96.disputeCharifRejuvenatesEinoBenYomo.id <;>
              simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                    Siman95.Seif01.seif_95_1_dirtyPotResidue, Bind.bind, Pure.pure, h_cr]
        · simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                Siman95.Seif01.seif_95_1_dirtyPotResidue]
      · cases h_res : hasSixtyFold vols.foodVol vols.residueVol
        · simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                Siman95.Seif01.seif_95_1_dirtyPotResidue, h_res]
        · cases byo
          · cases isCharif
            · simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                    Siman95.Seif01.seif_95_1_dirtyPotResidue, h_res]
            · cases h_cr : v Siman96.disputeCharifRejuvenatesEinoBenYomo.id <;>
                simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                      Siman95.Seif01.seif_95_1_dirtyPotResidue, Bind.bind, Pure.pure, h_res, h_cr]
          · simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                  Siman95.Seif01.seif_95_1_dirtyPotResidue, h_res]
    | meat | dairy =>
      first
      | (simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
               FlavorKind.conflictsBasarBeChalav]; done)
      | (cases dirty
         · cases byo
           · cases isCharif
             · simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                     Siman95.Seif01.seif_95_1_dirtyPotResidue, FlavorKind.conflictsBasarBeChalav]
             · cases h_cr : v Siman96.disputeCharifRejuvenatesEinoBenYomo.id <;>
                 simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                       Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman96.Seif01.seif_96_1_charif,
                       FlavorKind.conflictsBasarBeChalav, Bind.bind, Pure.pure, h_cr]
           · cases isCharif
             · cases query with
               | cookLchatchilaInPot =>
                 cases h_nr : v Siman95.disputeNatBarNatLchatchila.id <;>
                   simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                         Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman95.Seif02.seif_95_2_natBarNatDHeteira,
                         FlavorKind.conflictsBasarBeChalav, Bind.bind, Pure.pure, h_nr]
               | eatAlreadyCookedFood ctx =>
                 cases ctx <;> cases h_nr : v Siman95.disputeNatBarNatLchatchila.id <;>
                   simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                         Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman95.Seif02.seif_95_2_natBarNatDHeteira,
                         FlavorKind.conflictsBasarBeChalav, Bind.bind, Pure.pure, h_nr]
             · cases query with
               | cookLchatchilaInPot =>
                 cases h_sf0 : hasSixtyFold vols.foodVol vols.absorbedPotVol <;>
                   simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                         Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman96.Seif01.seif_96_1_charif,
                         FlavorKind.conflictsBasarBeChalav, h_sf0]
               | eatAlreadyCookedFood ctx =>
                 cases ctx
                 · cases h_sf0 : hasSixtyFold vols.foodVol vols.absorbedPotVol <;>
                     cases h_nr : v Siman95.disputeNatBarNatLchatchila.id <;>
                     simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                           Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman96.Seif01.seif_96_1_charif,
                           FlavorKind.conflictsBasarBeChalav, Bind.bind, Pure.pure, h_sf0, h_nr]
                 · cases h_sf0 : hasSixtyFold vols.foodVol vols.absorbedPotVol <;>
                     simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                           Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman96.Seif01.seif_96_1_charif,
                           FlavorKind.conflictsBasarBeChalav, h_sf0]
         · cases h_res : hasSixtyFold vols.foodVol vols.residueVol
           · cases cookedWithCompanion <;>
               simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                     Siman95.Seif01.seif_95_1_dirtyPotResidue, FlavorKind.conflictsBasarBeChalav, h_res]
           · cases byo
             · cases isCharif
               · simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                       Siman95.Seif01.seif_95_1_dirtyPotResidue, FlavorKind.conflictsBasarBeChalav, h_res]
               · cases h_cr : v Siman96.disputeCharifRejuvenatesEinoBenYomo.id <;>
                   simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                         Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman96.Seif01.seif_96_1_charif,
                         FlavorKind.conflictsBasarBeChalav, Bind.bind, Pure.pure, h_res, h_cr]
             · cases isCharif
               · cases query with
                 | cookLchatchilaInPot =>
                   cases h_nr : v Siman95.disputeNatBarNatLchatchila.id <;>
                     simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                           Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman95.Seif02.seif_95_2_natBarNatDHeteira,
                           FlavorKind.conflictsBasarBeChalav, Bind.bind, Pure.pure, h_res, h_nr]
                 | eatAlreadyCookedFood ctx =>
                   cases ctx <;> cases h_nr : v Siman95.disputeNatBarNatLchatchila.id <;>
                     simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                           Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman95.Seif02.seif_95_2_natBarNatDHeteira,
                           FlavorKind.conflictsBasarBeChalav, Bind.bind, Pure.pure, h_res, h_nr]
               · cases query with
                 | cookLchatchilaInPot =>
                   cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol) <;>
                     simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                           Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman96.Seif01.seif_96_1_charif,
                           FlavorKind.conflictsBasarBeChalav, h_res, h_sf]
                 | eatAlreadyCookedFood ctx =>
                   cases ctx
                   · cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol) <;>
                       cases h_nr : v Siman95.disputeNatBarNatLchatchila.id <;>
                       simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                             Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman96.Seif01.seif_96_1_charif,
                             FlavorKind.conflictsBasarBeChalav, Bind.bind, Pure.pure, h_res, h_sf, h_nr]
                   · cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol) <;>
                       simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                             Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman96.Seif01.seif_96_1_charif,
                             FlavorKind.conflictsBasarBeChalav, h_res, h_sf])

/-- **PR #5 Audit #9 (Zero Empty Citations):** Every position returned by
`evalNatBarNatResolution` is mathematically guaranteed to carry a non-empty receipt list. -/
theorem evalNatBarNatResolution_nonempty_receipts
    (pot : Utensil) (isCharif : Bool) (companion : FlavorKind)
    (query : UtensilQuery) (cookedWithCompanion : Bool) (vols : UtensilCookingVols)
    (pos : HalachicPosition)
    (h_mem : pos ∈ (evalNatBarNatResolution pot isCharif companion query cookedWithCompanion vols).positions) :
    pos.result.receipts ≠ [] := by
  exact combineVerdictTrees_nonempty_receipts
    [evalEatCookedPareveWithTree pot isCharif companion query cookedWithCompanion vols]
    (by simp) pos h_mem

/-- **Universal *L'Kuli Alma* Outcome Theorem (`UtensilTransfer`):**
Whenever `evalNatBarNatResolution` is *L'Kuli Alma*, BOTH `ruling` and
`posekBoundaries` are mathematically guaranteed identical across EVERY
`s1, s2 : ShitaNatBarNat`! -/
theorem evalNatBarNatResolution_kuliAlma_universal_outcome
    (pot : Utensil) (isCharif : Bool) (companion : FlavorKind)
    (query : UtensilQuery) (cookedWithCompanion : Bool) (vols : UtensilCookingVols)
    (h_kuli : (evalNatBarNatResolution pot isCharif companion query cookedWithCompanion vols).isKuliAlma = true)
    (s1 s2 : ShitaNatBarNat) :
    (letI := s1.natBarNatLchatchila; letI := s1.charifEinoBenYomo
     combineVerdicts [evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols]).outcomeKey =
    (letI := s2.natBarNatLchatchila; letI := s2.charifEinoBenYomo
     combineVerdicts [evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols]).outcomeKey := by
  have h1 := combineVerdictTrees_eval_outcomeKey s1.toValuation
    [evalEatCookedPareveWithTree pot isCharif companion query cookedWithCompanion vols]
  have h2 := combineVerdictTrees_eval_outcomeKey s2.toValuation
    [evalEatCookedPareveWithTree pot isCharif companion query cookedWithCompanion vols]
  have hu := DisputeTree.toResolution_kuliAlma_universal_outcome
    (combineVerdictTrees [evalEatCookedPareveWithTree pot isCharif companion query cookedWithCompanion vols])
    h_kuli s1.toValuation s2.toValuation
  simp only [List.map_cons, List.map_nil, evalEatCookedPareveWithTree_eval] at h1 h2
  have hv1a : s1.toValuation Siman95.disputeNatBarNatLchatchila.id = s1.natBarNatLchatchila.permitsLchatchila := by
    simp [ShitaNatBarNat.toValuation]
  have hv1b : s1.toValuation Siman96.disputeCharifRejuvenatesEinoBenYomo.id = s1.charifEinoBenYomo.rejuvenatesStaleTaste := by
    simp [ShitaNatBarNat.toValuation, Siman95.Seif02.disputeNatBarNatLchatchila,
          Siman96.Seif01.disputeCharifRejuvenatesEinoBenYomo]
  have hv2a : s2.toValuation Siman95.disputeNatBarNatLchatchila.id = s2.natBarNatLchatchila.permitsLchatchila := by
    simp [ShitaNatBarNat.toValuation]
  have hv2b : s2.toValuation Siman96.disputeCharifRejuvenatesEinoBenYomo.id = s2.charifEinoBenYomo.rejuvenatesStaleTaste := by
    simp [ShitaNatBarNat.toValuation, Siman95.Seif02.disputeNatBarNatLchatchila,
          Siman96.Seif01.disputeCharifRejuvenatesEinoBenYomo]
  rw [hv1a, hv1b] at h1
  rw [hv2a, hv2b] at h2
  rw [← h1, ← h2]
  exact hu

/-! ## 5. Proved Universal, Monotonicity, 60×, Tier-Ceiling & *Machlokes* Theorems -/

private theorem hasSixtyFold_mono_forb (perm f1 f2 : Nat) (h_le : f1 ≤ f2)
    (h : hasSixtyFold perm f2 = true) :
    hasSixtyFold perm f1 = true := by
  unfold hasSixtyFold at *
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  rcases h with h0 | hge
  · left; omega
  · right; omega

private theorem enforceDirtyLchatchilaBanOutcome_ge_self
    (pot : Utensil) (companion : FlavorKind) (query : UtensilQuery) (base : NatBarNatOutcome) :
    base.toScopedVerdict.floorRuling.severity ≤
      (enforceDirtyLchatchilaBanOutcome pot companion query base).toScopedVerdict.floorRuling.severity := by
  unfold enforceDirtyLchatchilaBanOutcome
  cases hban : Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan pot companion query with
  | none => exact Nat.le_refl _
  | some ban =>
    cases ban <;> cases base with
    | nonKosherCompanion _ | dirtyResidue _ | dirtyLchatchilaBan _ => exact Nat.le_refl _
    | pareveNoConflict =>
      simp [NatBarNatOutcome.toScopedVerdict, Siman95.Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict,
            ScopedVerdict.floorRuling, Ruling.severity]
    | natBarNatDIssura o =>
      cases o <;>
        simp [NatBarNatOutcome.toScopedVerdict, Siman95.Seif01.NatBarNatDIssuraOutcome.toScopedVerdict,
              Siman95.Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict,
              ScopedVerdict.floorRuling, Ruling.severity]
    | natBarNatDHeteira o =>
      cases o <;>
        simp [NatBarNatOutcome.toScopedVerdict, Siman95.Seif02.SecondDegreeOutcome.toScopedVerdict,
              Siman95.Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict,
              ScopedVerdict.floorRuling, Ruling.severity]
    | charifBbc o =>
      cases o with
      | sixtyFoldCookLchatchila b => cases b <;> exact Nat.le_refl _
      | sixtyFoldRemaLchatchila | benYomoCooked | benYomoCold | einoBenYomo => exact Nat.le_refl _
      | sixtyFoldPermittedLchatchila | sixtyFoldPermittedBdieved =>
        simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
              Siman95.Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict,
              ScopedVerdict.floorRuling, Ruling.severity]
    | charifEinoBenYomoTreif o =>
      cases o <;>
        simp [NatBarNatOutcome.toScopedVerdict, Siman103.Seif06.CharifEinoBenYomoTreifOutcome.toScopedVerdict,
              Siman95.Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict,
              ScopedVerdict.floorRuling, Ruling.severity]
    | einoBenYomo o =>
      cases o <;>
        simp [NatBarNatOutcome.toScopedVerdict, Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict,
              Siman95.Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict,
              ScopedVerdict.floorRuling, Ruling.severity]

private theorem enforceDirtyLchatchilaBanOutcome_never_doraisa
    (pot : Utensil) (companion : FlavorKind) (query : UtensilQuery) (base : NatBarNatOutcome)
    (h : base.toScopedVerdict.floorRuling ≠ .assur .doraisa) :
    (enforceDirtyLchatchilaBanOutcome pot companion query base).toScopedVerdict.floorRuling ≠
      .assur .doraisa := by
  unfold enforceDirtyLchatchilaBanOutcome
  cases hban : Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan pot companion query with
  | none => exact h
  | some ban =>
    cases ban <;> cases base with
    | nonKosherCompanion _ | dirtyResidue _ | dirtyLchatchilaBan _ => exact h
    | pareveNoConflict =>
      simp [NatBarNatOutcome.toScopedVerdict, Siman95.Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict,
            ScopedVerdict.floorRuling]
    | natBarNatDIssura o =>
      cases o with
      | sixtyFoldAlreadyCooked _ =>
        simp [NatBarNatOutcome.toScopedVerdict, Siman95.Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict,
              ScopedVerdict.floorRuling]
      | sixtyFoldCookLchatchila _ | belowSixtyFold _ => exact h
    | natBarNatDHeteira o =>
      cases o with
      | dheteiraBdieved | dheteiraMechaberLchatchila =>
        simp [NatBarNatOutcome.toScopedVerdict, Siman95.Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict,
              ScopedVerdict.floorRuling]
      | dheteiraRemaLchatchila => exact h
    | charifBbc o =>
      cases o with
      | sixtyFoldPermittedLchatchila | sixtyFoldPermittedBdieved =>
        simp [NatBarNatOutcome.toScopedVerdict, Siman95.Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict,
              ScopedVerdict.floorRuling]
      | sixtyFoldCookLchatchila _ | sixtyFoldRemaLchatchila | benYomoCooked | benYomoCold | einoBenYomo => exact h
    | charifEinoBenYomoTreif o =>
      cases o with
      | sixtyFoldAlreadyCooked _ =>
        simp [NatBarNatOutcome.toScopedVerdict, Siman95.Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict,
              ScopedVerdict.floorRuling]
      | sixtyFoldCookLchatchila _ | belowSixtyFold _ => exact h
    | einoBenYomo o =>
      cases o with
      | issurCookLchatchila _ => exact h
      | issurAlreadyCookedClean _ | issurAlreadyCookedDirtySixtyFold _
      | pareveNoConflict | bbcCleanPermitted | bbcDirtySixtyFoldPermitted =>
        simp [NatBarNatOutcome.toScopedVerdict, Siman95.Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict,
              ScopedVerdict.floorRuling]

/-- **Adversarial Safety Invariant:** Eating ANY food alongside or cooked with a
non-kosher companion (`companion = .nonKosherIssur iss`) ALWAYS evaluates to
`ASSUR (D'Oraisa)` — regardless of pot cleanliness, `benYomo`, `isCharif`, volumes, or *shita*! -/
theorem non_kosher_companion_always_assur
    [Siman95.NatBarNatLchatchilaRule]
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (isCharif : Bool) (iss : IssurId) (query : UtensilQuery)
    (cookedWithCompanion : Bool) (vols : UtensilCookingVols) :
    (evalEatCookedPareveWith pot isCharif (.nonKosherIssur iss) query cookedWithCompanion vols).floorRuling =
      .assur .doraisa := by
  rfl

/-- **Tier-Ceiling Invariant (SA YD 87:1):**
When BOTH the pot and the companion are kosher (`pareve | meat | dairy`) and
they are NOT cooked together (`cookedWithCompanion = false`), `evalEatCookedPareveWith`
NEVER returns `.assur .doraisa`! -/
theorem uncooked_meat_dairy_companion_never_doraisa
    [Siman95.NatBarNatLchatchilaRule]
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (isCharif : Bool) (companion : FlavorKind) (query : UtensilQuery)
    (vols : UtensilCookingVols)
    (h_pot_kosher : ∀ iss, pot.absorbed ≠ .nonKosherIssur iss)
    (h_comp_kosher : ∀ iss, companion ≠ .nonKosherIssur iss) :
    (evalEatCookedPareveWith pot isCharif companion query false vols).floorRuling ≠
      .assur .doraisa := by
  rcases pot with ⟨abs, byo, dirty⟩
  cases abs with
  | nonKosherIssur iss => exact False.elim (h_pot_kosher iss rfl)
  | pareve =>
    cases companion with
    | nonKosherIssur iss => exact False.elim (h_comp_kosher iss rfl)
    | pareve | meat | dairy =>
      simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
            NatBarNatOutcome.toScopedVerdict, ScopedVerdict.floorRuling]
  | meat | dairy =>
    cases companion with
    | nonKosherIssur iss => exact False.elim (h_comp_kosher iss rfl)
    | pareve | meat | dairy =>
      first
      | (simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
               NatBarNatOutcome.toScopedVerdict, FlavorKind.conflictsBasarBeChalav,
               ScopedVerdict.floorRuling]; done)
      | (simp only [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                    FlavorKind.conflictsBasarBeChalav, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
         cases h_dirty : Siman95.Seif01.seif_95_1_dirtyPotResidue ⟨_, byo, dirty⟩ _ false vols with
         | some out =>
           simp only [Siman95.Seif01.seif_95_1_dirtyPotResidue, FlavorKind.conflictsBasarBeChalav,
                      Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h_dirty
           cases dirty
           · simp at h_dirty
           · cases h_res : hasSixtyFold vols.foodVol vols.residueVol <;> simp [h_res] at h_dirty
             subst h_dirty
             simp [NatBarNatOutcome.toScopedVerdict, Siman95.Seif01.DirtyResidueOutcome.toScopedVerdict,
                   ScopedVerdict.floorRuling]
         | none =>
           apply enforceDirtyLchatchilaBanOutcome_never_doraisa
           cases byo
           · cases isCharif
             · cases dirty <;>
                 simp [NatBarNatOutcome.toScopedVerdict, Siman103.Seif05.seif_103_5_einoBenYomo,
                       Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict, ScopedVerdict.floorRuling]
             · cases ‹Siman96.CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste
               · cases dirty <;>
                   simp [NatBarNatOutcome.toScopedVerdict, Siman103.Seif05.seif_103_5_einoBenYomo,
                         Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict, ScopedVerdict.floorRuling]
               · simp only [Bool.and_true, ↓reduceIte, Siman96.Seif01.seif_96_1_charif]
                 cases hasSixtyFold vols.foodVol ((if dirty then vols.residueVol else 0) + vols.absorbedPotVol)
                 · simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                         ScopedVerdict.floorRuling]
                 · cases query with
                   | cookLchatchilaInPot =>
                     simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                           ScopedVerdict.floorRuling]
                   | eatAlreadyCookedFood ctx =>
                     cases ctx <;>
                       simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                             ScopedVerdict.floorRuling]
           · cases isCharif
             · cases query with
               | cookLchatchilaInPot =>
                 cases h_nr : ‹Siman95.NatBarNatLchatchilaRule›.permitsLchatchila <;>
                   simp [NatBarNatOutcome.toScopedVerdict, Siman95.Seif02.seif_95_2_natBarNatDHeteira,
                         Siman95.Seif02.SecondDegreeOutcome.toScopedVerdict, ScopedVerdict.floorRuling, h_nr]
               | eatAlreadyCookedFood ctx =>
                 cases ctx <;> cases h_nr : ‹Siman95.NatBarNatLchatchilaRule›.permitsLchatchila <;>
                   simp [NatBarNatOutcome.toScopedVerdict, Siman95.Seif02.seif_95_2_natBarNatDHeteira,
                         Siman95.Seif02.SecondDegreeOutcome.toScopedVerdict, ScopedVerdict.floorRuling, h_nr]
             · simp only [↓reduceIte, Siman96.Seif01.seif_96_1_charif]
               cases hasSixtyFold vols.foodVol ((if dirty then vols.residueVol else 0) + vols.absorbedPotVol)
               · simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                       ScopedVerdict.floorRuling]
               · cases query with
                 | cookLchatchilaInPot =>
                   simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                         ScopedVerdict.floorRuling]
                 | eatAlreadyCookedFood ctx =>
                   cases ctx
                   · cases ‹Siman95.NatBarNatLchatchilaRule›.permitsLchatchila <;>
                       simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                             ScopedVerdict.floorRuling]
                   · simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                           ScopedVerdict.floorRuling])

/-- **Systemic No-Downgrade Invariant (*Davar Charif*):**
Making a food pungent/sharp (`isCharif := true`) can NEVER weaken the ruling severity —
for ANY volumes, pot state, query, or *shita*! -/
theorem charif_never_weakens_ruling
    [Siman95.NatBarNatLchatchilaRule]
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (companion : FlavorKind) (query : UtensilQuery)
    (cooked : Bool) (vols : UtensilCookingVols) :
    (evalEatCookedPareveWith pot false companion query cooked vols).floorRuling.severity ≤
    (evalEatCookedPareveWith pot true companion query cooked vols).floorRuling.severity := by
  cases companion with
  | nonKosherIssur _ => exact Nat.le_refl _
  | pareve | meat | dairy =>
    rcases pot with ⟨abs, byo, dirty⟩
    cases abs with
    | pareve => exact Nat.le_refl _
    | nonKosherIssur iss =>
      simp only [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome]
      cases Siman95.Seif01.seif_95_1_dirtyPotResidue ⟨.nonKosherIssur iss, byo, dirty⟩ _ cooked vols with
      | some _ => exact Nat.le_refl _
      | none =>
        cases byo
        · cases ‹Siman96.CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste
          · exact Nat.le_refl _
          · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                       Siman103.Seif05.seif_103_5_einoBenYomo,
                       Siman103.Seif06.seif_103_6_charifInEinoBenYomoTreif]
            cases hasSixtyFold vols.foodVol ((if dirty then vols.residueVol else 0) + vols.absorbedPotVol) <;>
              cases dirty <;> cases query with
              | cookLchatchilaInPot =>
                simp [enforceDirtyLchatchilaBanOutcome, Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan,
                      NatBarNatOutcome.toScopedVerdict, Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict,
                      Siman103.Seif06.CharifEinoBenYomoTreifOutcome.toScopedVerdict,
                      ScopedVerdict.floorRuling, Ruling.severity]
              | eatAlreadyCookedFood ctx =>
                cases ctx <;>
                  simp [enforceDirtyLchatchilaBanOutcome, Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan,
                        NatBarNatOutcome.toScopedVerdict, Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict,
                        Siman103.Seif06.CharifEinoBenYomoTreifOutcome.toScopedVerdict,
                        ScopedVerdict.floorRuling, Ruling.severity]
        · exact Nat.le_refl _
    | meat | dairy =>
      first
      | (simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome, FlavorKind.conflictsBasarBeChalav]; done)
      | (simp only [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                    FlavorKind.conflictsBasarBeChalav, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
         cases Siman95.Seif01.seif_95_1_dirtyPotResidue ⟨_, byo, dirty⟩ _ cooked vols with
         | some _ => exact Nat.le_refl _
         | none =>
           cases byo
           · cases ‹Siman96.CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste
             · exact Nat.le_refl _
             · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                          Siman103.Seif05.seif_103_5_einoBenYomo, Siman96.Seif01.seif_96_1_charif]
               cases hasSixtyFold vols.foodVol ((if dirty then vols.residueVol else 0) + vols.absorbedPotVol) <;>
                 cases dirty <;> cases query with
                 | cookLchatchilaInPot =>
                   simp [enforceDirtyLchatchilaBanOutcome, Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan,
                         FlavorKind.conflictsBasarBeChalav, NatBarNatOutcome.toScopedVerdict,
                         Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict,
                         Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                         Siman95.Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict,
                         ScopedVerdict.floorRuling, Ruling.severity]
                 | eatAlreadyCookedFood ctx =>
                   cases ctx <;>
                     simp [enforceDirtyLchatchilaBanOutcome, Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan,
                           NatBarNatOutcome.toScopedVerdict, Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict,
                           Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                           ScopedVerdict.floorRuling, Ruling.severity]
           · simp only [↓reduceIte, Siman95.Seif02.seif_95_2_natBarNatDHeteira, Siman96.Seif01.seif_96_1_charif]
             cases hasSixtyFold vols.foodVol ((if dirty then vols.residueVol else 0) + vols.absorbedPotVol) <;>
               cases dirty <;> cases query with
               | cookLchatchilaInPot =>
                 cases cooked <;> cases ‹Siman95.NatBarNatLchatchilaRule›.permitsLchatchila <;>
                   simp [enforceDirtyLchatchilaBanOutcome, Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan,
                         FlavorKind.conflictsBasarBeChalav, NatBarNatOutcome.toScopedVerdict,
                         Siman95.Seif02.SecondDegreeOutcome.toScopedVerdict,
                         Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                         Siman95.Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict,
                         ScopedVerdict.floorRuling, Ruling.severity]
               | eatAlreadyCookedFood ctx =>
                 cases ctx <;> cases cooked <;> cases ‹Siman95.NatBarNatLchatchilaRule›.permitsLchatchila <;>
                   simp [enforceDirtyLchatchilaBanOutcome, Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan,
                         NatBarNatOutcome.toScopedVerdict, Siman95.Seif02.SecondDegreeOutcome.toScopedVerdict,
                         Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                         ScopedVerdict.floorRuling, Ruling.severity])

/-- **Systemic No-Downgrade Invariant (Dirty Pot *B'Ein*):**
Having actual residue in the pot (`hasActualResidueBein := true`) can NEVER weaken
the ruling severity — for ANY volumes, `isCharif`, query, or *shita*! -/
theorem dirty_pot_never_weakens_ruling
    [Siman95.NatBarNatLchatchilaRule]
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (abs : FlavorKind) (byo isCharif : Bool) (companion : FlavorKind)
    (query : UtensilQuery) (cooked : Bool) (vols : UtensilCookingVols) :
    (evalEatCookedPareveWith ⟨abs, byo, false⟩ isCharif companion query cooked vols).floorRuling.severity ≤
    (evalEatCookedPareveWith ⟨abs, byo, true⟩ isCharif companion query cooked vols).floorRuling.severity := by
  have h_imp : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol) = true →
      hasSixtyFold vols.foodVol vols.absorbedPotVol = true :=
    hasSixtyFold_mono_forb vols.foodVol vols.absorbedPotVol (vols.residueVol + vols.absorbedPotVol) (by omega)
  have h_le2 : ∀ r : Ruling, r.severity ≤ 2 := by
    intro r; cases r with
    | mutar => decide
    | assur t => cases t <;> decide
  have h_nd_gen :
      (∀ iss, abs ≠ .nonKosherIssur iss) →
      (∀ iss, companion ≠ .nonKosherIssur iss) →
      (evalEatCookedPareveWith ⟨abs, byo, false⟩ isCharif companion query false vols).floorRuling ≠
        .assur .doraisa :=
    fun hp hc => uncooked_meat_dairy_companion_never_doraisa ⟨abs, byo, false⟩ isCharif companion query vols hp hc
  cases companion with
  | nonKosherIssur _ => exact Nat.le_refl _
  | pareve | meat | dairy =>
    cases abs with
    | pareve => exact Nat.le_refl _
    | nonKosherIssur iss =>
      simp only [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                 Siman95.Seif01.seif_95_1_dirtyPotResidue,
                 Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      cases h_res : hasSixtyFold vols.foodVol vols.residueVol
      · simp only [Bool.false_eq_true, ↓reduceIte, NatBarNatOutcome.toScopedVerdict,
                   Siman95.Seif01.DirtyResidueOutcome.toScopedVerdict, ScopedVerdict.floorRuling, Ruling.severity]
        exact h_le2 _
      · simp only [↓reduceIte]
        refine Nat.le_trans ?_ (enforceDirtyLchatchilaBanOutcome_ge_self ⟨.nonKosherIssur iss, byo, true⟩ _ query _)
        simp only [enforceDirtyLchatchilaBanOutcome, Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan,
                   Bool.not_false, ↓reduceIte]
        cases byo
        · cases isCharif
          · cases query with
            | cookLchatchilaInPot =>
              simp [Siman103.Seif05.seif_103_5_einoBenYomo, NatBarNatOutcome.toScopedVerdict,
                    Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict, ScopedVerdict.floorRuling, Ruling.severity]
            | eatAlreadyCookedFood ctx =>
              cases ctx <;>
                simp [Siman103.Seif05.seif_103_5_einoBenYomo, NatBarNatOutcome.toScopedVerdict,
                      Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict, ScopedVerdict.floorRuling, Ruling.severity]
          · cases ‹Siman96.CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste
            · cases query with
              | cookLchatchilaInPot =>
                simp [Siman103.Seif05.seif_103_5_einoBenYomo, NatBarNatOutcome.toScopedVerdict,
                      Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict, ScopedVerdict.floorRuling, Ruling.severity]
              | eatAlreadyCookedFood ctx =>
                cases ctx <;>
                  simp [Siman103.Seif05.seif_103_5_einoBenYomo, NatBarNatOutcome.toScopedVerdict,
                        Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict, ScopedVerdict.floorRuling, Ruling.severity]
            · simp only [Bool.and_true, ↓reduceIte, Siman103.Seif06.seif_103_6_charifInEinoBenYomoTreif, Nat.zero_add]
              cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol)
              · cases hasSixtyFold vols.foodVol vols.absorbedPotVol <;> cases query with
                | cookLchatchilaInPot =>
                  simp [NatBarNatOutcome.toScopedVerdict, Siman103.Seif06.CharifEinoBenYomoTreifOutcome.toScopedVerdict,
                        ScopedVerdict.floorRuling, Ruling.severity]
                | eatAlreadyCookedFood ctx =>
                  cases ctx <;>
                    simp [NatBarNatOutcome.toScopedVerdict, Siman103.Seif06.CharifEinoBenYomoTreifOutcome.toScopedVerdict,
                          ScopedVerdict.floorRuling, Ruling.severity]
              · have h_sf0 := h_imp h_sf
                simp [h_sf0]
        · simp only [↓reduceIte, Siman95.Seif01.seif_95_1_natBarNatDIssura, Nat.zero_add]
          cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol)
          · cases hasSixtyFold vols.foodVol vols.absorbedPotVol <;> cases query with
            | cookLchatchilaInPot =>
              simp [NatBarNatOutcome.toScopedVerdict, Siman95.Seif01.NatBarNatDIssuraOutcome.toScopedVerdict,
                    ScopedVerdict.floorRuling, Ruling.severity]
            | eatAlreadyCookedFood ctx =>
              cases ctx <;>
                simp [NatBarNatOutcome.toScopedVerdict, Siman95.Seif01.NatBarNatDIssuraOutcome.toScopedVerdict,
                      ScopedVerdict.floorRuling, Ruling.severity]
          · have h_sf0 := h_imp h_sf
            simp [h_sf0]
    | meat | dairy =>
      first
      | (simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome, FlavorKind.conflictsBasarBeChalav]; done)
      | (cases cooked
         · -- Cold eating: clean pot is NEVER D'Oraisa (severity <= 1), unnullified dirty residue is D'Rabbanan (1)
           have h_nd := h_nd_gen (by intro _ h; cases h) (by intro _ h; cases h)
           have h_le1 : ∀ r : Ruling, r ≠ .assur .doraisa → r.severity ≤ 1 := by
             intro r hr
             cases r with
             | mutar => decide
             | assur t =>
               cases t with
               | derabanan => decide
               | doraisa => exact False.elim (hr rfl)
           cases h_res : hasSixtyFold vols.foodVol vols.residueVol
           · have h_lhs := h_le1 _ h_nd
             simp only [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                        FlavorKind.conflictsBasarBeChalav, Siman95.Seif01.seif_95_1_dirtyPotResidue,
                        NatBarNatOutcome.toScopedVerdict, Siman95.Seif01.DirtyResidueOutcome.toScopedVerdict,
                        ScopedVerdict.floorRuling, Ruling.severity,
                        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h_res] at h_lhs ⊢
             exact h_lhs
           · simp only [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                        FlavorKind.conflictsBasarBeChalav, Siman95.Seif01.seif_95_1_dirtyPotResidue,
                        Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, h_res]
             refine Nat.le_trans ?_ (enforceDirtyLchatchilaBanOutcome_ge_self ⟨_, byo, true⟩ _ query _)
             simp only [enforceDirtyLchatchilaBanOutcome, Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan,
                        Bool.not_false, ↓reduceIte]
             cases byo
             · cases isCharif
               · simp [Siman103.Seif05.seif_103_5_einoBenYomo, NatBarNatOutcome.toScopedVerdict,
                       Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict, ScopedVerdict.floorRuling, Ruling.severity]
               · cases ‹Siman96.CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste
                 · simp [Siman103.Seif05.seif_103_5_einoBenYomo, NatBarNatOutcome.toScopedVerdict,
                         Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict, ScopedVerdict.floorRuling, Ruling.severity]
                 · simp only [Bool.and_true, ↓reduceIte, Siman96.Seif01.seif_96_1_charif, Nat.zero_add]
                   cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol)
                   · cases hasSixtyFold vols.foodVol vols.absorbedPotVol <;> cases query with
                     | cookLchatchilaInPot =>
                       simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                             ScopedVerdict.floorRuling, Ruling.severity]
                     | eatAlreadyCookedFood ctx =>
                       cases ctx <;>
                         simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                               ScopedVerdict.floorRuling, Ruling.severity]
                   · have h_sf0 := h_imp h_sf
                     simp [h_sf0]
             · cases isCharif
               · exact Nat.le_refl _
               · simp only [↓reduceIte, Siman96.Seif01.seif_96_1_charif, Nat.zero_add]
                 cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol)
                 · cases hasSixtyFold vols.foodVol vols.absorbedPotVol <;> cases query with
                   | cookLchatchilaInPot =>
                     cases ‹Siman95.NatBarNatLchatchilaRule›.permitsLchatchila <;>
                       simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                             ScopedVerdict.floorRuling, Ruling.severity]
                   | eatAlreadyCookedFood ctx =>
                     cases ctx <;> cases ‹Siman95.NatBarNatLchatchilaRule›.permitsLchatchila <;>
                       simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                             ScopedVerdict.floorRuling, Ruling.severity]
                 · have h_sf0 := h_imp h_sf
                   simp [h_sf0]
         · -- Cooked together: unnullified dirty residue is D'Oraisa (2 = max!)
           simp only [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                      FlavorKind.conflictsBasarBeChalav, Siman95.Seif01.seif_95_1_dirtyPotResidue,
                      Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
           cases h_res : hasSixtyFold vols.foodVol vols.residueVol
           · simp only [Bool.false_eq_true, ↓reduceIte, NatBarNatOutcome.toScopedVerdict,
                        Siman95.Seif01.DirtyResidueOutcome.toScopedVerdict,
                        ScopedVerdict.floorRuling, Ruling.severity]
             exact h_le2 _
           · simp only [↓reduceIte]
             refine Nat.le_trans ?_ (enforceDirtyLchatchilaBanOutcome_ge_self ⟨_, byo, true⟩ _ query _)
             simp only [enforceDirtyLchatchilaBanOutcome, Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan,
                        Bool.not_false, ↓reduceIte]
             cases byo
             · cases isCharif
               · simp [Siman103.Seif05.seif_103_5_einoBenYomo, NatBarNatOutcome.toScopedVerdict,
                       Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict, ScopedVerdict.floorRuling, Ruling.severity]
               · cases ‹Siman96.CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste
                 · simp [Siman103.Seif05.seif_103_5_einoBenYomo, NatBarNatOutcome.toScopedVerdict,
                         Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict, ScopedVerdict.floorRuling, Ruling.severity]
                 · simp only [Bool.and_true, ↓reduceIte, Siman96.Seif01.seif_96_1_charif, Nat.zero_add]
                   cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol)
                   · cases hasSixtyFold vols.foodVol vols.absorbedPotVol <;> cases query with
                     | cookLchatchilaInPot =>
                       simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                             ScopedVerdict.floorRuling, Ruling.severity]
                     | eatAlreadyCookedFood ctx =>
                       cases ctx <;>
                         simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                               ScopedVerdict.floorRuling, Ruling.severity]
                   · have h_sf0 := h_imp h_sf
                     simp [h_sf0]
             · cases isCharif
               · exact Nat.le_refl _
               · simp only [↓reduceIte, Siman96.Seif01.seif_96_1_charif, Nat.zero_add]
                 cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol)
                 · cases hasSixtyFold vols.foodVol vols.absorbedPotVol <;> cases query with
                   | cookLchatchilaInPot =>
                     cases ‹Siman95.NatBarNatLchatchilaRule›.permitsLchatchila <;>
                       simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                             ScopedVerdict.floorRuling, Ruling.severity]
                   | eatAlreadyCookedFood ctx =>
                     cases ctx <;> cases ‹Siman95.NatBarNatLchatchilaRule›.permitsLchatchila <;>
                       simp [NatBarNatOutcome.toScopedVerdict, Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
                             ScopedVerdict.floorRuling, Ruling.severity]
                 · have h_sf0 := h_imp h_sf
                   simp [h_sf0])

/-- **Theorem 1 (PR #5 Audit #3b — SA YD 103:5 — Already-Cooked Food in Clean *Eino Ben Yomo* Treif Pot is `MUTAR`):**
Even when `eatWithCompanionCtx = .lchatchila`, food **already cooked** in a clean *Eino Ben Yomo*
non-kosher pot (non-charif) is `MUTAR` *L'Kuli Alma* (`התבשיל מותר`, citing `"SA YD 103:5"`),
while asking *l'chatchila* BEFORE cooking (`cookLchatchilaInPot`) is `ASSUR (D'Rabbanan)`! -/
theorem sa_103_5_already_cooked_eino_ben_yomo_treif_mutar
    [Siman95.NatBarNatLchatchilaRule]
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (iss : IssurId) (ctx : RulingContext) (cooked : Bool) (vols : UtensilCookingVols) :
    (evalEatCookedPareveWith ⟨.nonKosherIssur iss, false, false⟩ false .pareve (.eatAlreadyCookedFood ctx) cooked vols).floorRuling =
      .mutar ∧
    (evalEatCookedPareveWith ⟨.nonKosherIssur iss, false, false⟩ false .pareve (.eatAlreadyCookedFood ctx) cooked vols).citation.source =
      "SA YD 103:5" ∧
    (evalEatCookedPareveWith ⟨.nonKosherIssur iss, false, false⟩ false .pareve .cookLchatchilaInPot cooked vols).floorRuling =
      .assur .derabanan := by
  cases ctx <;> exact ⟨rfl, rfl, rfl⟩

/-- **Theorem 2 (PR #5 Audit #4 — Rema YD 103:5 — Dirty *Eino Ben Yomo* Treif Pot with 60× Against Residue is `MUTAR`):**
When already-cooked non-charif food has ≥ 60× against the tangible residue in an *Eino Ben Yomo*
non-kosher pot (`foodVol ≥ 60 * residueVol`), it is `MUTAR` *L'Kuli Alma* and cites `"Rema YD 103:5"`. -/
theorem rema_103_5_dirty_eino_ben_yomo_with_60x_mutar
    [Siman95.NatBarNatLchatchilaRule]
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (iss : IssurId) (ctx : RulingContext) (cooked : Bool) (vols : UtensilCookingVols)
    (h_60 : hasSixtyFold vols.foodVol vols.residueVol = true) :
    (evalEatCookedPareveWith ⟨.nonKosherIssur iss, false, true⟩ false .pareve (.eatAlreadyCookedFood ctx) cooked vols).floorRuling =
      .mutar ∧
    (evalEatCookedPareveWith ⟨.nonKosherIssur iss, false, true⟩ false .pareve (.eatAlreadyCookedFood ctx) cooked vols).citation.source =
      "Rema YD 103:5" := by
  cases ctx <;>
    exact ⟨by simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                    Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman103.Seif05.seif_103_5_einoBenYomo,
                    enforceDirtyLchatchilaBanOutcome, Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan,
                    NatBarNatOutcome.toScopedVerdict, Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict,
                    ScopedVerdict.floorRuling, h_60],
           by simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                    Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman103.Seif05.seif_103_5_einoBenYomo,
                    enforceDirtyLchatchilaBanOutcome, Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan,
                    NatBarNatOutcome.toScopedVerdict, Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict,
                    ScopedVerdict.citation, Siman103.Seif05.anchorEinoBenYomoIssurDirtySixtyFold,
                    SourceAnchor.toCitation, h_60]⟩

/-- **Theorem 3 (PR #5 Audit #4 — SA YD 95:1 — Dirty *Ben Yomo* Dairy Pot with 60× Against Residue Restores *Nat bar Nat*):**
If food cooked in a dirty `benYomo` dairy pot has ≥ 60× against `residueVol`, the residue is
nullified (SA YD 95:1) and *b'dieved* with meat it is `MUTAR` *L'Kuli Alma*! -/
theorem sa_95_1_dirty_dairy_pot_with_60x_restores_nat_bar_nat
    [Siman95.NatBarNatLchatchilaRule]
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (cooked : Bool) (vols : UtensilCookingVols)
    (h_60 : hasSixtyFold vols.foodVol vols.residueVol = true) :
    (evalEatCookedPareveWith ⟨.dairy, true, true⟩ false .meat (.eatAlreadyCookedFood .bdieved) cooked vols).floorRuling =
      .mutar := by
  simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
        Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman95.Seif02.seif_95_2_natBarNatDHeteira,
        enforceDirtyLchatchilaBanOutcome, Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan,
        FlavorKind.conflictsBasarBeChalav, NatBarNatOutcome.toScopedVerdict,
        Siman95.Seif02.SecondDegreeOutcome.toScopedVerdict, ScopedVerdict.floorRuling, h_60]

/-- **Theorem 4 (PR #5 Audit #4 — Rema YD 95:2 / SA YD 96:1 — *Davar Charif* 60× Boundary):**
When *Davar Charif* cooked in a clean `benYomo` dairy pot has ≥ 60× against `absorbedPotVol`,
it is `MUTAR` *b'dieved* with meat *L'Kuli Alma*; when `< 60×`, it is `ASSUR` *L'Kuli Alma*
(`D'Rabbanan` cold, `D'Oraisa` cooked)! -/
theorem rema_95_2_charif_60x_boundary
    [Siman95.NatBarNatLchatchilaRule]
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (vols : UtensilCookingVols) :
    (hasSixtyFold vols.foodVol vols.absorbedPotVol = true →
      (evalEatCookedPareveWith ⟨.dairy, true, false⟩ true .meat (.eatAlreadyCookedFood .bdieved) true vols).floorRuling =
        .mutar) ∧
    (hasSixtyFold vols.foodVol vols.absorbedPotVol = false →
      (evalEatCookedPareveWith ⟨.dairy, true, false⟩ true .meat (.eatAlreadyCookedFood .bdieved) false vols).floorRuling =
        .assur .derabanan ∧
      (evalEatCookedPareveWith ⟨.dairy, true, false⟩ true .meat (.eatAlreadyCookedFood .bdieved) true vols).floorRuling =
        .assur .doraisa) := by
  constructor
  · intro h_60
    simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
          Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman96.Seif01.seif_96_1_charif,
          enforceDirtyLchatchilaBanOutcome, Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan,
          FlavorKind.conflictsBasarBeChalav, NatBarNatOutcome.toScopedVerdict,
          Siman96.Seif01.CharifBbcOutcome.toScopedVerdict, ScopedVerdict.floorRuling, h_60]
  · intro h_no60
    constructor <;>
      simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
            Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman96.Seif01.seif_96_1_charif,
            enforceDirtyLchatchilaBanOutcome, Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan,
            FlavorKind.conflictsBasarBeChalav, NatBarNatOutcome.toScopedVerdict,
            Siman96.Seif01.CharifBbcOutcome.toScopedVerdict, ScopedVerdict.floorRuling, h_no60]

/-- **Theorem 5 (*Nat bar Nat d'Issura* Without 60× is ALWAYS *Assur D'Oraisa L'Kuli Alma*, YD 95:1):**
Cooking pareve food in a `benYomo` non-kosher pot without 60× (default `vols = {}`) produces
forbidden food *D'Oraisa* *L'Kuli Alma*! -/
theorem nat_bar_nat_dissura_without_60x_always_assur_kuli_alma
    [Siman95.NatBarNatLchatchilaRule]
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (iss : IssurId) (dirty isCharif : Bool) (companion : FlavorKind)
    (query : UtensilQuery) (cooked : Bool) :
    (evalEatCookedPareveWith ⟨.nonKosherIssur iss, true, dirty⟩ isCharif companion query cooked {}).floorRuling =
      .assur .doraisa := by
  cases companion <;> cases dirty <;> cases isCharif <;>
    simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
          Siman95.Seif01.seif_95_1_dirtyPotResidue, Siman95.Seif01.seif_95_1_natBarNatDIssura,
          enforceDirtyLchatchilaBanOutcome, Siman95.Seif01.seif_95_1_dirtyPotLchatchilaBan,
          NatBarNatOutcome.toScopedVerdict, Siman95.Seif01.DirtyResidueOutcome.toScopedVerdict,
          Siman95.Seif01.NatBarNatDIssuraOutcome.toScopedVerdict, hasSixtyFold, ScopedVerdict.floorRuling]

/-- **Theorem 6 (*Nat bar Nat d'Heteira B'Dieved* is *Mutar L'Kuli Alma*, YD 95:2):** -/
theorem nat_bar_nat_dheteira_bdieved_kuli_alma_mutar
    [Siman95.NatBarNatLchatchilaRule]
    [Siman96.CharifRejuvenatesEinoBenYomoRule] :
    (evalEatCookedPareveWith ⟨.dairy, true, false⟩ false .meat (.eatAlreadyCookedFood .bdieved)).floorRuling = .mutar ∧
    (evalNatBarNatResolution ⟨.dairy, true, false⟩ false .meat (.eatAlreadyCookedFood .bdieved)).isKuliAlma = true := by
  exact ⟨rfl, by decide⟩

/-- **Theorem 7 (*Nat bar Nat d'Heteira L'Chatchila* — Exact Mechaber vs. Rema Split, YD 95:1–2):** -/
theorem nat_bar_nat_lchatchila_exact_split :
    (letI := ShitaMechaberNat.instNatBarNatLchatchila
     letI := ShitaMechaberNat.instCharifEinoBenYomo
     (evalEatCookedPareveWith ⟨.dairy, true, false⟩ false .meat (.eatAlreadyCookedFood .lchatchila)).floorRuling = .mutar) ∧
    (letI := ShitaRemaNat.instNatBarNatLchatchila
     letI := ShitaRemaNat.instCharifEinoBenYomo
     (evalEatCookedPareveWith ⟨.dairy, true, false⟩ false .meat (.eatAlreadyCookedFood .lchatchila)).floorRuling = .assur .derabanan) ∧
    (evalNatBarNatResolution ⟨.dairy, true, false⟩ false .meat (.eatAlreadyCookedFood .lchatchila)).activeDisputes =
      [Siman95.disputeNatBarNatLchatchila] := by
  exact ⟨rfl, rfl, by decide⟩

/-- **Theorem 8 (*Charif* in Clean *Eino Ben Yomo* Dairy Pot Without 60× — Exact Split, YD 95:2 / 96:1 / 103:6):** -/
theorem charif_eino_ben_yomo_exact_split (query : UtensilQuery) :
    (evalNatBarNatResolution ⟨.dairy, false, false⟩ true .meat query).activeDisputes =
      [Siman96.disputeCharifRejuvenatesEinoBenYomo] := by
  cases query with
  | cookLchatchilaInPot => decide
  | eatAlreadyCookedFood ctx => cases ctx <;> decide

/-- **Theorem 9 (PR #5 Audit #4 — *Charif* in Clean *Ben Yomo* Dairy Pot WITH 60× *L'Chatchila* — Exact Split):**
Even with ≥ 60× against absorbed taste, `evalNatBarNatResolution` isolates `disputeNatBarNatLchatchila`
when `query = .eatAlreadyCookedFood .lchatchila` (Mechaber permits, Rema forbids *l'chatchila*)! -/
theorem charif_ben_yomo_60x_lchatchila_exact_split :
    let vols60 : UtensilCookingVols := { foodVol := 60, residueVol := 1, absorbedPotVol := 1 }
    (evalNatBarNatResolution ⟨.dairy, true, false⟩ true .meat (.eatAlreadyCookedFood .lchatchila) false vols60).activeDisputes =
      [Siman95.disputeNatBarNatLchatchila] := by
  decide

/-! ## 6. Constructive `Type`-Valued Derivations (`NatBarNatDeriv`) & 4-Part `PsakReceipt` -/

/-- Fine-grained `ProhibitionSeverity` for an active `IssurId` at `.doraisa`. -/
def doraisaSeverityForIssur : IssurId → ProhibitionSeverity
  | .dam             => .doraisa .kares
  | .basarBeChalav   => .doraisa .lav
  | .maachalosAsuros => .doraisa .lav
  | .marisAyin       => .doraisa .unspecified
  | .custom _        => .doraisa .unspecified

/-- Constructive `Type`-valued derivation for the full multi-hop utensil pipeline
(`evalEatCookedPareveWith`), binding every branch directly to its canonical `SourceAnchor`,
fine-grained `IssurFinding`, and exact consulted `DisputeSide`s so citation drift is
structurally impossible. -/
inductive NatBarNatDeriv
    [natRule : Siman95.NatBarNatLchatchilaRule]
    [charifRule : Siman96.CharifRejuvenatesEinoBenYomoRule]
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (query : UtensilQuery) (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) :
    ScopedVerdict → Type where
  | non_kosher_companion (iss : IssurId)
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .nonKosherCompanion iss) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies iss .doraisa anchorYD79_1_non_kosher_companion.toCitation)
  | pareve_no_conflict
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .pareveNoConflict) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.notApplicable .basarBeChalav Siman95.anchorYD95_pareve_pot.toCitation)
  | dirty_residue_issur (iss : IssurId)
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .dirtyResidue (.nonKosherIssur iss)) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies iss .doraisa Siman95.anchorYD95_1_direct_residue_issur.toCitation)
  | dirty_residue_bbc_cooked
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .dirtyResidue .bbcCooked) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies .basarBeChalav .doraisa Siman95.anchorYD95_1_direct_residue_bbc_cooked.toCitation)
  | dirty_residue_bbc_cold
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .dirtyResidue .bbcCold) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies .basarBeChalav .derabanan Siman95.anchorYD95_1_direct_residue_bbc_cold.toCitation)
  | dissura_60x_cook_lchatchila (iss : IssurId)
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .natBarNatDIssura (.sixtyFoldCookLchatchila iss)) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies iss .derabanan Siman95.anchorYD95_1_dissura_60x_cook_lchatchila.toCitation)
  | dissura_60x_already_cooked (iss : IssurId)
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .natBarNatDIssura (.sixtyFoldAlreadyCooked iss)) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.notApplicable iss Siman95.anchorYD95_1_dissura_60x_already_cooked.toCitation)
  | dissura_below_60x (iss : IssurId)
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .natBarNatDIssura (.belowSixtyFold iss)) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies iss .doraisa Siman95.anchorYD95_1_dissura.toCitation)
  | dheteira_bdieved
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .natBarNatDHeteira .dheteiraBdieved) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.notApplicable .basarBeChalav Siman95.anchorYD95_2_dheteira_bdieved.toCitation)
  | dheteira_mechaber_lchatchila
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .natBarNatDHeteira .dheteiraMechaberLchatchila) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.notApplicable .basarBeChalav Siman95.anchorYD95_1_2_dheteira_mechaber.toCitation)
  | dheteira_rema_lchatchila
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .natBarNatDHeteira .dheteiraRemaLchatchila) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies .basarBeChalav .derabanan Siman95.anchorYD95_2_dheteira_lchatchila.toCitation)
  | charif_bbc_60x_cook_lchatchila_ben_yomo
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .charifBbc (.sixtyFoldCookLchatchila true)) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies .basarBeChalav .derabanan Siman95.anchorYD95_2_charif_60x_cook_lchatchila.toCitation)
  | charif_bbc_60x_cook_lchatchila_eino_ben_yomo
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .charifBbc (.sixtyFoldCookLchatchila false)) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies .basarBeChalav .derabanan Siman96.anchorYD96_1_charif_60x_cook_lchatchila_eino_ben_yomo.toCitation)
  | charif_bbc_60x_rema_lchatchila
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .charifBbc .sixtyFoldRemaLchatchila) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies .basarBeChalav .derabanan Siman95.anchorYD95_2_charif_60x_rema_lchatchila.toCitation)
  | charif_bbc_60x_permitted_lchatchila
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .charifBbc .sixtyFoldPermittedLchatchila) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.notApplicable .basarBeChalav Siman95.anchorYD95_2_charif_60x_permitted_lchatchila.toCitation)
  | charif_bbc_60x_permitted_bdieved
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .charifBbc .sixtyFoldPermittedBdieved) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.notApplicable .basarBeChalav Siman95.anchorYD95_2_charif_60x_permitted_bdieved.toCitation)
  | charif_bbc_ben_yomo_cooked
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .charifBbc .benYomoCooked) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies .basarBeChalav .doraisa Siman95.anchorYD95_2_96_4_charif_ben_yomo_cooked.toCitation)
  | charif_bbc_ben_yomo_cold
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .charifBbc .benYomoCold) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies .basarBeChalav .derabanan Siman95.anchorYD95_2_96_4_charif_ben_yomo_cold.toCitation)
  | charif_bbc_eino_ben_yomo
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .charifBbc .einoBenYomo) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies .basarBeChalav .derabanan Siman96.anchorYD96_charif_eino_ben_yomo.toCitation)
  | charif_treif_60x_cook_lchatchila (iss : IssurId)
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .charifEinoBenYomoTreif (.sixtyFoldCookLchatchila iss)) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies iss .derabanan Siman103.anchorYD103_6_charif_treif_60x_cook_lchatchila.toCitation)
  | charif_treif_60x_already_cooked (iss : IssurId)
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .charifEinoBenYomoTreif (.sixtyFoldAlreadyCooked iss)) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.notApplicable iss Siman103.anchorYD103_6_charif_treif_60x_already_cooked.toCitation)
  | charif_treif_below_60x (iss : IssurId)
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .charifEinoBenYomoTreif (.belowSixtyFold iss)) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies iss .doraisa Siman103.anchorYD103_6_charif_treif_below_60x.toCitation)
  | eino_ben_yomo_issur_cook_lchatchila (iss : IssurId)
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .einoBenYomo (.issurCookLchatchila iss)) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies iss .derabanan Siman103.anchorYD103_5_eino_ben_yomo_issur_lchatchila.toCitation)
  | eino_ben_yomo_issur_already_cooked_clean (iss : IssurId)
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .einoBenYomo (.issurAlreadyCookedClean iss)) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.notApplicable iss Siman103.anchorYD103_5_eino_ben_yomo_issur_bdieved.toCitation)
  | eino_ben_yomo_issur_already_cooked_dirty_60x (iss : IssurId)
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .einoBenYomo (.issurAlreadyCookedDirtySixtyFold iss)) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.notApplicable iss Siman103.anchorYD103_5_eino_ben_yomo_issur_dirty_60x.toCitation)
  | eino_ben_yomo_pareve_no_conflict
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .einoBenYomo .pareveNoConflict) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.notApplicable .basarBeChalav Siman103.anchorYD103_5_pareve_no_conflict.toCitation)
  | eino_ben_yomo_bbc_clean
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .einoBenYomo .bbcCleanPermitted) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.notApplicable .basarBeChalav Siman103.anchorYD103_5_eino_ben_yomo_bbc.toCitation)
  | eino_ben_yomo_bbc_dirty_60x
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .einoBenYomo .bbcDirtySixtyFoldPermitted) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.notApplicable .basarBeChalav Siman103.anchorYD103_5_eino_ben_yomo_bbc_dirty_60x.toCitation)
  | dirty_lchatchila_ban_issur (iss : IssurId)
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .dirtyLchatchilaBan (.banIssur iss)) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies iss .derabanan Siman95.anchorYD95_1_dirty_lchatchila_ban_issur.toCitation)
  | dirty_lchatchila_ban_bbc
      (h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols =
           .dirtyLchatchilaBan .banBbc) :
      NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols
        (.applies .basarBeChalav .derabanan Siman95.anchorYD95_1_dirty_lchatchila_ban_bbc.toCitation)

def NatBarNatDeriv.findings
    [Siman95.NatBarNatLchatchilaRule] [Siman96.CharifRejuvenatesEinoBenYomoRule]
    {u : Utensil} {isCharif : Bool} {eatenWith : FlavorStatus}
    {query : UtensilQuery} {cooked : Bool} {vols : UtensilCookingVols} {v : ScopedVerdict} :
    NatBarNatDeriv u isCharif eatenWith query cooked vols v → List IssurFinding
  | .non_kosher_companion iss _ =>
    [⟨iss, doraisaSeverityForIssur iss, anchorYD79_1_non_kosher_companion⟩]
  | .pareve_no_conflict _ => []
  | .dirty_residue_issur iss _ =>
    [⟨iss, doraisaSeverityForIssur iss, Siman95.anchorYD95_1_direct_residue_issur⟩]
  | .dirty_residue_bbc_cooked _ =>
    [⟨.basarBeChalav, .doraisa .lav, Siman95.anchorYD95_1_direct_residue_bbc_cooked⟩]
  | .dirty_residue_bbc_cold _ =>
    [⟨.basarBeChalav, .derabanan, Siman95.anchorYD95_1_direct_residue_bbc_cold⟩]
  | .dissura_60x_cook_lchatchila iss _ =>
    [⟨iss, .derabanan, Siman95.anchorYD95_1_dissura_60x_cook_lchatchila⟩]
  | .dissura_60x_already_cooked _ _ => []
  | .dissura_below_60x iss _ =>
    [⟨iss, doraisaSeverityForIssur iss, Siman95.anchorYD95_1_dissura⟩]
  | .dheteira_bdieved _ => []
  | .dheteira_mechaber_lchatchila _ => []
  | .dheteira_rema_lchatchila _ =>
    [⟨.basarBeChalav, .derabanan, Siman95.anchorYD95_2_dheteira_lchatchila⟩]
  | .charif_bbc_60x_cook_lchatchila_ben_yomo _ =>
    [⟨.basarBeChalav, .derabanan, Siman95.anchorYD95_2_charif_60x_cook_lchatchila⟩]
  | .charif_bbc_60x_cook_lchatchila_eino_ben_yomo _ =>
    [⟨.basarBeChalav, .derabanan, Siman96.anchorYD96_1_charif_60x_cook_lchatchila_eino_ben_yomo⟩]
  | .charif_bbc_60x_rema_lchatchila _ =>
    [⟨.basarBeChalav, .derabanan, Siman95.anchorYD95_2_charif_60x_rema_lchatchila⟩]
  | .charif_bbc_60x_permitted_lchatchila _ => []
  | .charif_bbc_60x_permitted_bdieved _ => []
  | .charif_bbc_ben_yomo_cooked _ =>
    [⟨.basarBeChalav, .doraisa .lav, Siman95.anchorYD95_2_96_4_charif_ben_yomo_cooked⟩]
  | .charif_bbc_ben_yomo_cold _ =>
    [⟨.basarBeChalav, .derabanan, Siman95.anchorYD95_2_96_4_charif_ben_yomo_cold⟩]
  | .charif_bbc_eino_ben_yomo _ =>
    [⟨.basarBeChalav, .derabanan, Siman96.anchorYD96_charif_eino_ben_yomo⟩]
  | .charif_treif_60x_cook_lchatchila iss _ =>
    [⟨iss, .derabanan, Siman103.anchorYD103_6_charif_treif_60x_cook_lchatchila⟩]
  | .charif_treif_60x_already_cooked _ _ => []
  | .charif_treif_below_60x iss _ =>
    [⟨iss, doraisaSeverityForIssur iss, Siman103.anchorYD103_6_charif_treif_below_60x⟩]
  | .eino_ben_yomo_issur_cook_lchatchila iss _ =>
    [⟨iss, .derabanan, Siman103.anchorYD103_5_eino_ben_yomo_issur_lchatchila⟩]
  | .eino_ben_yomo_issur_already_cooked_clean _ _ => []
  | .eino_ben_yomo_issur_already_cooked_dirty_60x _ _ => []
  | .eino_ben_yomo_pareve_no_conflict _ => []
  | .eino_ben_yomo_bbc_clean _ => []
  | .eino_ben_yomo_bbc_dirty_60x _ => []
  | .dirty_lchatchila_ban_issur iss _ =>
    [⟨iss, .derabanan, Siman95.anchorYD95_1_dirty_lchatchila_ban_issur⟩]
  | .dirty_lchatchila_ban_bbc _ =>
    [⟨.basarBeChalav, .derabanan, Siman95.anchorYD95_1_dirty_lchatchila_ban_bbc⟩]

def NatBarNatDeriv.toDerivationNode
    [Siman95.NatBarNatLchatchilaRule] [Siman96.CharifRejuvenatesEinoBenYomoRule]
    {u : Utensil} {isCharif : Bool} {eatenWith : FlavorStatus}
    {query : UtensilQuery} {cooked : Bool} {vols : UtensilCookingVols} {v : ScopedVerdict} :
    NatBarNatDeriv u isCharif eatenWith query cooked vols v → DerivationNode
  | .non_kosher_companion iss _ =>
    .node "NatBarNat.eat.non_kosher_companion"
      s!"Consuming food alongside/cooked with non-kosher companion ({iss.pretty}) -> ASSUR ({(doraisaSeverityForIssur iss).pretty})"
      anchorYD79_1_non_kosher_companion
      [("companion", eatenWith.pretty)] [] []
  | .pareve_no_conflict _ =>
    .node "NatBarNat.eat.pareve_no_conflict"
      "Pareve utensil (or non-conflicting absorbed flavor) -> Not Applicable"
      Siman95.anchorYD95_pareve_pot
      [("utensil", u.pretty), ("companion", eatenWith.pretty)] [] []
  | .dirty_residue_issur iss _ =>
    .node "NatBarNat.seif_95_1.dirty_residue_issur"
      s!"Dirty non-kosher utensil with actual residue (b'ein) without 60x ({vols.pretty}) -> ASSUR ({(doraisaSeverityForIssur iss).pretty})"
      Siman95.anchorYD95_1_direct_residue_issur
      [("utensil", u.pretty), ("volumes", vols.pretty)] [] []
  | .dirty_residue_bbc_cooked _ =>
    .node "NatBarNat.seif_95_1.dirty_residue_bbc_cooked"
      s!"Direct {u.absorbed.pretty} residue (b'ein) without 60x cooked with {eatenWith.pretty} -> ASSUR (D'Oraisa — Lav)"
      Siman95.anchorYD95_1_direct_residue_bbc_cooked
      [("utensil", u.pretty), ("companion", eatenWith.pretty), ("volumes", vols.pretty)] [] []
  | .dirty_residue_bbc_cold _ =>
    .node "NatBarNat.seif_95_1.dirty_residue_bbc_cold"
      s!"Direct {u.absorbed.pretty} residue (b'ein) without 60x eaten cold with {eatenWith.pretty} -> ASSUR (D'Rabbanan)"
      Siman95.anchorYD95_1_direct_residue_bbc_cold
      [("utensil", u.pretty), ("companion", eatenWith.pretty), ("volumes", vols.pretty)] [] []
  | .dissura_60x_cook_lchatchila iss _ =>
    .node "NatBarNat.seif_95_1.dissura_60x_cook_lchatchila"
      s!"Cannot deliberately cook l'chatchila in Ben Yomo {iss.pretty} pot relying on 60x (Ein Mevatlin) -> ASSUR (D'Rabbanan)"
      Siman95.anchorYD95_1_dissura_60x_cook_lchatchila
      [("utensil", u.pretty), ("query", query.pretty), ("volumes", vols.pretty)] [] []
  | .dissura_60x_already_cooked iss _ =>
    .node "NatBarNat.seif_95_1.dissura_60x_already_cooked"
      s!"Food already cooked in Ben Yomo {iss.pretty} pot has >= 60x against absorbed bliyos -> batel b'shishim"
      Siman95.anchorYD95_1_dissura_60x_already_cooked
      [("utensil", u.pretty), ("query", query.pretty), ("volumes", vols.pretty)] [] []
  | .dissura_below_60x iss _ =>
    .node "NatBarNat.seif_95_1.dissura_below_60x"
      s!"Nat bar Nat d'Issura ({iss.pretty} Ben Yomo pot without 60x) -> ASSUR ({(doraisaSeverityForIssur iss).pretty})"
      Siman95.anchorYD95_1_dissura
      [("utensil", u.pretty), ("volumes", vols.pretty)] [] []
  | .dheteira_bdieved _ =>
    .node "NatBarNat.seif_95_2.dheteira_bdieved"
      s!"Nat bar Nat d'Heteira ({u.absorbed.pretty} pot with {eatenWith.pretty}) is permitted b'dieved L'Kuli Alma"
      Siman95.anchorYD95_2_dheteira_bdieved
      [("utensil", u.pretty), ("companion", eatenWith.pretty), ("query", query.pretty)] [] []
  | .dheteira_mechaber_lchatchila _ =>
    .node "NatBarNat.seif_95_2.dheteira_mechaber_lchatchila"
      s!"Mechaber (SA YD 95:1–2): Nat bar Nat d'Heteira ({u.absorbed.pretty} pot with {eatenWith.pretty}) permitted even l'chatchila"
      Siman95.anchorYD95_1_2_dheteira_mechaber
      [("utensil", u.pretty), ("companion", eatenWith.pretty), ("query", query.pretty)]
      [⟨Siman95.disputeNatBarNatLchatchila, true⟩] []
  | .dheteira_rema_lchatchila _ =>
    .node "NatBarNat.seif_95_2.dheteira_rema_lchatchila"
      s!"Rema (YD 95:2): Nat bar Nat d'Heteira ({u.absorbed.pretty} pot with {eatenWith.pretty}) forbidden l'chatchila (D'Rabbanan)"
      Siman95.anchorYD95_2_dheteira_lchatchila
      [("utensil", u.pretty), ("companion", eatenWith.pretty), ("query", query.pretty)]
      [⟨Siman95.disputeNatBarNatLchatchila, false⟩] []
  | .charif_bbc_60x_cook_lchatchila_ben_yomo _ =>
    .node "NatBarNat.seif_96_1.charif_bbc_60x_cook_lchatchila_ben_yomo"
      "Cannot deliberately cook Davar Charif in Ben Yomo meat/dairy pot relying on 60x l'chatchila -> ASSUR (D'Rabbanan)"
      Siman95.anchorYD95_2_charif_60x_cook_lchatchila
      [("utensil", u.pretty), ("query", query.pretty), ("volumes", vols.pretty)] [] []
  | .charif_bbc_60x_cook_lchatchila_eino_ben_yomo _ =>
    .node "NatBarNat.seif_96_1.charif_bbc_60x_cook_lchatchila_eino_ben_yomo"
      "Cannot deliberately cook Davar Charif in Eino Ben Yomo meat/dairy pot relying on 60x l'chatchila -> ASSUR (D'Rabbanan)"
      Siman96.anchorYD96_1_charif_60x_cook_lchatchila_eino_ben_yomo
      [("utensil", u.pretty), ("query", query.pretty), ("volumes", vols.pretty)]
      [⟨Siman96.disputeCharifRejuvenatesEinoBenYomo, true⟩] []
  | .charif_bbc_60x_rema_lchatchila _ =>
    .node "NatBarNat.seif_96_1.charif_bbc_60x_rema_lchatchila"
      "Rema (YD 95:2): Even with 60x against absorbed bliyos, Ben Yomo pot food is forbidden with opposite type l'chatchila -> ASSUR (D'Rabbanan)"
      Siman95.anchorYD95_2_charif_60x_rema_lchatchila
      [("utensil", u.pretty), ("companion", eatenWith.pretty), ("volumes", vols.pretty)]
      [⟨Siman95.disputeNatBarNatLchatchila, false⟩] []
  | .charif_bbc_60x_permitted_lchatchila _ =>
    let disputes :=
      if u.benYomo then [⟨Siman95.disputeNatBarNatLchatchila, true⟩]
      else [⟨Siman96.disputeCharifRejuvenatesEinoBenYomo, true⟩]
    .node "NatBarNat.seif_96_1.charif_bbc_60x_permitted_lchatchila"
      "Davar Charif has >= 60x against absorbed meat/dairy bliyos (and any residue) -> nullified"
      Siman95.anchorYD95_2_charif_60x_permitted_lchatchila
      [("utensil", u.pretty), ("companion", eatenWith.pretty), ("volumes", vols.pretty)]
      disputes []
  | .charif_bbc_60x_permitted_bdieved _ =>
    let disputes :=
      if u.benYomo then [] else [⟨Siman96.disputeCharifRejuvenatesEinoBenYomo, true⟩]
    .node "NatBarNat.seif_96_1.charif_bbc_60x_permitted_bdieved"
      "Davar Charif cooked in meat/dairy pot has >= 60x against absorbed bliyos -> permitted b'dieved"
      Siman95.anchorYD95_2_charif_60x_permitted_bdieved
      [("utensil", u.pretty), ("companion", eatenWith.pretty), ("volumes", vols.pretty)]
      disputes []
  | .charif_bbc_ben_yomo_cooked _ =>
    .node "NatBarNat.seif_96_1.charif_bbc_ben_yomo_cooked"
      s!"Davar Charif in Ben Yomo {u.absorbed.pretty} pot without 60x cooked with {eatenWith.pretty} -> ASSUR (D'Oraisa — Lav)"
      Siman95.anchorYD95_2_96_4_charif_ben_yomo_cooked
      [("utensil", u.pretty), ("companion", eatenWith.pretty), ("volumes", vols.pretty)] [] []
  | .charif_bbc_ben_yomo_cold _ =>
    .node "NatBarNat.seif_96_1.charif_bbc_ben_yomo_cold"
      s!"Davar Charif in Ben Yomo {u.absorbed.pretty} pot without 60x eaten cold with {eatenWith.pretty} -> ASSUR (D'Rabbanan)"
      Siman95.anchorYD95_2_96_4_charif_ben_yomo_cold
      [("utensil", u.pretty), ("companion", eatenWith.pretty), ("volumes", vols.pretty)] [] []
  | .charif_bbc_eino_ben_yomo _ =>
    .node "NatBarNat.seif_96_1.charif_bbc_eino_ben_yomo"
      s!"Mechaber BY & Rema (YD 103:6 / 95:2 / 96:1): Davar Charif rejuvenates Eino Ben Yomo {u.absorbed.pretty} bliyos without 60x -> ASSUR (D'Rabbanan)"
      Siman96.anchorYD96_charif_eino_ben_yomo
      [("utensil", u.pretty), ("companion", eatenWith.pretty), ("volumes", vols.pretty)]
      [⟨Siman96.disputeCharifRejuvenatesEinoBenYomo, true⟩] []
  | .charif_treif_60x_cook_lchatchila iss _ =>
    .node "NatBarNat.seif_103_6.charif_treif_60x_cook_lchatchila"
      s!"Cannot deliberately cook Davar Charif l'chatchila in Eino Ben Yomo {iss.pretty} pot -> ASSUR (D'Rabbanan)"
      Siman103.anchorYD103_6_charif_treif_60x_cook_lchatchila
      [("utensil", u.pretty), ("query", query.pretty), ("volumes", vols.pretty)]
      [⟨Siman96.disputeCharifRejuvenatesEinoBenYomo, true⟩] []
  | .charif_treif_60x_already_cooked iss _ =>
    .node "NatBarNat.seif_103_6.charif_treif_60x_already_cooked"
      s!"Davar Charif already cooked in Eino Ben Yomo {iss.pretty} pot has >= 60x against absorbed bliyos -> batel b'shishim"
      Siman103.anchorYD103_6_charif_treif_60x_already_cooked
      [("utensil", u.pretty), ("query", query.pretty), ("volumes", vols.pretty)]
      [⟨Siman96.disputeCharifRejuvenatesEinoBenYomo, true⟩] []
  | .charif_treif_below_60x iss _ =>
    .node "NatBarNat.seif_103_6.charif_treif_below_60x"
      s!"SA YD 103:6 (Mechaber BY & Rema): Davar Charif in Eino Ben Yomo {iss.pretty} pot without 60x -> ASSUR ({(doraisaSeverityForIssur iss).pretty})"
      Siman103.anchorYD103_6_charif_treif_below_60x
      [("utensil", u.pretty), ("volumes", vols.pretty)]
      [⟨Siman96.disputeCharifRejuvenatesEinoBenYomo, true⟩] []
  | .eino_ben_yomo_issur_cook_lchatchila iss _ =>
    let disputes := if isCharif then [⟨Siman96.disputeCharifRejuvenatesEinoBenYomo, false⟩] else []
    .node "NatBarNat.seif_103_5.issur_cook_lchatchila"
      s!"SA YD 103:5 / 93:1: Cooking l'chatchila in Eino Ben Yomo {iss.pretty} pot is forbidden D'Rabbanan (gezeirah atu Ben Yomo)"
      Siman103.anchorYD103_5_eino_ben_yomo_issur_lchatchila
      [("utensil", u.pretty), ("query", query.pretty)] disputes []
  | .eino_ben_yomo_issur_already_cooked_clean iss _ =>
    let disputes := if isCharif then [⟨Siman96.disputeCharifRejuvenatesEinoBenYomo, false⟩] else []
    .node "NatBarNat.seif_103_5.issur_already_cooked_clean"
      s!"SA YD 103:5: Food already cooked in clean Eino Ben Yomo {iss.pretty} pot imparts Nat Lifgam -> התבשיל מותר"
      Siman103.anchorYD103_5_eino_ben_yomo_issur_bdieved
      [("utensil", u.pretty), ("query", query.pretty)] disputes []
  | .eino_ben_yomo_issur_already_cooked_dirty_60x iss _ =>
    let disputes := if isCharif then [⟨Siman96.disputeCharifRejuvenatesEinoBenYomo, false⟩] else []
    .node "NatBarNat.seif_103_5.issur_already_cooked_dirty_60x"
      s!"Rema YD 103:5: Eino Ben Yomo {iss.pretty} pot with >= 60x against tangible residue -> permitted L'Kuli Alma"
      Siman103.anchorYD103_5_eino_ben_yomo_issur_dirty_60x
      [("utensil", u.pretty), ("query", query.pretty), ("volumes", vols.pretty)] disputes []
  | .eino_ben_yomo_pareve_no_conflict _ =>
    .node "NatBarNat.seif_103_5.pareve_no_conflict"
      "Pareve utensil has no flavor conflict"
      Siman103.anchorYD103_5_pareve_no_conflict
      [("utensil", u.pretty)] [] []
  | .eino_ben_yomo_bbc_clean _ =>
    let disputes := if isCharif then [⟨Siman96.disputeCharifRejuvenatesEinoBenYomo, false⟩] else []
    .node "NatBarNat.seif_103_5.bbc_clean"
      s!"Clean Eino Ben Yomo {u.absorbed.pretty} pot imparts stale taste (Nat Lifgam) -> permitted with {eatenWith.pretty}"
      Siman103.anchorYD103_5_eino_ben_yomo_bbc
      [("utensil", u.pretty), ("companion", eatenWith.pretty)] disputes []
  | .eino_ben_yomo_bbc_dirty_60x _ =>
    let disputes := if isCharif then [⟨Siman96.disputeCharifRejuvenatesEinoBenYomo, false⟩] else []
    .node "NatBarNat.seif_103_5.bbc_dirty_60x"
      s!"Rema YD 103:5 & 95:2: Eino Ben Yomo {u.absorbed.pretty} pot with >= 60x against residue -> permitted with {eatenWith.pretty}"
      Siman103.anchorYD103_5_eino_ben_yomo_bbc_dirty_60x
      [("utensil", u.pretty), ("companion", eatenWith.pretty), ("volumes", vols.pretty)] disputes []
  | .dirty_lchatchila_ban_issur iss _ =>
    .node "NatBarNat.seif_95_1.dirty_lchatchila_ban_issur"
      s!"SA YD 95:1 & 99:5: Cannot deliberately cook l'chatchila in dirty {iss.pretty} pot relying on 60x (Ein Mevatlin) -> ASSUR (D'Rabbanan)"
      Siman95.anchorYD95_1_dirty_lchatchila_ban_issur
      [("utensil", u.pretty), ("query", query.pretty), ("volumes", vols.pretty)] [] []
  | .dirty_lchatchila_ban_bbc _ =>
    let disputes :=
      if !u.benYomo && isCharif then [⟨Siman96.disputeCharifRejuvenatesEinoBenYomo, false⟩]
      else if u.benYomo && !isCharif then [⟨Siman95.disputeNatBarNatLchatchila, true⟩]
      else []
    .node "NatBarNat.seif_95_1.dirty_lchatchila_ban_bbc"
      s!"SA YD 95:1 & 99:5: Cannot deliberately cook l'chatchila in dirty {u.absorbed.pretty} pot relying on 60x (Ein Mevatlin) -> ASSUR (D'Rabbanan)"
      Siman95.anchorYD95_1_dirty_lchatchila_ban_bbc
      [("utensil", u.pretty), ("companion", eatenWith.pretty), ("query", query.pretty), ("volumes", vols.pretty)]
      disputes []

/-- Exhaustive constructive deriver for the full *Nat bar Nat* + *Charif* + *Eino Ben Yomo* pipeline. -/
def deriveCookAndEat
    [Siman95.NatBarNatLchatchilaRule]
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (query : UtensilQuery) (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) :
    Σ v : ScopedVerdict, NatBarNatDeriv u isCharif eatenWith query cookedWithCompanion vols v :=
  match h : evalEatCookedPareveWithOutcome u isCharif eatenWith query cookedWithCompanion vols with
  | .nonKosherCompanion iss => ⟨_, .non_kosher_companion iss h⟩
  | .pareveNoConflict => ⟨_, .pareve_no_conflict h⟩
  | .dirtyResidue (.nonKosherIssur iss) => ⟨_, .dirty_residue_issur iss h⟩
  | .dirtyResidue .bbcCooked => ⟨_, .dirty_residue_bbc_cooked h⟩
  | .dirtyResidue .bbcCold => ⟨_, .dirty_residue_bbc_cold h⟩
  | .natBarNatDIssura (.sixtyFoldCookLchatchila iss) => ⟨_, .dissura_60x_cook_lchatchila iss h⟩
  | .natBarNatDIssura (.sixtyFoldAlreadyCooked iss) => ⟨_, .dissura_60x_already_cooked iss h⟩
  | .natBarNatDIssura (.belowSixtyFold iss) => ⟨_, .dissura_below_60x iss h⟩
  | .natBarNatDHeteira .dheteiraBdieved => ⟨_, .dheteira_bdieved h⟩
  | .natBarNatDHeteira .dheteiraMechaberLchatchila => ⟨_, .dheteira_mechaber_lchatchila h⟩
  | .natBarNatDHeteira .dheteiraRemaLchatchila => ⟨_, .dheteira_rema_lchatchila h⟩
  | .charifBbc (.sixtyFoldCookLchatchila true) => ⟨_, .charif_bbc_60x_cook_lchatchila_ben_yomo h⟩
  | .charifBbc (.sixtyFoldCookLchatchila false) => ⟨_, .charif_bbc_60x_cook_lchatchila_eino_ben_yomo h⟩
  | .charifBbc .sixtyFoldRemaLchatchila => ⟨_, .charif_bbc_60x_rema_lchatchila h⟩
  | .charifBbc .sixtyFoldPermittedLchatchila => ⟨_, .charif_bbc_60x_permitted_lchatchila h⟩
  | .charifBbc .sixtyFoldPermittedBdieved => ⟨_, .charif_bbc_60x_permitted_bdieved h⟩
  | .charifBbc .benYomoCooked => ⟨_, .charif_bbc_ben_yomo_cooked h⟩
  | .charifBbc .benYomoCold => ⟨_, .charif_bbc_ben_yomo_cold h⟩
  | .charifBbc .einoBenYomo => ⟨_, .charif_bbc_eino_ben_yomo h⟩
  | .charifEinoBenYomoTreif (.sixtyFoldCookLchatchila iss) => ⟨_, .charif_treif_60x_cook_lchatchila iss h⟩
  | .charifEinoBenYomoTreif (.sixtyFoldAlreadyCooked iss) => ⟨_, .charif_treif_60x_already_cooked iss h⟩
  | .charifEinoBenYomoTreif (.belowSixtyFold iss) => ⟨_, .charif_treif_below_60x iss h⟩
  | .einoBenYomo (.issurCookLchatchila iss) => ⟨_, .eino_ben_yomo_issur_cook_lchatchila iss h⟩
  | .einoBenYomo (.issurAlreadyCookedClean iss) => ⟨_, .eino_ben_yomo_issur_already_cooked_clean iss h⟩
  | .einoBenYomo (.issurAlreadyCookedDirtySixtyFold iss) => ⟨_, .eino_ben_yomo_issur_already_cooked_dirty_60x iss h⟩
  | .einoBenYomo .pareveNoConflict => ⟨_, .eino_ben_yomo_pareve_no_conflict h⟩
  | .einoBenYomo .bbcCleanPermitted => ⟨_, .eino_ben_yomo_bbc_clean h⟩
  | .einoBenYomo .bbcDirtySixtyFoldPermitted => ⟨_, .eino_ben_yomo_bbc_dirty_60x h⟩
  | .dirtyLchatchilaBan (.banIssur iss) => ⟨_, .dirty_lchatchila_ban_issur iss h⟩
  | .dirtyLchatchilaBan .banBbc => ⟨_, .dirty_lchatchila_ban_bbc h⟩

/-- **Exact Verdict Soundness Theorem (`NatBarNatDeriv`):**
`deriveCookAndEat` produces the EXACT same `ScopedVerdict` (including exact `floorRuling`
and exact `Citation`) as `evalCookAndEat` universally across ALL inputs and *shitos*! -/
theorem deriveCookAndEat_verdict_eq_eval
    [Siman95.NatBarNatLchatchilaRule]
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (query : UtensilQuery) (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) :
    (deriveCookAndEat u isCharif eatenWith query cookedWithCompanion vols).1 =
      evalCookAndEat u isCharif eatenWith query cookedWithCompanion vols := by
  unfold deriveCookAndEat evalCookAndEat evalEatCookedPareveWith
  split <;> next h =>
    simp [h, NatBarNatOutcome.toScopedVerdict, Siman95.Seif01.DirtyResidueOutcome.toScopedVerdict,
          Siman95.Seif01.NatBarNatDIssuraOutcome.toScopedVerdict,
          Siman95.Seif02.SecondDegreeOutcome.toScopedVerdict,
          Siman96.Seif01.CharifBbcOutcome.toScopedVerdict,
          Siman103.Seif06.CharifEinoBenYomoTreifOutcome.toScopedVerdict,
          Siman103.Seif05.EinoBenYomoOutcome.toScopedVerdict,
          Siman95.Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict]

/-- **Strong Soundness Theorem (`NatBarNatDeriv` — `floorRuling`):** -/
theorem deriveCookAndEat_eq_eval
    [Siman95.NatBarNatLchatchilaRule]
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (query : UtensilQuery) (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) :
    (deriveCookAndEat u isCharif eatenWith query cookedWithCompanion vols).1.floorRuling =
      (evalCookAndEat u isCharif eatenWith query cookedWithCompanion vols).floorRuling :=
  congrArg ScopedVerdict.floorRuling
    (deriveCookAndEat_verdict_eq_eval u isCharif eatenWith query cookedWithCompanion vols)

/-! ### 6.1 Trace-Guided `DisputeTree CertifiedStep` & 4-Part `PsakReceipt` -/

/-- Package a `NatBarNatDeriv` into a proof-carrying `CertifiedStep`. -/
def mkNatBarNatCertifiedStep
    [Siman95.NatBarNatLchatchilaRule] [Siman96.CharifRejuvenatesEinoBenYomoRule]
    {u : Utensil} {isCharif : Bool} {eatenWith : FlavorStatus}
    {query : UtensilQuery} {cooked : Bool} {vols : UtensilCookingVols} {v : ScopedVerdict}
    (d : NatBarNatDeriv u isCharif eatenWith query cooked vols v) : CertifiedStep :=
  { verdict := v, findings := d.findings, derivation := d.toDerivationNode }

/-- Trace-guided `DisputeTree CertifiedStep` for *Nat bar Nat* + *Davar Charif* + *Eino Ben Yomo*.
Queries ONLY the single active dispute axis actually reached by control flow (0 branches on settled paths). -/
def deriveNatBarNatStepTree
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (query : UtensilQuery) (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) :
    DisputeTree CertifiedStep :=
  match eatenWith with
  | .nonKosherIssur _ =>
    letI : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
    letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
    .leaf (mkNatBarNatCertifiedStep (deriveCookAndEat u isCharif eatenWith query cookedWithCompanion vols).2)
  | .pareve | .meat | .dairy =>
    match u.absorbed with
    | .pareve =>
      letI : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
      letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
      .leaf (mkNatBarNatCertifiedStep (deriveCookAndEat u isCharif eatenWith query cookedWithCompanion vols).2)
    | .nonKosherIssur _ =>
      if (Siman95.Seif01.seif_95_1_dirtyPotResidue u eatenWith cookedWithCompanion vols).isNone &&
         !u.benYomo && isCharif then do
        let rej ← DisputeTree.ask Siman96.disputeCharifRejuvenatesEinoBenYomo
        letI : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
        letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨rej⟩
        pure (mkNatBarNatCertifiedStep (deriveCookAndEat u isCharif eatenWith query cookedWithCompanion vols).2)
      else
        letI : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
        letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
        .leaf (mkNatBarNatCertifiedStep (deriveCookAndEat u isCharif eatenWith query cookedWithCompanion vols).2)
    | .meat | .dairy =>
      if u.absorbed.conflictsBasarBeChalav eatenWith &&
         (Siman95.Seif01.seif_95_1_dirtyPotResidue u eatenWith cookedWithCompanion vols).isNone then
        if !u.benYomo && isCharif then do
          let rej ← DisputeTree.ask Siman96.disputeCharifRejuvenatesEinoBenYomo
          letI : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
          letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨rej⟩
          pure (mkNatBarNatCertifiedStep (deriveCookAndEat u isCharif eatenWith query cookedWithCompanion vols).2)
        else if u.benYomo &&
                ((!isCharif && (query == .cookLchatchilaInPot || query == .eatAlreadyCookedFood .lchatchila)) ||
                 (isCharif && query == .eatAlreadyCookedFood .lchatchila &&
                  hasSixtyFold vols.foodVol ((if u.hasActualResidueBein then vols.residueVol else 0) + vols.absorbedPotVol))) then do
          let perm ← DisputeTree.ask Siman95.disputeNatBarNatLchatchila
          letI : Siman95.NatBarNatLchatchilaRule := ⟨perm⟩
          letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
          pure (mkNatBarNatCertifiedStep (deriveCookAndEat u isCharif eatenWith query cookedWithCompanion vols).2)
        else
          letI : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
          letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
          .leaf (mkNatBarNatCertifiedStep (deriveCookAndEat u isCharif eatenWith query cookedWithCompanion vols).2)
      else
        letI : Siman95.NatBarNatLchatchilaRule := ⟨true⟩
        letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
        .leaf (mkNatBarNatCertifiedStep (deriveCookAndEat u isCharif eatenWith query cookedWithCompanion vols).2)

private theorem ite_tree_floor_eq (c : Bool) (t1 t2 : DisputeTree CertifiedStep)
    (u1 u2 : DisputeTree ScopedVerdict) (v : String → Bool)
    (h1 : (t1.eval v).verdict.floorRuling = (u1.eval v).floorRuling)
    (h2 : (t2.eval v).verdict.floorRuling = (u2.eval v).floorRuling) :
    ((if c then t1 else t2).eval v).verdict.floorRuling = ((if c then u1 else u2).eval v).floorRuling := by
  cases c <;> simp [h1, h2]

/-- **Certified Trace-Equivalence Theorem (`UtensilTransfer`):**
Evaluating `deriveNatBarNatStepTree` under ANY valuation `v` agrees identically on
`floorRuling` with `evalCookAndEat` under `v`! -/
theorem deriveNatBarNatStepTree_eval_floorRuling
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (query : UtensilQuery) (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {})
    (v : String → Bool) :
    ((deriveNatBarNatStepTree u isCharif eatenWith query cookedWithCompanion vols).eval v).verdict.floorRuling =
      (letI : Siman95.NatBarNatLchatchilaRule := ⟨v Siman95.disputeNatBarNatLchatchila.id⟩
       letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨v Siman96.disputeCharifRejuvenatesEinoBenYomo.id⟩
       (evalCookAndEat u isCharif eatenWith query cookedWithCompanion vols).floorRuling) := by
  have h_tree := evalEatCookedPareveWithTree_eval u isCharif eatenWith query cookedWithCompanion vols v
  change _ = (letI : Siman95.NatBarNatLchatchilaRule := ⟨v Siman95.disputeNatBarNatLchatchila.id⟩
              letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨v Siman96.disputeCharifRejuvenatesEinoBenYomo.id⟩
              (evalEatCookedPareveWith u isCharif eatenWith query cookedWithCompanion vols).floorRuling)
  rw [← h_tree]
  unfold deriveNatBarNatStepTree evalEatCookedPareveWithTree
  cases eatenWith with
  | nonKosherIssur _ =>
    simp only [DisputeTree.eval_leaf, mkNatBarNatCertifiedStep]
    exact @deriveCookAndEat_eq_eval ⟨true⟩ ⟨false⟩ u isCharif _ query cookedWithCompanion vols
  | pareve | meat | dairy =>
    cases u.absorbed with
    | pareve =>
      simp only [DisputeTree.eval_leaf, mkNatBarNatCertifiedStep]
      exact @deriveCookAndEat_eq_eval ⟨true⟩ ⟨false⟩ u isCharif _ query cookedWithCompanion vols
    | nonKosherIssur _ =>
      refine ite_tree_floor_eq _ _ _ _ _ v ?_ ?_
      · simp only [Bind.bind, Pure.pure, DisputeTree.eval_bind,
                   DisputeTree.eval_leaf, mkNatBarNatCertifiedStep]
        exact @deriveCookAndEat_eq_eval ⟨true⟩ ⟨(DisputeTree.ask Siman96.disputeCharifRejuvenatesEinoBenYomo).eval v⟩ u isCharif _ query cookedWithCompanion vols
      · simp only [DisputeTree.eval_leaf, mkNatBarNatCertifiedStep]
        exact @deriveCookAndEat_eq_eval ⟨true⟩ ⟨false⟩ u isCharif _ query cookedWithCompanion vols
    | meat | dairy =>
      refine ite_tree_floor_eq _ _ _ _ _ v ?_ ?_
      · refine ite_tree_floor_eq _ _ _ _ _ v ?_ ?_
        · simp only [Bind.bind, Pure.pure, DisputeTree.eval_bind,
                     DisputeTree.eval_leaf, mkNatBarNatCertifiedStep]
          exact @deriveCookAndEat_eq_eval ⟨true⟩ ⟨(DisputeTree.ask Siman96.disputeCharifRejuvenatesEinoBenYomo).eval v⟩ u isCharif _ query cookedWithCompanion vols
        · refine ite_tree_floor_eq _ _ _ _ _ v ?_ ?_
          · simp only [Bind.bind, Pure.pure, DisputeTree.eval_bind,
                       DisputeTree.eval_leaf, mkNatBarNatCertifiedStep]
            exact @deriveCookAndEat_eq_eval ⟨(DisputeTree.ask Siman95.disputeNatBarNatLchatchila).eval v⟩ ⟨false⟩ u isCharif _ query cookedWithCompanion vols
          · simp only [DisputeTree.eval_leaf, mkNatBarNatCertifiedStep]
            exact @deriveCookAndEat_eq_eval ⟨true⟩ ⟨false⟩ u isCharif _ query cookedWithCompanion vols
      · simp only [DisputeTree.eval_leaf, mkNatBarNatCertifiedStep]
        exact @deriveCookAndEat_eq_eval ⟨true⟩ ⟨false⟩ u isCharif _ query cookedWithCompanion vols

/-- **4-Part `PsakReceipt` Entrypoint (*Nat bar Nat*, *Davar Charif* & *Eino Ben Yomo*, SA YD 95–96, 103).** -/
def evalNatBarNatReceipt
    (title : String) (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (query : UtensilQuery) (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) : PsakReceipt :=
  composeCompoundReceipt
    title
    (natBarNatScenarioFacts u isCharif eatenWith query cookedWithCompanion vols)
    [deriveNatBarNatStepTree u isCharif eatenWith query cookedWithCompanion vols]
    natBarNatCheckedDomains
    natBarNatUncheckedDomains
    natBarNatAssumedMetzius

end HalachaLib.Pipelines.UtensilTransfer
