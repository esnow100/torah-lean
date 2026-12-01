import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.YorehDeah.NatBarNat` — Multi-Hop Utensil Flavor Transfer (SA YD 95–96, 103)

Models utensil-mediated flavor absorption (*Bliyos*) and multi-hop flavor transfer
(*Nosen Ta'am Bar Nosen Ta'am — Nat bar Nat*) across kitchen utensils:
1. **Utensil State (`Utensil`)**:
   - `absorption : FlavorStatus` (`pareve | meat | dairy | nonKosherIssur`)
   - `benYomo : Bool` (used hot within 24 hours vs. *Eino Ben Yomo* = *Nat Lifgam*, YD 103:5)
   - `hasActualResidueBein : Bool` (dirty pot with tangible residue vs. clean pot)
2. **Cooking Transition (`cookPareveInUtensil`)**:
   Transforms a pareve food (`isCharif : Bool` — sharp/pungent like onion/garlic, YD 96)
   cooked in a utensil into a `CookedFoodFlavor` carrying its exact transfer degree
   (`direct` vs. `secondDegreeNatBarNat` vs. `lifgamStale`).
3. **Atomic *Machlokes* Typeclasses**:
   - [`NatBarNatLchatchilaRule`] (SA YD 95:1–2 Mechaber vs. Rema):
     - **Mechaber (`true`)**: *Nat bar Nat d'Heteira* is permitted to eat with the opposite
       type (e.g., dairy-pot pareve fish with meat) even *l'chatchila*!
     - **Rema (`false`)**: Forbidden *l'chatchila*, permitted *b'dieved*!
   - [`CharifRejuvenatesEinoBenYomoRule`] (YD 96 / 103:6):
     - **Rema (`true`)**: Sharp food (*Davar Charif*) rejuvenates even an *Eino Ben Yomo*
       utensil's stale flavor (*achulei m'chalyah l'shvach*).
     - **Mechaber / Lenient (`false`)**: *Eino Ben Yomo* remains *Nat Lifgam* even with *Charif*
       (except where *duchka d'sakina* applies).
4. **Proved Universal Theorems**:
   - [`nat_bar_nat_dissura_always_assur_kuli_alma`]: *Nat bar Nat d'Issura* (clean `benYomo`
     non-kosher pot) is ALWAYS `ASSUR (D'Oraisa)` *L'Kuli Alma* (YD 95:1).
   - [`charif_in_ben_yomo_breaks_nat_bar_nat_kuli_alma`]: cooking a sharp food (*charif*)
     in a `benYomo` dairy pot and eating with meat is ALWAYS forbidden *L'Kuli Alma* (YD 96).
   - [`nat_bar_nat_dheteira_bdieved_kuli_alma_mutar`]: non-charif pareve cooked in a clean
     `benYomo` dairy pot and already mixed with meat (*b'dieved*) is `MUTAR` *L'Kuli Alma*!
   - [`nat_bar_nat_lchatchila_exact_split`]: *l'chatchila*, Mechaber permits while Rema forbids!
-/

namespace HalachaLib.YorehDeah.NatBarNat

open HalachaLib

/-! ## 1. Flavor Ontology & Utensil State -/

/-- The halachic flavor category absorbed inside a utensil or carried by a food. -/
inductive FlavorKind where
  | pareve
  | meat
  | dairy
  | nonKosherIssur (issur : IssurId)
  deriving DecidableEq, Repr

/-- Whether two `FlavorKind`s conflict as *Basar B'Chalav* (`meat` vs. `dairy`). -/
def FlavorKind.conflictsBasarBeChalav : FlavorKind → FlavorKind → Bool
  | .meat, .dairy => true
  | .dairy, .meat => true
  | _, _          => false

/-- A cooking utensil (*Kli*) with its absorbed *bliyos* state. -/
structure Utensil where
  absorbed : FlavorKind
  benYomo : Bool                -- used hot within 24 hours (`true`) vs. >24h (`false` = *Eino Ben Yomo*)
  hasActualResidueBein : Bool   -- `true` if visibly dirty (*b'ein*), `false` if clean
  deriving DecidableEq, Repr

/-- Effective flavor state acquired by a pareve food after being cooked hot in a `Utensil`. -/
inductive TransferredFlavor where
  | none                                         -- completely pareve
  | directResidue (kind : FlavorKind)            -- actual *b'ein* residue (NOT Nat bar Nat!)
  | fullDegreeFromCharif (kind : FlavorKind)     -- YD 96: *charif* upgrades transfer to full taste
  | secondDegreeNatBarNat (kind : FlavorKind)    -- YD 95: clean *benYomo* pot → pareve food (*Nat bar Nat*)
  | lifgamStale (kind : FlavorKind)              -- YD 103:5: *Eino Ben Yomo* (*Nat Lifgam*)
  deriving DecidableEq, Repr

/-! ## 2. Atomic *Machlokes* Typeclasses & Dispute Metadata -/

/-- Dispute F (SA YD 95:1–2 Mechaber vs. Rema): Is *Nat bar Nat d'Heteira*
permitted *l'chatchila* to eat with the opposite food type (e.g., pareve fish
cooked in a clean `benYomo` dairy pot eaten with meat)?
- `true`  (Mechaber / Sefard): Permitted even *l'chatchila*!
- `false` (Rema / Ashkenaz): Forbidden *l'chatchila*, permitted *b'dieved*. -/
class NatBarNatLchatchilaRule where
  permitsLchatchila : Bool

/-- Dispute G (SA YD 96 & 103:6): Does a sharp/pungent food (*Davar Charif*,
e.g., onion, garlic, lemon) rejuvenate the stale absorbed taste of an
*Eino Ben Yomo* (>24h) utensil back to full favorable taste (*l'shvach*)?
- `true`  (Rema / Ashkenaz): Yes — *achulei m'chalyah l'shvach*!
- `false` (Mechaber / Sefard): No — *Eino Ben Yomo* remains *Nat Lifgam*. -/
class CharifRejuvenatesEinoBenYomoRule where
  rejuvenatesStaleTaste : Bool

def disputeNatBarNatLchatchila : DisputeMeta :=
  { id           := "YD95:2.natBarNatLchatchila"
    title        := "Nat bar Nat d'Heteira L'Chatchila (Clean Ben Yomo Pot)"
    source       := "SA & Rema YD 95:1–2"
    trueLabel    := "Permitted even l'chatchila to eat with the opposite food type"
    trueAnchors  := ["Mechaber (SA 95:1–2)", "Rambam/Rashba", "Sefard practice"]
    falseLabel   := "Forbidden l'chatchila (permitted b'dieved if already mixed)"
    falseAnchors := ["Rema (YD 95:2)", "Tosafos/Rosh", "Ashkenaz practice"] }

def disputeCharifEinoBenYomo : DisputeMeta :=
  { id           := "YD96.charifRejuvenatesEinoBenYomo"
    title        := "Davar Charif Cooked in an Eino Ben Yomo Utensil"
    source       := "SA & Rema YD 96 / 103:6"
    trueLabel    := "Charif rejuvenates stale bliyos back to favorable taste (l'shvach)"
    trueAnchors  := ["Rema (YD 96 & 103:6)", "Ashkenaz practice"]
    falseLabel   := "Eino Ben Yomo remains Nat Lifgam even with Charif"
    falseAnchors := ["Mechaber (SA 96 & 103:6)", "Sefard practice"] }

/-- Bundled configuration for the two Nat-bar-Nat / Charif disputes. -/
structure ShitaNatBarNat where
  natBarNatLchatchila : NatBarNatLchatchilaRule
  charifEinoBenYomo   : CharifRejuvenatesEinoBenYomoRule

/-! ## 3. Multi-Hop Cooking Transition & Consumption Evaluator -/

/-- Step 1 of the kitchen pipeline: Compute the `TransferredFlavor` absorbed by a
pareve food (`isCharif`) when cooked hot inside `pot : Utensil`. -/
def cookPareveInUtensil
    [charifRule : CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil)
    (isCharif : Bool) : TransferredFlavor :=
  match pot.absorbed with
  | .pareve => .none
  | kind =>
    if pot.hasActualResidueBein then
      .directResidue kind
    else if pot.benYomo then
      if isCharif then .fullDegreeFromCharif kind
      else .secondDegreeNatBarNat kind
    else
      -- Eino Ben Yomo (>24 hours since last hot use)
      if isCharif && charifRule.rejuvenatesStaleTaste then
        .fullDegreeFromCharif kind
      else
        .lifgamStale kind

/-- Step 2 of the kitchen pipeline: Evaluate consuming that cooked pareve food
alongside (`cookedWithCompanion = false`) or cooked together with
(`cookedWithCompanion = true`) a `companion : FlavorKind` in context
`ctx : RulingContext` (`lchatchila | bdieved`).

Safety & Halachic Fidelity Guarantees:
1. If `companion = .nonKosherIssur iss`, eating it is ALWAYS `ASSUR (D'Oraisa)`
   regardless of the pot (prevents single-module permissiveness leaks!).
2. Eating meat+dairy together WITHOUT cooking (`cookedWithCompanion = false`)
   is at most `ASSUR (D'Rabbanan)` (SA YD 87:1), even for `.directResidue` or
   `.fullDegreeFromCharif`.
3. Cooking together (`cookedWithCompanion = true`) elevates full meat/dairy
   residue or *benYomo* *charif* conflicts to `ASSUR (D'Oraisa)`. -/
def evalEatCookedPareveWith
    [natRule : NatBarNatLchatchilaRule]
    [charifRule : CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (ctx : RulingContext)
    (cookedWithCompanion : Bool := false) : ScopedVerdict :=
  match companion with
  | .nonKosherIssur iss =>
    .applies iss .doraisa
      ⟨"Vayikra 11 / SA YD 79", "Consuming food alongside or cooked with a non-kosher companion is Assur D'Oraisa"⟩
  | .pareve | .meat | .dairy =>
    let flavor := cookPareveInUtensil pot isCharif
    match flavor with
    | .none =>
      .notApplicable .basarBeChalav
        ⟨"SA YD 95", "Cooked in a pareve utensil; food remains completely pareve"⟩
    | .directResidue (.nonKosherIssur iss) =>
      .applies iss .doraisa
        ⟨"SA YD 95:1 / 98", "Utensil had actual non-kosher residue (b'ein) -> Assur D'Oraisa"⟩
    | .directResidue .pareve =>
      .notApplicable .basarBeChalav
        ⟨"SA YD 95", "Pareve residue has no Basar B'Chalav conflict"⟩
    | .directResidue .meat | .directResidue .dairy =>
      let kind := match flavor with | .directResidue k => k | _ => .pareve
      if kind.conflictsBasarBeChalav companion then
        let tier : NormTier := if cookedWithCompanion then .doraisa else .derabanan
        .applies .basarBeChalav tier
          ⟨if cookedWithCompanion then "SA YD 95:1 & 87:1" else "SA YD 95:1 & 87:1 (Cold Eating)",
           if cookedWithCompanion then
             "Utensil had actual meat/dairy residue (b'ein) cooked with opposite food -> Assur D'Oraisa"
           else
             "Utensil had actual meat/dairy residue (b'ein) eaten cold with opposite food -> Assur D'Rabbanan"⟩
      else
        .notApplicable .basarBeChalav
          ⟨"SA YD 95", "Absorbed residue does not conflict with companion food"⟩
    | .fullDegreeFromCharif (.nonKosherIssur iss) =>
      .applies iss .doraisa
        ⟨"SA YD 96 / 103:6", "Sharp food (Davar Charif) absorbed full non-kosher flavor -> Assur D'Oraisa"⟩
    | .fullDegreeFromCharif .pareve =>
      .notApplicable .basarBeChalav
        ⟨"SA YD 96", "Pareve charif food has no Basar B'Chalav conflict"⟩
    | .fullDegreeFromCharif .meat | .fullDegreeFromCharif .dairy =>
      let kind := match flavor with | .fullDegreeFromCharif k => k | _ => .pareve
      if kind.conflictsBasarBeChalav companion then
        let tier : NormTier := if pot.benYomo && cookedWithCompanion then .doraisa else .derabanan
        .applies .basarBeChalav tier
          ⟨if pot.benYomo then "Rema YD 95:2 / YD 96:4" else "Rema YD 96 / 103:6",
           if pot.benYomo then
             if cookedWithCompanion then
               "Davar Charif cooked in a Ben Yomo pot acquires full meat/dairy status; cooking with opposite food -> Assur D'Oraisa"
             else
               "Davar Charif cooked in a Ben Yomo pot acquires full meat/dairy status (no Nat bar Nat leniency); eating with opposite food -> Assur D'Rabbanan"
           else
             "Davar Charif rejuvenates Eino Ben Yomo bliyos back to favorable taste (achulei m'chalyah l'shvach)"⟩
      else
        .notApplicable .basarBeChalav
          ⟨"SA YD 96", "Charif absorbed taste does not conflict with companion food"⟩
    | .secondDegreeNatBarNat (.nonKosherIssur iss) =>
      .applies iss .doraisa
        ⟨"SA YD 95:1", "Nat bar Nat d'Issura (clean Ben Yomo non-kosher pot) is forbidden D'Oraisa — leniency applies only to d'Heteira (assuming < 60x)"⟩
    | .secondDegreeNatBarNat .pareve =>
      .notApplicable .basarBeChalav
        ⟨"SA YD 95", "No meat/dairy conflict with companion food"⟩
    | .secondDegreeNatBarNat .meat | .secondDegreeNatBarNat .dairy =>
      let kind := match flavor with | .secondDegreeNatBarNat k => k | _ => .pareve
      if kind.conflictsBasarBeChalav companion then
        match ctx with
        | .bdieved =>
          .notApplicable .basarBeChalav
            ⟨"SA & Rema YD 95:2", "Nat bar Nat d'Heteira is permitted b'dieved L'Kuli Alma"⟩
        | .lchatchila =>
          if natRule.permitsLchatchila then
            .notApplicable .basarBeChalav
              ⟨"SA YD 95:1–2 (Mechaber)", "Nat bar Nat d'Heteira is permitted even l'chatchila to eat with the opposite food type"⟩
          else
            .applies .basarBeChalav .derabanan
              ⟨"Rema YD 95:2", "Ashkenaz practice forbids eating Nat bar Nat d'Heteira with the opposite type l'chatchila (permitted b'dieved)"⟩
      else
        .notApplicable .basarBeChalav
          ⟨"SA YD 95", "No meat/dairy conflict with companion food"⟩
    | .lifgamStale (.nonKosherIssur iss) =>
      match ctx with
      | .bdieved =>
        .notApplicable iss
          ⟨"SA YD 103:5", "Eino Ben Yomo non-kosher pot imparts stale flavor (Nat Lifgam) -> permitted b'dieved"⟩
      | .lchatchila =>
        .applies iss .derabanan
          ⟨"SA YD 103:5 / 93:1", "Cooking l'chatchila in an Eino Ben Yomo non-kosher pot is forbidden D'Rabbanan (gezeirah atu Ben Yomo)"⟩
    | .lifgamStale .pareve =>
      .notApplicable .basarBeChalav
        ⟨"SA YD 95:2", "No meat/dairy conflict with companion food"⟩
    | .lifgamStale .meat | .lifgamStale .dairy =>
      let kind := match flavor with | .lifgamStale k => k | _ => .pareve
      if kind.conflictsBasarBeChalav companion then
        .notApplicable .basarBeChalav
          ⟨"SA YD 95:2 & 103:5", "Clean Eino Ben Yomo meat/dairy pot imparts stale taste (Nat Lifgam) -> pareve food may be eaten with opposite type"⟩
      else
        .notApplicable .basarBeChalav
          ⟨"SA YD 95:2", "No meat/dairy conflict with companion food"⟩

/-- Map a `ShitaNatBarNat` bundle to a dispute valuation `String → Bool`. -/
def ShitaNatBarNat.toValuation (s : ShitaNatBarNat) (id : String) : Bool :=
  if id == disputeNatBarNatLchatchila.id then s.natBarNatLchatchila.permitsLchatchila
  else if id == disputeCharifEinoBenYomo.id then s.charifEinoBenYomo.rejuvenatesStaleTaste
  else false

/-- Trace-guided `DisputeTree` evaluator for the multi-hop utensil pipeline.
Uses exhaustive matching over `FlavorKind` and queries ONLY the single dispute
axis actually reached by control flow (0 disputes on settled paths, at most 1
dispute on contested paths — zero `allCfgs` enumeration!). -/
def evalEatCookedPareveWithTree
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (ctx : RulingContext)
    (cookedWithCompanion : Bool := false) : DisputeTree ScopedVerdict :=
  match companion with
  | .nonKosherIssur _ =>
    .leaf (letI : NatBarNatLchatchilaRule := ⟨true⟩
           letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
           evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion)
  | .pareve | .meat | .dairy =>
    match pot.absorbed with
    | .pareve =>
      .leaf (letI : NatBarNatLchatchilaRule := ⟨true⟩
             letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
             evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion)
    | .nonKosherIssur _ =>
      if !pot.hasActualResidueBein && !pot.benYomo && isCharif then do
        let rej ← DisputeTree.ask disputeCharifEinoBenYomo
        letI : NatBarNatLchatchilaRule := ⟨true⟩
        letI : CharifRejuvenatesEinoBenYomoRule := ⟨rej⟩
        pure (evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion)
      else
        .leaf (letI : NatBarNatLchatchilaRule := ⟨true⟩
               letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
               evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion)
    | .meat | .dairy =>
      if !pot.hasActualResidueBein && !pot.benYomo && isCharif then do
        let rej ← DisputeTree.ask disputeCharifEinoBenYomo
        letI : NatBarNatLchatchilaRule := ⟨true⟩
        letI : CharifRejuvenatesEinoBenYomoRule := ⟨rej⟩
        pure (evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion)
      else if !pot.hasActualResidueBein && pot.benYomo && !isCharif &&
              pot.absorbed.conflictsBasarBeChalav companion && ctx == .lchatchila then do
        let perm ← DisputeTree.ask disputeNatBarNatLchatchila
        letI : NatBarNatLchatchilaRule := ⟨perm⟩
        letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
        pure (evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion)
      else
        .leaf (letI : NatBarNatLchatchilaRule := ⟨true⟩
               letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
               evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion)

/-- **Exact Trace Equivalence Theorem (`NatBarNat`):**
Evaluating `evalEatCookedPareveWithTree` under ANY valuation `v` yields the
exact same `ScopedVerdict` as `evalEatCookedPareveWith` under those two rules. -/
theorem evalEatCookedPareveWithTree_eval
    (pot : Utensil) (isCharif : Bool) (companion : FlavorKind)
    (ctx : RulingContext) (cookedWithCompanion : Bool)
    (v : String → Bool) :
    (evalEatCookedPareveWithTree pot isCharif companion ctx cookedWithCompanion).eval v =
      (letI : NatBarNatLchatchilaRule := ⟨v disputeNatBarNatLchatchila.id⟩
       letI : CharifRejuvenatesEinoBenYomoRule := ⟨v disputeCharifEinoBenYomo.id⟩
       evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion) := by
  rcases pot with ⟨abs, byo, dirty⟩
  cases companion with
  | nonKosherIssur iss =>
    simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith]
  | pareve | meat | dairy =>
    cases abs with
    | pareve =>
      simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, cookPareveInUtensil]
    | nonKosherIssur iss =>
      cases dirty <;> cases byo <;> cases isCharif <;> cases ctx <;>
        cases h_cr : v disputeCharifEinoBenYomo.id <;>
        simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, cookPareveInUtensil,
              Bind.bind, Pure.pure, h_cr]
    | meat | dairy =>
      cases dirty <;> cases byo <;> cases isCharif <;> cases ctx <;>
        cases h_cr : v disputeCharifEinoBenYomo.id <;>
        cases h_nr : v disputeNatBarNatLchatchila.id <;>
        simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, cookPareveInUtensil,
              FlavorKind.conflictsBasarBeChalav, Bind.bind, Pure.pure, h_cr, h_nr]

/-- Primary dispute-driven `HalachicResolution` for the multi-hop utensil pipeline
(trace-guided via `DisputeTree`: zero `allCfgs` enumeration!). -/
def evalNatBarNatResolution
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (ctx : RulingContext)
    (cookedWithCompanion : Bool := false) : HalachicResolution :=
  (combineVerdictTrees
    [evalEatCookedPareveWithTree pot isCharif companion ctx cookedWithCompanion]).toResolution

/-- **Universal *L'Kuli Alma* Outcome Theorem (`NatBarNat`):**
Whenever `evalNatBarNatResolution` is *L'Kuli Alma*, BOTH `ruling` and
`posekBoundaries` are mathematically guaranteed identical across EVERY
`s1, s2 : ShitaNatBarNat`! -/
theorem evalNatBarNatResolution_kuliAlma_universal_outcome
    (pot : Utensil) (isCharif : Bool) (companion : FlavorKind)
    (ctx : RulingContext) (cookedWithCompanion : Bool)
    (h_kuli : (evalNatBarNatResolution pot isCharif companion ctx cookedWithCompanion).isKuliAlma = true)
    (s1 s2 : ShitaNatBarNat) :
    (letI := s1.natBarNatLchatchila; letI := s1.charifEinoBenYomo
     combineVerdicts [evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion]).outcomeKey =
    (letI := s2.natBarNatLchatchila; letI := s2.charifEinoBenYomo
     combineVerdicts [evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion]).outcomeKey := by
  have h1 := combineVerdictTrees_eval_outcomeKey s1.toValuation
    [evalEatCookedPareveWithTree pot isCharif companion ctx cookedWithCompanion]
  have h2 := combineVerdictTrees_eval_outcomeKey s2.toValuation
    [evalEatCookedPareveWithTree pot isCharif companion ctx cookedWithCompanion]
  have hu := DisputeTree.toResolution_kuliAlma_universal_outcome
    (combineVerdictTrees [evalEatCookedPareveWithTree pot isCharif companion ctx cookedWithCompanion])
    h_kuli s1.toValuation s2.toValuation
  simp only [List.map_cons, List.map_nil, evalEatCookedPareveWithTree_eval] at h1 h2
  have hv1a : s1.toValuation disputeNatBarNatLchatchila.id = s1.natBarNatLchatchila.permitsLchatchila := by
    simp [ShitaNatBarNat.toValuation]
  have hv1b : s1.toValuation disputeCharifEinoBenYomo.id = s1.charifEinoBenYomo.rejuvenatesStaleTaste := by
    simp [ShitaNatBarNat.toValuation, disputeNatBarNatLchatchila, disputeCharifEinoBenYomo]
  have hv2a : s2.toValuation disputeNatBarNatLchatchila.id = s2.natBarNatLchatchila.permitsLchatchila := by
    simp [ShitaNatBarNat.toValuation]
  have hv2b : s2.toValuation disputeCharifEinoBenYomo.id = s2.charifEinoBenYomo.rejuvenatesStaleTaste := by
    simp [ShitaNatBarNat.toValuation, disputeNatBarNatLchatchila, disputeCharifEinoBenYomo]
  rw [hv1a, hv1b] at h1
  rw [hv2a, hv2b] at h2
  rw [← h1, ← h2]
  exact hu

/-! ## 4. Proved Universal, Monotonicity, Tier-Ceiling & *Machlokes* Theorems -/

/-- **Adversarial Safety Invariant:** Eating ANY food alongside or cooked with a
non-kosher companion (`companion = .nonKosherIssur iss`) ALWAYS evaluates to
`ASSUR (D'Oraisa)` — regardless of pot cleanliness, `benYomo`, `isCharif`, or *shita*! -/
theorem non_kosher_companion_always_assur
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (isCharif : Bool) (iss : IssurId) (ctx : RulingContext)
    (cookedWithCompanion : Bool) :
    (evalEatCookedPareveWith pot isCharif (.nonKosherIssur iss) ctx cookedWithCompanion).floorRuling =
      .assur .doraisa := by
  rfl

/-- **Tier-Ceiling Invariant (SA YD 87:1):**
When BOTH the pot and the companion are kosher (`pareve | meat | dairy`) and
they are NOT cooked together (`cookedWithCompanion = false`), `evalEatCookedPareveWith`
NEVER returns `.assur .doraisa`! -/
theorem uncooked_meat_dairy_companion_never_doraisa
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (isCharif : Bool) (companion : FlavorKind) (ctx : RulingContext)
    (h_pot_kosher : ∀ iss, pot.absorbed ≠ .nonKosherIssur iss)
    (h_comp_kosher : ∀ iss, companion ≠ .nonKosherIssur iss) :
    (evalEatCookedPareveWith pot isCharif companion ctx false).floorRuling ≠
      .assur .doraisa := by
  rcases pot with ⟨abs, byo, dirty⟩
  cases abs with
  | nonKosherIssur iss => exact False.elim (h_pot_kosher iss rfl)
  | pareve | meat | dairy =>
    cases companion with
    | nonKosherIssur iss => exact False.elim (h_comp_kosher iss rfl)
    | pareve | meat | dairy =>
      cases byo <;> cases dirty <;> cases isCharif <;> cases ctx <;>
        cases h_nr : ‹NatBarNatLchatchilaRule›.permitsLchatchila <;>
        cases h_cr : ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste <;>
        simp [evalEatCookedPareveWith, cookPareveInUtensil, FlavorKind.conflictsBasarBeChalav,
              ScopedVerdict.floorRuling, h_nr, h_cr]

/-- **Systemic No-Downgrade Invariant (*Davar Charif*):**
Making a food pungent/sharp (`isCharif := true`) can NEVER weaken the ruling severity. -/
theorem charif_never_weakens_ruling
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (companion : FlavorKind) (ctx : RulingContext) (cooked : Bool) :
    (evalEatCookedPareveWith pot false companion ctx cooked).floorRuling.severity ≤
    (evalEatCookedPareveWith pot true companion ctx cooked).floorRuling.severity := by
  cases companion with
  | nonKosherIssur _ => exact Nat.le_refl _
  | pareve | meat | dairy =>
    rcases pot with ⟨abs, byo, dirty⟩
    cases abs with
    | pareve => exact Nat.le_refl _
    | nonKosherIssur _ =>
      cases dirty
      · cases byo
        · cases ctx <;> cases h_cr : ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste <;>
            simp [evalEatCookedPareveWith, cookPareveInUtensil, ScopedVerdict.floorRuling,
                  Ruling.severity, h_cr]
        · simp [evalEatCookedPareveWith, cookPareveInUtensil, ScopedVerdict.floorRuling, Ruling.severity]
      · exact Nat.le_refl _
    | meat | dairy =>
      cases dirty
      · cases byo
        · cases h_cr : ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste <;>
            simp [evalEatCookedPareveWith, cookPareveInUtensil, FlavorKind.conflictsBasarBeChalav,
                  ScopedVerdict.floorRuling, Ruling.severity, h_cr]
        · cases ctx <;> cases cooked <;> cases h_nr : ‹NatBarNatLchatchilaRule›.permitsLchatchila <;>
            simp [evalEatCookedPareveWith, cookPareveInUtensil, FlavorKind.conflictsBasarBeChalav,
                  ScopedVerdict.floorRuling, Ruling.severity, h_nr]
      · exact Nat.le_refl _

/-- **Systemic No-Downgrade Invariant (Dirty Pot *B'Ein*):**
Having actual residue in the pot (`hasActualResidueBein := true`) can NEVER weaken
the ruling severity. -/
theorem dirty_pot_never_weakens_ruling
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (abs : FlavorKind) (byo isCharif : Bool) (companion : FlavorKind)
    (ctx : RulingContext) (cooked : Bool) :
    (evalEatCookedPareveWith ⟨abs, byo, false⟩ isCharif companion ctx cooked).floorRuling.severity ≤
    (evalEatCookedPareveWith ⟨abs, byo, true⟩ isCharif companion ctx cooked).floorRuling.severity := by
  cases companion with
  | nonKosherIssur _ => exact Nat.le_refl _
  | pareve | meat | dairy =>
    cases abs with
    | pareve => exact Nat.le_refl _
    | nonKosherIssur _ =>
      cases byo
      · cases isCharif <;> cases ctx <;>
          cases h_cr : ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste <;>
          simp [evalEatCookedPareveWith, cookPareveInUtensil, ScopedVerdict.floorRuling,
                Ruling.severity, h_cr]
      · cases isCharif <;>
          simp [evalEatCookedPareveWith, cookPareveInUtensil, ScopedVerdict.floorRuling, Ruling.severity]
    | meat | dairy =>
      cases byo <;> cases isCharif <;> cases ctx <;> cases cooked <;>
        cases h_nr : ‹NatBarNatLchatchilaRule›.permitsLchatchila <;>
        cases h_cr : ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste <;>
        simp [evalEatCookedPareveWith, cookPareveInUtensil, FlavorKind.conflictsBasarBeChalav,
              ScopedVerdict.floorRuling, Ruling.severity, h_nr, h_cr]

/-- **Theorem 1 (*Nat bar Nat d'Issura* is ALWAYS *Assur D'Oraisa L'Kuli Alma*, YD 95:1):**
Cooking ANY pareve food in a clean `benYomo` non-kosher (*treif*) pot produces
forbidden food *D'Oraisa* — regardless of Mechaber vs. Rema, `isCharif`,
`companion`, or `lchatchila`/`bdieved`! -/
theorem nat_bar_nat_dissura_always_assur_kuli_alma
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (iss : IssurId) (dirty isCharif : Bool) (companion : FlavorKind)
    (ctx : RulingContext) (cooked : Bool) :
    (evalEatCookedPareveWith ⟨.nonKosherIssur iss, true, dirty⟩ isCharif companion ctx cooked).floorRuling =
      .assur .doraisa := by
  cases companion <;> cases dirty <;> cases isCharif <;>
    simp [evalEatCookedPareveWith, cookPareveInUtensil, ScopedVerdict.floorRuling]

/-- **Theorem 2 (*Davar Charif* Breaks *Nat bar Nat* *L'Kuli Alma*, Rema YD 95:2 / YD 96:4):**
Cooking a sharp food (`isCharif = true`, e.g., onions) in a `benYomo` dairy pot
and consuming it with meat is ALWAYS forbidden *L'Kuli Alma* — even under
Mechaber's *Nat bar Nat* rule and even *b'dieved*:
- eaten alongside cold (`cookedWithCompanion = false`) → `ASSUR (D'Rabbanan)` (SA YD 87:1),
- cooked together with meat (`cookedWithCompanion = true`) → `ASSUR (D'Oraisa)`. -/
theorem charif_in_ben_yomo_breaks_nat_bar_nat_kuli_alma
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (dirty : Bool) (ctx : RulingContext) :
    (evalEatCookedPareveWith ⟨.dairy, true, dirty⟩ true .meat ctx false).floorRuling =
      .assur .derabanan ∧
    (evalEatCookedPareveWith ⟨.dairy, true, dirty⟩ true .meat ctx true).floorRuling =
      .assur .doraisa := by
  cases dirty <;>
    simp [evalEatCookedPareveWith, cookPareveInUtensil, FlavorKind.conflictsBasarBeChalav,
          ScopedVerdict.floorRuling]

/-- **Theorem 3 (*Nat bar Nat d'Heteira B'Dieved* is *Mutar L'Kuli Alma*, YD 95:2):**
Non-charif pareve food cooked in a clean `benYomo` dairy pot and already mixed
with meat (*b'dieved*) is `MUTAR` for EVERY *Posek*! -/
theorem nat_bar_nat_dheteira_bdieved_kuli_alma_mutar
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule] :
    (evalEatCookedPareveWith ⟨.dairy, true, false⟩ false .meat .bdieved).floorRuling = .mutar ∧
    (evalNatBarNatResolution ⟨.dairy, true, false⟩ false .meat .bdieved).isKuliAlma = true := by
  constructor
  · rfl
  · decide

/-- **Theorem 4 (*Nat bar Nat d'Heteira L'Chatchila* — Exact Mechaber vs. Rema Split, YD 95:1–2):**
Eating non-charif pareve food cooked in a clean `benYomo` dairy pot with meat *l'chatchila*:
- Mechaber (`true`) permits (`MUTAR`),
- Rema (`false`) forbids *D'Rabbanan* (`ASSUR`), AND
- `evalNatBarNatResolution` detects ONLY `disputeNatBarNatLchatchila` as active! -/
theorem nat_bar_nat_lchatchila_exact_split :
    (letI : NatBarNatLchatchilaRule := ⟨true⟩
     letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
     (evalEatCookedPareveWith ⟨.dairy, true, false⟩ false .meat .lchatchila).floorRuling = .mutar) ∧
    (letI : NatBarNatLchatchilaRule := ⟨false⟩
     letI : CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     (evalEatCookedPareveWith ⟨.dairy, true, false⟩ false .meat .lchatchila).floorRuling = .assur .derabanan) ∧
    (evalNatBarNatResolution ⟨.dairy, true, false⟩ false .meat .lchatchila).activeDisputes =
      [disputeNatBarNatLchatchila] := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- **Theorem 5 (Clean *Eino Ben Yomo* + Non-Charif = *Nat Lifgam* *L'Kuli Alma*, YD 103:5):**
Cooking non-charif food in ANY clean `einoBenYomo` pot (even a non-kosher pot!)
and eating it with any **kosher** companion (`pareve | meat | dairy`) is `MUTAR`
*b'dieved* *L'Kuli Alma*! -/
theorem clean_eino_ben_yomo_non_charif_bdieved_kuli_alma_mutar
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (absorbed : FlavorKind) (companion : FlavorKind)
    (h_comp_kosher : ∀ iss, companion ≠ .nonKosherIssur iss) :
    (evalEatCookedPareveWith ⟨absorbed, false, false⟩ false companion .bdieved).floorRuling =
      .mutar := by
  cases companion with
  | nonKosherIssur iss => exact False.elim (h_comp_kosher iss rfl)
  | pareve | meat | dairy =>
    cases absorbed <;>
      simp [evalEatCookedPareveWith, cookPareveInUtensil, FlavorKind.conflictsBasarBeChalav,
            ScopedVerdict.floorRuling]

/-- **Theorem 6 (*Charif* in Clean *Eino Ben Yomo* Dairy Pot — Exact Mechaber vs. Rema Split, YD 96):**
Cooking onions (`isCharif = true`) in a clean `einoBenYomo` dairy pot and eating with meat:
`evalNatBarNatResolution` automatically isolates `disputeCharifEinoBenYomo` as the sole active dispute! -/
theorem charif_eino_ben_yomo_exact_split (ctx : RulingContext) :
    (evalNatBarNatResolution ⟨.dairy, false, false⟩ true .meat ctx).activeDisputes =
      [disputeCharifEinoBenYomo] := by
  cases ctx <;> decide

end HalachaLib.YorehDeah.NatBarNat
