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

/-- Step 2 of the kitchen pipeline: Evaluate eating that cooked pareve food
alongside a `companion : FlavorKind` (`pareve | meat | dairy`) in context
`ctx : RulingContext` (`lchatchila | bdieved`). -/
def evalEatCookedPareveWith
    [natRule : NatBarNatLchatchilaRule]
    [charifRule : CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (ctx : RulingContext) : ScopedVerdict :=
  let flavor := cookPareveInUtensil pot isCharif
  match flavor with
  | .none =>
    .notApplicable .basarBeChalav
      ⟨"SA YD 95", "Cooked in a pareve utensil; food remains completely pareve"⟩
  | .directResidue (.nonKosherIssur iss) =>
    .applies iss .doraisa
      ⟨"SA YD 95:1 / 98", "Utensil had actual non-kosher residue (b'ein) -> Assur D'Oraisa"⟩
  | .directResidue kind =>
    if kind.conflictsBasarBeChalav companion then
      .applies .basarBeChalav .doraisa
        ⟨"SA YD 95:1", "Utensil had actual meat/dairy residue (b'ein) -> NOT Nat bar Nat; Assur D'Oraisa with opposite food"⟩
    else
      .notApplicable .basarBeChalav
        ⟨"SA YD 95", "Absorbed residue does not conflict with companion food"⟩
  | .fullDegreeFromCharif (.nonKosherIssur iss) =>
    .applies iss .doraisa
      ⟨"SA YD 96 / 103:6", "Sharp food (Davar Charif) absorbed full non-kosher flavor -> Assur D'Oraisa"⟩
  | .fullDegreeFromCharif kind =>
    if kind.conflictsBasarBeChalav companion then
      let tier : NormTier := if pot.benYomo then .doraisa else .derabanan
      .applies .basarBeChalav tier
        ⟨if pot.benYomo then "SA YD 96:1" else "Rema YD 96 / 103:6",
         if pot.benYomo then
           "Davar Charif cooked in a Ben Yomo pot acquires full meat/dairy status (no Nat bar Nat leniency)"
         else
           "Davar Charif rejuvenates Eino Ben Yomo bliyos back to favorable taste (achulei m'chalyah l'shvach)"⟩
    else
      .notApplicable .basarBeChalav
        ⟨"SA YD 96", "Charif absorbed taste does not conflict with companion food"⟩
  | .secondDegreeNatBarNat (.nonKosherIssur iss) =>
    .applies iss .doraisa
      ⟨"SA YD 95:1", "Nat bar Nat d'Issura (clean Ben Yomo non-kosher pot) is ALWAYS forbidden D'Oraisa — leniency applies only to d'Heteira"⟩
  | .secondDegreeNatBarNat kind =>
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
  | .lifgamStale kind =>
    if kind.conflictsBasarBeChalav companion then
      .notApplicable .basarBeChalav
        ⟨"SA YD 95:2 & 103:5", "Clean Eino Ben Yomo meat/dairy pot imparts stale taste (Nat Lifgam) -> pareve food may be eaten with opposite type"⟩
    else
      .notApplicable .basarBeChalav
        ⟨"SA YD 95:2", "No meat/dairy conflict with companion food"⟩

/-- Primary dispute-driven `HalachicResolution` for the multi-hop utensil pipeline. -/
def evalNatBarNatResolution
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (ctx : RulingContext) : HalachicResolution :=
  let allCfgs : List ShitaNatBarNat :=
    ([false, true] : List Bool).flatMap fun b1 =>
    ([false, true] : List Bool).map     fun b2 =>
      ⟨⟨b1⟩, ⟨b2⟩⟩
  buildDisputeResolution
    [ (disputeNatBarNatLchatchila, fun s b => { s with natBarNatLchatchila := ⟨b⟩ }),
      (disputeCharifEinoBenYomo,   fun s b => { s with charifEinoBenYomo   := ⟨b⟩ }) ]
    allCfgs
    ⟨⟨true⟩, ⟨false⟩⟩
    (fun s =>
      letI := s.natBarNatLchatchila
      letI := s.charifEinoBenYomo
      combineVerdicts [evalEatCookedPareveWith pot isCharif companion ctx])

/-! ## 4. Proved Universal & *Machlokes* Theorems -/

/-- **Theorem 1 (*Nat bar Nat d'Issura* is ALWAYS *Assur D'Oraisa L'Kuli Alma*, YD 95:1):**
Cooking ANY pareve food in a clean `benYomo` non-kosher (*treif*) pot produces
forbidden food *D'Oraisa* — regardless of Mechaber vs. Rema, `isCharif`,
`companion`, or `lchatchila`/`bdieved`! -/
theorem nat_bar_nat_dissura_always_assur_kuli_alma
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (iss : IssurId) (dirty isCharif : Bool) (companion : FlavorKind) (ctx : RulingContext) :
    (evalEatCookedPareveWith ⟨.nonKosherIssur iss, true, dirty⟩ isCharif companion ctx).floorRuling =
      .assur .doraisa := by
  cases dirty <;> cases isCharif <;>
    simp [evalEatCookedPareveWith, cookPareveInUtensil, ScopedVerdict.floorRuling]

/-- **Theorem 2 (*Davar Charif* Breaks *Nat bar Nat* *L'Kuli Alma*, YD 96:1):**
Cooking a sharp food (`isCharif = true`, e.g., onions) in a clean `benYomo` dairy
pot and eating it with meat is ALWAYS `ASSUR (D'Oraisa)` *L'Kuli Alma* — even
under Mechaber's *Nat bar Nat* rule and even *b'dieved*! -/
theorem charif_in_ben_yomo_breaks_nat_bar_nat_kuli_alma
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (dirty : Bool) (ctx : RulingContext) :
    (evalEatCookedPareveWith ⟨.dairy, true, dirty⟩ true .meat ctx).floorRuling =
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
is `MUTAR` *b'dieved* *L'Kuli Alma*! -/
theorem clean_eino_ben_yomo_non_charif_bdieved_kuli_alma_mutar
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (absorbed : FlavorKind) (companion : FlavorKind) :
    (evalEatCookedPareveWith ⟨absorbed, false, false⟩ false companion .bdieved).floorRuling =
      .mutar := by
  cases absorbed <;> cases companion <;>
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
