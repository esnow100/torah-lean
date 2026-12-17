import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Pipelines.BaselineKashrus
import HalachaLib.YorehDeah.Siman87
import HalachaLib.YorehDeah.Siman88
import HalachaLib.YorehDeah.Siman89
import HalachaLib.YorehDeah.Siman92
import HalachaLib.Pipelines.PotBitul
import HalachaLib.Pipelines.UtensilTransfer

/-!
# `HalachaLib.Pipelines.CompoundPsak` — Multi-Siman Compound Kitchen *Psak* Receipt Composer

Composes proof-carrying `DisputeTree CertifiedStep` evaluators across:
- `HalachaLib.Pipelines.BaselineKashrus` (SA & Rema YD 66, 79, 81)
- `HalachaLib.YorehDeah.Siman87` (SA & Rema YD 87:1–9)
- `HalachaLib.YorehDeah.Siman88` (SA & Rema YD 88:1–2 *Table Heker*)
- `HalachaLib.YorehDeah.Siman89` (SA & Rema YD 89:1–4 *Waiting Times, Cleansing, Tavshil & Knives*)
- `HalachaLib.YorehDeah.Siman92` (SA & Rema YD 92:2–4 *Chanan*)
- `HalachaLib.Pipelines.UtensilTransfer` (SA & Rema YD 95, 96, 103 with 60× limits)
- `HalachaLib.Pipelines.PotBitul` (SA YD 98, 99, 100, 101 *Bitul b'Shishim*)

into a single unified 4-part `PsakReceipt` via `composeCompoundReceipt`, preserving:
1. Every active *shem issur* and fine-grained `DoraisaRung` (*Kares* > *Lav* > *Issur Aseh* > *D'Rabbanan*).
2. Every active *machlokes* axis and *M'Mah Nafshach* (*L'Kuli Alma*) derivation convergence.
3. Exact, dynamically computed `checkedDomains` vs. `uncheckedDomains` (removing domains that ARE checked).
4. Explicit *Metzius* → *Geder* intake mappings (`metziusMappings`), automatically tainting the
   receipt whenever any `.contestedSafek` mapping is present.
-/

namespace HalachaLib.Pipelines.CompoundPsak

open HalachaLib
open HalachaLib.Pipelines.BaselineKashrus
open HalachaLib.YorehDeah.Siman87
open HalachaLib.YorehDeah.Siman88
open HalachaLib.YorehDeah.Siman89
open HalachaLib.YorehDeah.Siman92
open HalachaLib.Pipelines.PotBitul
open HalachaLib.Pipelines.UtensilTransfer

/-- Multi-Siman kitchen scenario combining optional sub-evaluations across Siman 87 + YD 66/79/81,
Siman 88 (*Table Heker*), Siman 89 (*Waiting Times*), Siman 92 (*Chanan* drops),
YD 95–96/103 (*UtensilTransfer*), and YD 98–101 (*PotBitul*), plus auditable *Metzius* → *Geder*
intake mappings. -/
structure KitchenScenario where
  siman87           : Option (FoodMixture × MixtureAction) := none
  siman88           : Option TableScenario := none
  siman89AfterMeat  : Option AfterMeatScenario := none
  siman89AfterDairy : Option AfterDairyScenario := none
  siman89Surface    : Option SurfaceOrKnifeQuery := none
  natBarNat         : Option (Utensil × Bool × FlavorStatus × UtensilQuery × UtensilCookingVols) := none
  chananDrop        : Option ChananDropScenario := none
  potBitul          : Option CookedPot := none
  metziusMappings   : List MetziusMapping := []
  deriving Repr

/-- Complete catalog of kashrus domains tracked by the compound scope boundary.
Any domain checked by an active component of `KitchenScenario` is automatically moved
from `uncheckedDomains` into `checkedDomains` by `composeCompoundReceipt`. -/
def allKitchenDomains : List String :=
  [ "Ma'achalos Asuros (SA YD 79, 81)"
  , "Dam / Blood (SA YD 66:1, 9–10)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)"
  , "Meat & Dairy on the Same Table / Table Heker (SA, Rema, Shach & Taz YD 88:1–2)"
  , "Waiting Times Between Meat & Dairy, Mouth/Hand Cleansing, Tavshil & Table/Knife Separation (SA, Rema, Shach & Taz YD 89:1–4)"
  , "Utensil Bliyos & Nat bar Nat with 60x Limits (SA YD 95–96, 103)"
  , "Chanan — Chatichah Na'asis Neveilah (SA & Rema YD 92:2–4)"
  , "Ta'aruvos & Bitul b'Shishim (SA YD 98–101)"
  , "Shechita & Treifos (SA YD 1–60)"
  , "Salting / Melichah & Blood Removal (SA YD 69–78)"
  , "Tola'im / Insects (SA YD 84)"
  , "Bishul Akum, Chalav Akum & Tevilas Keilim (SA YD 113–120)" ]

/-- Compose all active sub-modules in `sc : KitchenScenario` into ONE unified 4-part `PsakReceipt`. -/
def evalCompoundKitchenReceipt (title : String) (sc : KitchenScenario) : PsakReceipt :=
  let s87Trees : List (DisputeTree CertifiedStep) :=
    match sc.siman87 with
    | none => []
    | some (mix, act) =>
      (deriveBasicKashrusSteps mix act).map DisputeTree.leaf ++ [deriveSiman87StepTree mix act]
  let s88Trees : List (DisputeTree CertifiedStep) :=
    match sc.siman88 with
    | none => []
    | some tblSc => [deriveSiman88StepTree tblSc]
  let s89Trees : List (DisputeTree CertifiedStep) :=
    (match sc.siman89AfterMeat with | none => [] | some mSc => [deriveAfterMeatStepTree mSc]) ++
    (match sc.siman89AfterDairy with | none => [] | some dSc => [deriveAfterDairyStepTree dSc]) ++
    (match sc.siman89Surface with | none => [] | some q => [deriveSurfaceOrKnifeStepTree q])
  let nbnTrees : List (DisputeTree CertifiedStep) :=
    match sc.natBarNat with
    | none => []
    | some (u, isCharif, eatenWith, query, vols) =>
      [deriveNatBarNatStepTree u isCharif eatenWith query false vols]
  let chananTrees : List (DisputeTree CertifiedStep) :=
    match sc.chananDrop with
    | none => []
    | some chSc => [deriveChananStepTree chSc]
  let potTrees : List (DisputeTree CertifiedStep) :=
    match sc.potBitul with
    | none => []
    | some pot => [.leaf (deriveCookedPotBitulStep pot)]

  let hasSiman89 : Bool :=
    sc.siman89AfterMeat.isSome || sc.siman89AfterDairy.isSome || sc.siman89Surface.isSome

  let checked : List String :=
    (match sc.siman87 with | none => [] | some _ => siman87CheckedDomains) ++
    (match sc.siman88 with | none => [] | some _ => siman88CheckedDomains) ++
    (if hasSiman89 then siman89CheckedDomains else []) ++
    (match sc.natBarNat with | none => [] | some _ => natBarNatCheckedDomains) ++
    (match sc.chananDrop with | none => [] | some _ => chananCheckedDomains) ++
    (match sc.potBitul with | none => [] | some _ => potBitulCheckedDomains)

  let facts : List (String × String) :=
    (match sc.siman87 with
     | none => []
     | some (mix, act) => mix.toScenarioFacts act) ++
    (match sc.siman88 with
     | none => []
     | some tblSc => tblSc.toScenarioFacts) ++
    (match sc.siman89AfterMeat with | none => [] | some mSc => mSc.toScenarioFacts) ++
    (match sc.siman89AfterDairy with | none => [] | some dSc => dSc.toScenarioFacts) ++
    (match sc.siman89Surface with | none => [] | some q => q.toScenarioFacts) ++
    (match sc.natBarNat with
     | none => []
     | some (u, isCharif, eatenWith, query, vols) =>
       natBarNatScenarioFacts u isCharif eatenWith query false vols) ++
    (match sc.chananDrop with
     | none => []
     | some chSc => chSc.toScenarioFacts) ++
    (match sc.potBitul with
     | none => []
     | some pot => cookedPotToScenarioFacts pot)

  let assumed : List String :=
    (match sc.siman87 with | none => [] | some _ => siman87AssumedMetzius) ++
    (match sc.siman88 with | none => [] | some _ => siman88AssumedMetzius) ++
    (if hasSiman89 then siman89AssumedMetzius else []) ++
    (match sc.natBarNat with | none => [] | some _ => natBarNatAssumedMetzius) ++
    (match sc.chananDrop with | none => [] | some _ => chananAssumedMetzius) ++
    (match sc.potBitul with | none => [] | some _ => potBitulAssumedMetzius)

  composeCompoundReceipt
    title
    facts
    (s87Trees ++ s88Trees ++ s89Trees ++ nbnTrees ++ chananTrees ++ potTrees)
    checked
    allKitchenDomains
    assumed
    sc.metziusMappings

/-! ## Proved Multi-Siman Compound Soundness & Taint Theorems -/

private theorem eraseDupsBy_ne_nil_of_ne_nil {α : Type} (r : α → α → Bool)
    (xs : List α) (h : xs ≠ []) : xs.eraseDupsBy r ≠ [] := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons x rest =>
    unfold List.eraseDupsBy
    have hloop : ∀ (l acc : List α), acc ≠ [] → List.eraseDupsBy.loop r l acc ≠ [] := by
      intro l
      induction l with
      | nil =>
        intro acc hacc
        simp only [List.eraseDupsBy.loop]
        intro hrev
        have : acc.reverse.length = 0 := by rw [hrev]; rfl
        rw [List.length_reverse] at this
        cases acc with
        | nil => exact hacc rfl
        | cons _ _ => simp at this
      | cons y ys ih =>
        intro acc hacc
        simp only [List.eraseDupsBy.loop]
        split
        · exact ih acc hacc
        · exact ih (y :: acc) (by simp)
    exact hloop rest [x] (by simp)

/-- **Compound Taint Preservation Theorem:**
Whenever ANY `MetziusMapping` in `sc.metziusMappings` has status `.contestedSafek`,
`evalCompoundKitchenReceipt title sc` is mathematically guaranteed to emit a non-empty
`taintReasons` list (a contested physical-to-halachic mapping can NEVER masquerade as clean!). -/
theorem compound_receipt_preserves_contested_taint
    (title : String) (sc : KitchenScenario)
    (m : MetziusMapping)
    (h_mem : m ∈ sc.metziusMappings)
    (h_contested : m.status = .contestedSafek) :
    (evalCompoundKitchenReceipt title sc).taintReasons ≠ [] := by
  unfold evalCompoundKitchenReceipt composeCompoundReceipt PsakReceipt.withMetziusMappings
  dsimp only
  apply eraseDupsBy_ne_nil_of_ne_nil
  intro h_nil
  have h2 := (List.append_eq_nil_iff.mp h_nil).2
  have hmem_nil : s!"Contested Metzius→Geder mapping '{m.userDetail}' -> '{m.mappedGeder}' ({m.justification})" ∈ ([] : List String) := by
    rw [← h2, List.mem_filterMap]
    exact ⟨m, h_mem, by simp [h_contested]⟩
  cases hmem_nil

set_option maxRecDepth 4096 in
/-- **Compound Multi-Siman Soundness Theorem (`Siman87` + `UtensilTransfer`):** -/
theorem compound_siman87_plus_natbarnat_soundness :
    let beefMaleMilk : FoodMixture :=
      ⟨.behemahTehorah .shor .flesh, .maleAnimalMilk (.behemahTehorah .shor), false, .bdieved⟩
    let porkInMilk : FoodMixture :=
      ⟨.behemahTemeah .flesh, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
    let cleanDairyPot : Utensil := ⟨.dairy, true, false⟩
    let scDual : KitchenScenario :=
      { siman87 := some (beefMaleMilk, .eat (.cooked .fire))
        natBarNat := some (cleanDairyPot, false, .meat, .eatAlreadyCookedFood .lchatchila, {}) }
    let rDual := evalCompoundKitchenReceipt "Dual: YD 87:6 + YD 95:2" scDual
    let scDoraisa : KitchenScenario :=
      { siman87 := some (porkInMilk, .eat (.cooked .fire))
        natBarNat := some (cleanDairyPot, false, .meat, .eatAlreadyCookedFood .bdieved, {}) }
    let rDoraisa := evalCompoundKitchenReceipt "D'Oraisa + Mutar NatBarNat" scDoraisa
    disputeMaleAnimalMilk ∈ rDual.activeDisputes ∧
    disputeNatBarNatLchatchila ∈ rDual.activeDisputes ∧
    "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)" ∈ rDual.checkedDomains ∧
    "Utensil Bliyos & Nat bar Nat with 60x Limits (SA YD 95–96, 103)" ∈ rDual.checkedDomains ∧
    "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)" ∉ rDual.uncheckedDomains ∧
    "Utensil Bliyos & Nat bar Nat with 60x Limits (SA YD 95–96, 103)" ∉ rDual.uncheckedDomains ∧
    rDoraisa.isKuliAlma = true ∧
    (rDoraisa.positions.map (·.status)) = [.assurFloor (.doraisa .lav)] := by
  decide

set_option maxRecDepth 4096 in
/-- **3-Siman Compound Rung & `PosekBoundary` Preservation Theorem (`Siman66` *Kares* + `Siman92` *Hefsed Merubah* + `Siman95`):** -/
theorem compound_three_siman_kares_and_posek_boundary_preserved :
    let bloodInMilk : FoodMixture :=
      ⟨.behemahTehorah .shor .blood, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
    let chananHefsed : ChananDropScenario :=
      { dropKind := .otherTorahIssur, dropVol := 2, pieceVol := 50, restOfPotVol := 1000,
        stirring := .stirredLaterOnly, isDavukOrFullyOutOfGravy := true, hefsedMerubah := true }
    let cleanDairyPot : Utensil := ⟨.dairy, true, false⟩
    let sc : KitchenScenario :=
      { siman87 := some (bloodInMilk, .eat (.cooked .fire))
        natBarNat := some (cleanDairyPot, false, .meat, .eatAlreadyCookedFood .lchatchila, {})
        chananDrop := some chananHefsed }
    let r := evalCompoundKitchenReceipt "3-Siman: Blood Kares + Chanan Hefsed + NatBarNat" sc
    disputeChananOnOtherIssurim ∈ r.activeDisputes ∧
    .needsPosek (some (.doraisa .kares)) ∈ (r.positions.map (·.status)) ∧
    .assurFloor (.doraisa .kares) ∈ (r.positions.map (·.status)) ∧
    "Chanan — Chatichah Na'asis Neveilah (SA & Rema YD 92:2–4)" ∈ r.checkedDomains ∧
    "Chanan — Chatichah Na'asis Neveilah (SA & Rema YD 92:2–4)" ∉ r.uncheckedDomains := by
  decide

end HalachaLib.Pipelines.CompoundPsak
