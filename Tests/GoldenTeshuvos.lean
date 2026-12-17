import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.YorehDeah.Siman87
import HalachaLib.YorehDeah.Siman88
import HalachaLib.YorehDeah.Siman89
import HalachaLib.YorehDeah.Siman92
import HalachaLib.YorehDeah.Siman95
import HalachaLib.YorehDeah.Siman96
import HalachaLib.Pipelines.BaselineKashrus
import HalachaLib.Pipelines.PotBitul
import HalachaLib.Pipelines.UtensilTransfer
import HalachaLib.Pipelines.CompoundPsak
import HalachaLib.Lomdus.Siman89WaitingModels

/-!
# `Tests.GoldenTeshuvos` — Compile-Time Audited Golden *She'eilos* Benchmark (19 Theorems, G1–G19)

Externally grounded regression suite verifying proof-carrying 4-part `PsakReceipt`s
across Yoreh De'ah Simanim 66, 79, 81, 87, 88, 89, 92, 95–96, 98–101, 103,
Multi-Siman compound kitchen scenarios (`Pipelines.CompoundPsak`), and competing
*Lomdus* models (`Lomdus.Siman89WaitingModels`).

Every theorem in this module is reduced directly in Lean 4's kernel via `decide` / `rfl`
(ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms) and audited automatically
by `Tests.AxiomAndShitaAudit` via `Lean.collectAxioms`.
-/

namespace Tests.GoldenTeshuvos

open HalachaLib
open HalachaLib.Pipelines.BaselineKashrus
open HalachaLib.YorehDeah.Siman87
open HalachaLib.YorehDeah.Siman88
open HalachaLib.YorehDeah.Siman89
open HalachaLib.YorehDeah.Siman92
open HalachaLib.Pipelines.PotBitul
open HalachaLib.Pipelines.UtensilTransfer
open HalachaLib.Pipelines.CompoundPsak
open HalachaLib.Lomdus.Siman89

/-- **G1 (SA YD 87:5 vs. Shach s.k. 10 & Taz/Maharshal s.k. 6 `מעורה בגידין` + Yolk-Only *L'Kuli Alma*):**
1. An unlaid egg with complete white + yolk still attached to the hen's sinews (`attachedToGidin = true`)
   eaten with cow milk splits cleanly on `disputeUnlaidEggMeorahBgidin`:
   - **Shach (s.k. 10) & Taz/Maharshal (s.k. 6):** `ASSUR [FLOOR: D'Rabbanan]`, citing `SHACH_TAZ.YD.87.5.meorah_bgidin`.
   - **Mechaber (SA YD 87:5):** `MUTAR [SCOPED]` (`"אף על פי שהיא מעורה בגידים -- הרי זה גמורה ומותר לאכלה בחלב"`).
2. An unlaid egg with yolk only (`hasWhite = false`) is `ASSUR [FLOOR: D'Rabbanan]` *L'Kuli Alma*,
   citing `SA.YD.87.5.unfinished_egg` (and neither requires waiting before dairy). -/
theorem golden_01_meorah_bgidin_machlokes_and_yolk_only_kuli_alma :
    let eggMeorah : UnlaidEggState := { hasWhite := true, hasHardShell := true, attachedToGidin := true }
    let eggYolk   : UnlaidEggState := { hasWhite := false, hasHardShell := false, attachedToGidin := true }
    let mixMeorah : FoodMixture :=
      ⟨.ofTahor (.eggUnlaid eggMeorah), .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
    let mixYolk : FoodMixture :=
      ⟨.ofTahor (.eggUnlaid eggYolk), .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
    let rMeorah := evalSiman87Receipt "G1a: YD 87:5 Me'orah B'Gidin" mixMeorah (.eat .cold)
    let rYolk   := evalSiman87Receipt "G1b: YD 87:5 Yolk-Only Unlaid Egg" mixYolk (.eat .cold)
    rMeorah.isKuliAlma = false ∧
    rMeorah.activeDisputes = [disputeUnlaidEggMeorahBgidin] ∧
    (rMeorah.positions.map (·.status)) = [.assurFloor .derabanan, .mutarScoped] ∧
    (rMeorah.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["SHACH_TAZ.YD.87.5.meorah_bgidin"] ∧
    requiresWaitBeforeDairy mixMeorah.meat = false ∧
    rYolk.isKuliAlma = true ∧
    (rYolk.positions.map (·.status)) = [.assurFloor .derabanan] ∧
    (rYolk.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["SA.YD.87.5.unfinished_egg"] ∧
    requiresWaitBeforeDairy mixYolk.meat = false := by
  decide

/-- **G2 (SA YD 87:5 vs. Shach s.k. 10 Detached Soft-Shelled Unlaid Egg — *L'Chatchila* vs. *B'Dieved*):**
A detached unlaid egg with white and yolk but no hard shell (`hasWhite = true,
hasHardShell = false, attachedToGidin = false`) eaten with cow milk:
- *L'Chatchila*: splits on `disputeUnlaidEggSoftShell` (Shach `ASSUR [FLOOR: D'Rabbanan]`
  vs. Mechaber `MUTAR [SCOPED]`).
- *B'Dieved*: collapses *L'Kuli Alma* to `MUTAR [SCOPED]`. -/
theorem golden_02_soft_shell_unlaid_egg_lchatchila_vs_bdieved :
    let softEgg : UnlaidEggState := { hasWhite := true, hasHardShell := false, attachedToGidin := false }
    let mixLch : FoodMixture :=
      ⟨.ofTahor (.eggUnlaid softEgg), .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
    let mixBdi : FoodMixture := { mixLch with ctx := .bdieved }
    let rLch := evalSiman87Receipt "G2a: Soft-shell L'Chatchila" mixLch (.eat .cold)
    let rBdi := evalSiman87Receipt "G2b: Soft-shell B'Dieved" mixBdi (.eat .cold)
    rLch.isKuliAlma = false ∧
    rLch.activeDisputes = [disputeUnlaidEggSoftShell] ∧
    (rLch.positions.map (·.status)) = [.assurFloor .derabanan, .mutarScoped] ∧
    rBdi.isKuliAlma = true ∧
    (rBdi.positions.map (·.status)) = [.mutarScoped] := by
  decide

/-- **G3 (SA & Rema YD 87:5 Detached Hard-Shelled Unlaid Egg):**
A detached unlaid egg with complete white, yolk, and hard shell (`hasWhite = true,
hasHardShell = true, attachedToGidin = false`) eaten with cow milk is `MUTAR [SCOPED]`
*L'Kuli Alma* even *l'chatchila*. -/
theorem golden_03_detached_hard_shell_unlaid_egg_mutar_kuli_alma :
    let hardEgg : UnlaidEggState := { hasWhite := true, hasHardShell := true, attachedToGidin := false }
    let mix : FoodMixture :=
      ⟨.ofTahor (.eggUnlaid hardEgg), .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
    let r := evalSiman87Receipt "G3: Detached Hard-Shell Unlaid Egg" mix (.eat .cold)
    r.isKuliAlma = true ∧
    (r.positions.map (·.status)) = [.mutarScoped] := by
  decide

/-- **G4 (SA YD 66:1 + 87:6 Cow Blood in Cow Milk vs. SA YD 79 Pork in Cow Milk):**
Cow blood cooked in cow milk (eating) surfaces `ASSUR [FLOOR: D'Oraisa — Kares]`
under *shem issur* `.dam` (`SA.YD.66.1`), whose severity rank strictly outranks pork's
`ASSUR [FLOOR: D'Oraisa — Lav (Malkos)]` (`SA.YD.79.1`). -/
theorem golden_04_blood_kares_strictly_outranks_pork_lav :
    let bloodInMilk : FoodMixture :=
      ⟨.behemahTehorah .shor .blood, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
    let porkInMilk : FoodMixture :=
      ⟨.behemahTemeah .flesh, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
    let rBlood := evalSiman87Receipt "G4a: Cow Blood in Cow Milk" bloodInMilk (.eat (.cooked .fire))
    let rPork  := evalSiman87Receipt "G4b: Pork in Cow Milk" porkInMilk (.eat (.cooked .fire))
    rBlood.isKuliAlma = true ∧
    (rBlood.positions.map (·.status)) = [.assurFloor (.doraisa .kares)] ∧
    (rBlood.positions.flatMap (fun p => p.activeFindings.map (fun f => f.issur))) = [.dam] ∧
    (rPork.positions.map (·.status)) = [.assurFloor (.doraisa .lav)] ∧
    (ProhibitionSeverity.doraisa .lav).rank < (ProhibitionSeverity.doraisa .kares).rank := by
  decide

/-- **G5 (SA & Rema YD 87:6 *Chalav Zachar* Machlokes):**
Beef cooked in male cow milk (`maleAnimalMilk`) splits cleanly on `disputeMaleAnimalMilk`:
Mechaber (`true`) rules `ASSUR [FLOOR: D'Rabbanan]`, Rema (`false`) rules `MUTAR [SCOPED]`. -/
theorem golden_05_chalav_zachar_mechaber_vs_rema :
    let mix : FoodMixture :=
      ⟨.behemahTehorah .shor .flesh, .maleAnimalMilk (.behemahTehorah .shor), false, .bdieved⟩
    let r := evalSiman87Receipt "G5: Chalav Zachar (YD 87:6)" mix (.eat (.cooked .fire))
    r.isKuliAlma = false ∧
    r.activeDisputes = [disputeMaleAnimalMilk] ∧
    (r.positions.map (·.status)) = [.assurFloor .derabanan, .mutarScoped] := by
  decide

/-- **G6 (Rema YD 87:3 Almond Milk *Heker* *Nafkah Minah* Diff):**
Beef cooked in almond milk (`pareveSubstitute`) without vs. with visible almonds (*Heker*)
flips status from `ASSUR [FLOOR: D'Rabbanan]` to `MUTAR [SCOPED]`, and `diffReceipts`
captures both the status flip and the removed `Mar'is Ayin` finding (`REMA.YD.87.3.almond`). -/
theorem golden_06_almond_milk_heker_nafkah_minah_diff :
    let almondNo  : FoodMixture := ⟨.behemahTehorah .shor .flesh, .pareveSubstitute, false, .lchatchila⟩
    let almondYes : FoodMixture := { almondNo with hasHeker := true }
    let rNo  := evalSiman87Receipt "G6a: Almond Milk (No Heker)" almondNo (.eat (.cooked .fire))
    let rYes := evalSiman87Receipt "G6b: Almond Milk (With Heker)" almondYes (.eat (.cooked .fire))
    let d := diffReceipts rNo rYes
    (rNo.positions.map (·.status)) = [.assurFloor .derabanan] ∧
    (rYes.positions.map (·.status)) = [.mutarScoped] ∧
    d.hasChanges = true ∧
    d.statusChanges.isEmpty = false ∧
    d.removedFindings = ["[L'Kuli Alma] Mar'is Ayin [D'Rabbanan] (REMA.YD.87.3.almond)"] := by
  decide

/-- **G7 (SA, Rema, Shach & Taz YD 87:11 *Neveilah* Rennet *Zeh V'Zeh Gorem* `.safek`):**
Cheese set with *neveilah* stomach skin plus a permitted coagulant whose independent
sufficiency is uncertain (`.safek`), with 60× milk met (`1000 >= 60 * 10`), surfaces
`POSEK BOUNDARY [Formal Floor: ASSUR (D'Oraisa — Lav (Malkos))]`. -/
theorem golden_07_neveilah_rennet_zvzg_safek_posek_boundary :
    let r := evalSiman87RennetReceipt "G7: Neveilah Rennet Safek (YD 87:11)"
      .forbiddenStomachSkinNeveilah 1000 10 true .safek
    r.isKuliAlma = true ∧
    (r.positions.map (·.status)) = [.needsPosek (some (.doraisa .lav))] ∧
    (r.positions.flatMap (fun p => p.result.posekBoundaries.map (fun b => b.citation.source))) =
      ["Shach & Taz YD 87:11"] := by
  decide

/-- **G8 (SA & Rema YD 92:4 *Chanan* Divergence Window + Arithmetic Witnesses):**
A 2mL *She'ar Issur* drop on a 50mL piece in a 1000mL pot stirred only later sits strictly
inside the Mechaber/Rema divergence window (`60 * 2 = 120 <= 1000 < 60 * 52 = 3120`):
- Rema (`true`): `ASSUR [FLOOR: D'Rabbanan]` with derivation witnesses `effectiveVol=52` and `120 <= 1000 < 3120`.
- Mechaber (`false`): `MUTAR [SCOPED]` with derivation witnesses `effectiveVol=2` and `1050 >= 120` (`pieceVol + restOfPotVol`). -/
theorem golden_08_chanan_divergence_window_with_witnesses :
    let sc : ChananDropScenario :=
      { dropKind := .otherTorahIssur, dropVol := 2, pieceVol := 50,
        restOfPotVol := 1000, stirring := .stirredLaterOnly, hefsedMerubah := false }
    let r := evalChananReceipt "G8: Chanan Divergence Window (YD 92:4)" sc
    let allWitnesses := r.positions.map (fun p => p.derivations.flatMap DerivationNode.witnesses)
    r.isKuliAlma = false ∧
    r.activeDisputes = [disputeChananOnOtherIssurim] ∧
    (r.positions.map (·.status)) = [.assurFloor .derabanan, .mutarScoped] ∧
    (("effectiveVol", "52") ∈ (allWitnesses.getD 0 [])) ∧
    (("witness", "120 <= 1000 < 3120") ∈ (allWitnesses.getD 0 [])) ∧
    (("effectiveVol", "2") ∈ (allWitnesses.getD 1 [])) ∧
    (("witness", "1050 >= 120") ∈ (allWitnesses.getD 1 [])) := by
  decide

/-- **G9 (Rema & Shach YD 92:4 *Chanan* + *Hefsed Merubah*):**
Adding `hefsedMerubah := true` to the YD 92:4 *Chanan* divergence window surfaces a
`POSEK BOUNDARY [Formal Floor: ASSUR (D'Rabbanan)]` on the Rema branch, while the
Mechaber branch stays `MUTAR [SCOPED]`. -/
theorem golden_09_chanan_hefsed_merubah_posek_boundary :
    let sc : ChananDropScenario :=
      { dropKind := .otherTorahIssur, dropVol := 2, pieceVol := 50,
        restOfPotVol := 1000, stirring := .stirredLaterOnly, hefsedMerubah := true }
    let r := evalChananReceipt "G9: Chanan + Hefsed Merubah (YD 92:4)" sc
    r.activeDisputes = [disputeChananOnOtherIssurim] ∧
    (r.positions.map (·.status)) = [.needsPosek (some .derabanan), .mutarScoped] := by
  decide

/-- **G10 (SA YD 100:1 *Beryah* in 100,000× Pot):**
A whole forbidden insect (`isBeryah := true`, 1mL) in a 100,000mL permitted broth `CookedPot`
is NEVER nullified — `ASSUR [FLOOR: D'Oraisa — Lav (Malkos)]` *L'Kuli Alma*, citing
`SA.YD.100.1.beryah`. -/
theorem golden_10_beryah_in_100000x_pot_assur_doraisa :
    let pot : CookedPot :=
      { ingredients :=
          [ ⟨"vegetable broth", .permitted, 100000, false, false, false⟩,
            ⟨"whole insect", .forbidden .maachalosAsuros .doraisa, 1, true, false, false⟩ ]
        queryKind := .eatAccidentalMixture }
    let r := evalCookedPotBitulReceipt "G10: Beryah in 100,000x Pot (YD 100:1)" pot
    r.isKuliAlma = true ∧
    (r.positions.map (·.status)) = [.assurFloor (.doraisa .lav)] ∧
    (r.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["SA.YD.100.1.beryah"] := by
  decide

/-- **G11 (SA & Rema YD 95:1–2 *Nat bar Nat d'Heteira* vs. *d'Issura* vs. YD 96 *Charif*):**
1. Clean `benYomo` dairy pot + mild potato eaten with meat *l'chatchila* splits
   Mechaber (`MUTAR [SCOPED]`) vs. Rema (`ASSUR [FLOOR: D'Rabbanan]`).
2. Replacing potato with *Charif* (onion, `< 60×`) collapses *L'Kuli Alma* to `ASSUR [FLOOR: D'Rabbanan]`.
3. Clean `benYomo` non-kosher pot (*Nat bar Nat d'Issura*, `< 60×`) collapses *L'Kuli Alma* to
   `ASSUR [FLOOR: D'Oraisa — Lav (Malkos)]`. -/
theorem golden_11_nat_bar_nat_vs_dissura_vs_charif :
    let cleanDairyPot : Utensil := ⟨.dairy, true, false⟩
    let cleanTreifPot : Utensil := ⟨.nonKosherIssur .maachalosAsuros, true, false⟩
    let smallVols : UtensilCookingVols := { foodVol := 10, residueVol := 1, absorbedPotVol := 1 }
    let rMild    := evalNatBarNatReceipt "G11a: Mild Nat bar Nat L'Chatchila"
      cleanDairyPot false .meat (.eatAlreadyCookedFood .lchatchila) false smallVols
    let rCharif  := evalNatBarNatReceipt "G11b: Charif in Ben Yomo Dairy Pot"
      cleanDairyPot true .meat (.eatAlreadyCookedFood .lchatchila) false smallVols
    let rDissura := evalNatBarNatReceipt "G11c: Nat bar Nat d'Issura"
      cleanTreifPot false .pareve (.eatAlreadyCookedFood .bdieved) false smallVols
    rMild.activeDisputes = [disputeNatBarNatLchatchila] ∧
    (rMild.positions.map (·.status)) = [.mutarScoped, .assurFloor .derabanan] ∧
    rCharif.isKuliAlma = true ∧
    (rCharif.positions.map (·.status)) = [.assurFloor .derabanan] ∧
    rDissura.isKuliAlma = true ∧
    (rDissura.positions.map (·.status)) = [.assurFloor (.doraisa .lav)] := by
  decide

set_option maxRecDepth 4096 in
/-- **G12 (Compound Multi-Siman Kitchen + *Metzius*→*Geder* Bridge & Taint Preservation):**
Composing Siman 87 (beef + oat milk with visible *Heker*) with `UtensilTransfer` (mild pareve food
from a clean `benYomo` dairy pot eaten with meat *b'dieved*) plus a `.justifiedAbstraction`
mapping ("oat milk") stays untainted (`taintReasons = []`) and moves both domains from
`uncheckedDomains` into `checkedDomains`. Adding a `.contestedSafek` mapping ("microwave" →
`derech bishul`) forces non-empty `taintReasons`. -/
theorem golden_12_compound_kitchen_and_metzius_taint :
    let beefOatHeker : FoodMixture :=
      ⟨.behemahTehorah .shor .flesh, .pareveSubstitute, true, .lchatchila⟩
    let cleanDairyPot : Utensil := ⟨.dairy, true, false⟩
    let oatMap : MetziusMapping :=
      { userDetail := "oat milk"
        mappedGeder := "MilkSubstance.pareveSubstitute (Rema YD 87:3 almond milk)"
        status := .justifiedAbstraction
        justification := "Plant-derived milk substitute treated analogously to Rema YD 87:3 almond milk" }
    let microwaveMap : MetziusMapping :=
      { userDetail := "microwave heating"
        mappedGeder := "CookingMethod.fire (derech bishul)"
        status := .contestedSafek
        justification := "Contemporary poskim dispute whether microwave radiation constitutes Torah derech bishul" }
    let scClean : KitchenScenario :=
      { siman87 := some (beefOatHeker, .eat (.cooked .fire))
        natBarNat := some (cleanDairyPot, false, .meat, .eatAlreadyCookedFood .bdieved, {})
        metziusMappings := [oatMap] }
    let scContested : KitchenScenario :=
      { scClean with metziusMappings := [oatMap, microwaveMap] }
    let rClean := evalCompoundKitchenReceipt "G12a: Clean Compound Kitchen" scClean
    let rContested := evalCompoundKitchenReceipt "G12b: Contested Microwave Mapping" scContested
    rClean.isKuliAlma = true ∧
    (rClean.positions.map (·.status)) = [.mutarScoped] ∧
    rClean.taintReasons = [] ∧
    "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)" ∈ rClean.checkedDomains ∧
    "Utensil Bliyos & Nat bar Nat with 60x Limits (SA YD 95–96, 103)" ∈ rClean.checkedDomains ∧
    "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)" ∉ rClean.uncheckedDomains ∧
    "Utensil Bliyos & Nat bar Nat with 60x Limits (SA YD 95–96, 103)" ∉ rClean.uncheckedDomains ∧
    rContested.taintReasons.isEmpty = false ∧
    rContested.positions.all (fun p => p.status != .mutarScoped) = true ∧
    rContested.positions.all (fun p => !p.result.posekBoundaries.isEmpty) = true := by
  decide

/-- **G13 (Compound Kitchen *Metzius*→*Geder* Contested Taint Caught by `diffReceipts`):**
Adding a `.contestedSafek` *Metzius*→*Geder* mapping onto a clean compound receipt is
always flagged by `diffReceipts` (`hasChanges = true`, non-empty `taintChanges`, and
`scopeChanges = ["metziusMappings changed"]`). -/
theorem golden_13_compound_kitchen_taint_caught_by_diff :
    let beefOatHeker : FoodMixture :=
      ⟨.behemahTehorah .shor .flesh, .pareveSubstitute, true, .lchatchila⟩
    let cleanDairyPot : Utensil := ⟨.dairy, true, false⟩
    let oatMap : MetziusMapping :=
      { userDetail := "oat milk"
        mappedGeder := "MilkSubstance.pareveSubstitute (Rema YD 87:3 almond milk)"
        status := .justifiedAbstraction
        justification := "Plant-derived milk substitute treated analogously to Rema YD 87:3 almond milk" }
    let microwaveMap : MetziusMapping :=
      { userDetail := "microwave heating"
        mappedGeder := "CookingMethod.fire (derech bishul)"
        status := .contestedSafek
        justification := "Contemporary poskim dispute whether microwave radiation constitutes Torah derech bishul" }
    let scClean : KitchenScenario :=
      { siman87 := some (beefOatHeker, .eat (.cooked .fire))
        natBarNat := some (cleanDairyPot, false, .meat, .eatAlreadyCookedFood .bdieved, {})
        metziusMappings := [oatMap] }
    let rClean := evalCompoundKitchenReceipt "G13a: Clean Compound Kitchen" scClean
    let rContested := rClean.withMetziusMappings [microwaveMap]
    let d := diffReceipts rClean rContested
    d.hasChanges = true ∧
    d.taintChanges.isEmpty = false ∧
    d.scopeChanges = ["metziusMappings changed"] := by
  intro beefOatHeker cleanDairyPot oatMap microwaveMap scClean rClean rContested d
  have ht : d.taintChanges.isEmpty = false := by decide
  have hs : d.scopeChanges = ["metziusMappings changed"] := by
    simp only [d, diffReceipts, rContested, PsakReceipt.withMetziusMappings, beq_self_eq_true, ↓reduceIte, List.nil_append]
    decide
  refine ⟨?_, ht, hs⟩
  simp [ReceiptDiff.hasChanges, ht]

/-- **G14 (Phase 3 Blind-Audit Regressions — H4 Empty Scope, H1 *Kares* & Lock Attribution, M1 *Ein Chanan* Whole-Pot):**
1. **H4:** `evalCompoundKitchenReceipt "Empty" {}` NEVER emits `.mutarScoped` and sets `taintReasons ≠ []`.
2. **H1a:** `[broth 50, pork 1, blood 1]` preserves `.assurFloor (.doraisa .kares)` and BOTH `.dam` and `.maachalosAsuros`.
3. **H1b:** `[broth 1000, blood 1, rabbinic_beryah 1]` yields `.assurFloor .derabanan` strictly for `.maachalosAsuros` (NOT `.dam`).
4. **M1 & Audit #2b:** `ChananDropScenario` (`dropVol=2, pieceVol=50, restOfPotVol=100, stirring=.stirredLaterOnly, .otherTorahIssur`)
   permits under Mechaber (`50 + 100 = 150 ≥ 120`), forbids `D'Oraisa — Lav` under Rema (`100 < 120`),
   and explicitly surfaces `"Hit Piece Status (YD 92:2–4)"` as `"Machlokes YD 92:4 — Mechaber: MUTAR; Rema: ASSUR (D'Rabbanan)"`! -/
theorem golden_14_audit_regressions_h1_h4_m1 :
    let rEmpty := evalCompoundKitchenReceipt "Empty" {}
    let potPorkBlood : CookedPot :=
      { ingredients :=
          [ ⟨"broth", .permitted, 50, false, false, false⟩,
            ⟨"pork",  .forbidden .maachalosAsuros .doraisa, 1, false, false, false⟩,
            ⟨"blood", .forbidden .dam .doraisa, 1, false, false, false⟩ ]
        queryKind := .eatAccidentalMixture }
    let potBloodBeryah : CookedPot :=
      { ingredients :=
          [ ⟨"broth", .permitted, 1000, false, false, false⟩,
            ⟨"blood", .forbidden .dam .doraisa, 1, false, false, false⟩,
            ⟨"rabbinic_beryah", .forbidden .maachalosAsuros .derabanan, 1, true, false, false⟩ ]
        queryKind := .eatAccidentalMixture }
    let rPorkBlood := evalCookedPotBitulReceipt "G14b: Pork + Blood (<60x)" potPorkBlood
    let rBloodBeryah := evalCookedPotBitulReceipt "G14c: Nullified Blood + Rabbinic Beryah" potBloodBeryah
    let scM1 : ChananDropScenario :=
      { dropKind := .otherTorahIssur, dropVol := 2, pieceVol := 50,
        restOfPotVol := 100, stirring := .stirredLaterOnly, hefsedMerubah := false }
    let rChananM1 := evalChananReceipt "G14d: Mechaber Whole-Pot Bitul (YD 92:4)" scM1
    let porkBloodIssurs := rPorkBlood.positions.flatMap (fun p => p.activeFindings.map (fun f => f.issur))
    let bloodBeryahIssurs := rBloodBeryah.positions.flatMap (fun p => p.activeFindings.map (fun f => f.issur))
    rEmpty.positions.all (fun p => p.status != .mutarScoped) = true ∧
    rEmpty.taintReasons.isEmpty = false ∧
    (rPorkBlood.positions.map (·.status)) = [.assurFloor (.doraisa .kares)] ∧
    .dam ∈ porkBloodIssurs ∧
    .maachalosAsuros ∈ porkBloodIssurs ∧
    (rBloodBeryah.positions.map (·.status)) = [.assurFloor .derabanan] ∧
    bloodBeryahIssurs = [.maachalosAsuros] ∧
    (rChananM1.positions.map (·.status)) = [.assurFloor (.doraisa .lav), .mutarScoped] ∧
    ("Hit Piece Status (YD 92:2–4)", "Machlokes YD 92:4 — Mechaber: MUTAR; Rema: ASSUR (D'Rabbanan)") ∈ rChananM1.scenarioFacts := by
  decide

/-- **G15 (SA & Rema YD 88:1–2 — Shared Salt Forbids Even Strangers, Single Diner Without Heker Always Forbidden, Unused vs. Eaten Bread Diff):**
1. Sharing a salt dish (`sharedSaltDish := true`) forbids even two strangers *L'Kuli Alma*
   (`ASSUR [FLOOR: D'Rabbanan]`, `REMA_SHACH.YD.88.2.shared_consumable`).
2. A single diner eating meat with dairy on the same table WITHOUT a valid *Heker* is `ASSUR [FLOOR: D'Rabbanan]`
   *L'Kuli Alma* (`SA.YD.88.1.single_diner`).
3. Two acquainted diners with dedicated unused bread vs. bread being eaten flip cleanly from
   `MUTAR [SCOPED]` to `ASSUR [FLOOR: D'Rabbanan]` (`REMA.YD.88.2.bread_eaten_not_heker`),
   captured by `diffReceipts`. -/
theorem golden_15_siman88_shared_salt_single_diner_and_bread_heker_diff :
    let scSharedSalt : TableScenario :=
      ⟨.eatingTable, .kosherLivestock, .dairy, .twoStrangers, .separateTablecloths,
       { sharedSaltDish := true }⟩
    let scSingle : TableScenario :=
      ⟨.eatingTable, .chayahOrOf, .dairy, .singleDiner, .none, {}⟩
    let scUnusedBread : TableScenario :=
      ⟨.eatingTable, .kosherLivestock, .dairy, .twoAcquainted, .dedicatedUnusedBread, {}⟩
    let scEatenBread : TableScenario :=
      { scUnusedBread with heker := .breadBeingEaten }
    let rShared := evalSiman88Receipt "G15a: YD 88:2 Shared Salt Dish (Two Strangers)" scSharedSalt
    let rSingle := evalSiman88Receipt "G15b: YD 88:1 Single Diner Without Heker" scSingle
    let rUnused := evalSiman88Receipt "G15c: YD 88:2 Unused Bread Heker" scUnusedBread
    let rEaten  := evalSiman88Receipt "G15d: YD 88:2 Bread Being Eaten" scEatenBread
    let d := diffReceipts rUnused rEaten
    rShared.isKuliAlma = true ∧
    (rShared.positions.map (·.status)) = [.assurFloor .derabanan] ∧
    (rShared.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["REMA_SHACH.YD.88.2.shared_consumable"] ∧
    rSingle.isKuliAlma = true ∧
    (rSingle.positions.map (·.status)) = [.assurFloor .derabanan] ∧
    (rSingle.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["SA.YD.88.1.single_diner"] ∧
    (rUnused.positions.map (·.status)) = [.mutarScoped] ∧
    (rEaten.positions.map (·.status)) = [.assurFloor .derabanan] ∧
    (rEaten.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["REMA.YD.88.2.bread_eaten_not_heker"] ∧
    d.hasChanges = true ∧
    d.statusChanges.isEmpty = false ∧
    d.addedFindings = ["[L'Kuli Alma] Basar B'Chalav [D'Rabbanan] (REMA.YD.88.2.bread_eaten_not_heker)"] := by
  decide

/-- **G16 (SA, Rema, Shach, Taz, Bach & Maharshal YD 88:2 — Both Active *Machlokos*):**
1. Unusual drinking vessel used during meal (`unusualDrinkingVesselUsed`) splits on
   `disputeUnusualDrinkingVesselHeker`: Rema/Beis Yosef/Shach (`MUTAR [SCOPED]`) vs.
   Bach (`ASSUR [FLOOR: D'Rabbanan]`, `BACH.YD.88.2.drinking_vessel_not_heker`).
2. Acquainted strict non-siblings (`twoAcquaintedStrictNonSiblings`) with no *Heker* splits on
   `disputeStrictNonSiblingsRequireHeker`: SA/Shach/Taz (`ASSUR [FLOOR: D'Rabbanan]`,
   `SA.YD.88.2.strict_non_siblings_sa`) vs. Maharshal (`MUTAR [SCOPED]`). -/
theorem golden_16_siman88_drinking_vessel_and_strict_non_siblings_machlokos :
    let scVessel : TableScenario :=
      ⟨.eatingTable, .kosherLivestock, .dairy, .twoAcquainted, .unusualDrinkingVesselUsed, {}⟩
    let scStrict : TableScenario :=
      ⟨.eatingTable, .kosherLivestock, .dairy, .twoAcquaintedStrictNonSiblings, .none, {}⟩
    let rVessel := evalSiman88Receipt "G16a: YD 88:2 Unusual Drinking Vessel (Rema vs. Bach)" scVessel
    let rStrict := evalSiman88Receipt "G16b: YD 88:2 Strict Non-Siblings Without Heker (SA vs. Maharshal)" scStrict
    rVessel.isKuliAlma = false ∧
    rVessel.activeDisputes = [disputeUnusualDrinkingVesselHeker] ∧
    (rVessel.positions.map (·.status)) = [.mutarScoped, .assurFloor .derabanan] ∧
    (rVessel.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["BACH.YD.88.2.drinking_vessel_not_heker"] ∧
    rStrict.isKuliAlma = false ∧
    rStrict.activeDisputes = [disputeStrictNonSiblingsRequireHeker] ∧
    (rStrict.positions.map (·.status)) = [.assurFloor .derabanan, .mutarScoped] ∧
    (rStrict.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["SA.YD.88.2.strict_non_siblings_sa"] := by
  decide

/-- **G17 (DinOnline Real-World *Machlokos* & Orthogonal `ShechitaStatus` — Single Diner *Heker* & *Neveilah*/*Treifah* Cooked in Milk):**
1. **YD 88:1–2 Single Diner With Placemats:** Splits cleanly on `disputeSingleDinerHeker`:
   Chochmas Adam (Klal 40:11) → `MUTAR [SCOPED]`; Ba'er Heitev (88:2 s.k. 1) & Aruch HaShulchan (88:8)
   → `ASSUR [FLOOR: D'Rabbanan]` (`BAER_HEITEV.YD.88.1.single_diner_heker_strict`).
2. **YD 87:3 & YD 79 *Neveilah* Beef Cooked in Cow Milk (`status := .neveilah`):**
   - Cooking over fire: *L'Kuli Alma* `ASSUR [FLOOR: D'Oraisa — Lav]` (`RAMBAM.MA.9.6.neveilah_cook`).
   - Eating: *L'Kuli Alma* `ASSUR [FLOOR: D'Oraisa — Lav]` (`DEVARIM.14.21.neveilah` via Siman 79).
   - Deriving *hana'ah* after fire-cooking: Splits cleanly on `disputeNeveilahInMilkHanaah`:
     Chasam Sofer (YD 92) / Kanfei Yonah / Rashba → `ASSUR [FLOOR: D'Oraisa — Lav]` (`CHASAM_SOFER.YD.92.neveilah_hanaah_assur`);
     Rambam (*Perush HaMishnayos* Kerisus 3:4) / Dagul Merevava / Aruch HaShulchan (87:12) → `MUTAR [SCOPED]`.
3. **Orthogonal `ShechitaStatus` across Poultry (*Treifah*) & Milk (SA YD 81:1 *Treifah* Cow Milk):**
   - Eating *treifah* chicken in almond milk → *L'Kuli Alma* `ASSUR [FLOOR: D'Oraisa — Lav]` (`SHEMOS.22.30.treifah`).
   - Eating kosher fish with *treifah* cow milk → *L'Kuli Alma* `ASSUR [FLOOR: D'Oraisa — Lav]` (`SA.YD.81.1`). -/
theorem golden_17_dinonline_machlokos_single_diner_heker_and_neveilah_in_milk :
    let scSingleHeker : TableScenario :=
      ⟨.eatingTable, .kosherLivestock, .dairy, .singleDiner, .separateTablecloths, {}⟩
    let mixNev : FoodMixture :=
      ⟨.behemahTehorah .shor .flesh .neveilah, .liveAnimalMilk (.behemahTehorah .shor) false, false, .bdieved⟩
    let mixTreifahChicken : FoodMixture :=
      ⟨.ofTahor .flesh .treifah, .pareveSubstitute, false, .bdieved⟩
    let mixTreifahMilk : FoodMixture :=
      ⟨.dagTahor .flesh, .liveAnimalMilk (.behemahTehorah .shor .treifah) false, false, .bdieved⟩
    let rSingleHeker    := evalSiman88Receipt "G17a: YD 88:1 Single Diner With Placemats (Chochmas Adam vs. Ba'er Heitev)" scSingleHeker
    let rNevCook        := evalSiman87Receipt "G17b: YD 87:3 Neveilah Beef Cooked in Cow Milk (Cook)" mixNev (.cook .fire)
    let rNevEat         := evalSiman87Receipt "G17c: YD 87:3 Neveilah Beef Cooked in Cow Milk (Eat)" mixNev (.eat (.cooked .fire))
    let rNevHanaah      := evalSiman87Receipt "G17d: YD 87:3 Neveilah Beef Fire-Cooked in Cow Milk (Hana'ah)" mixNev (.benefit (.cooked .fire))
    let rTreifahChicken := evalSiman87Receipt "G17e: YD 79 Treifah Chicken (Orthogonal ShechitaStatus)" mixTreifahChicken (.eat .cold)
    let rTreifahMilk    := evalSiman87Receipt "G17f: YD 81:1 Treifah Cow Milk (Orthogonal ShechitaStatus)" mixTreifahMilk (.eat .cold)
    rSingleHeker.isKuliAlma = false ∧
    rSingleHeker.activeDisputes = [disputeSingleDinerHeker] ∧
    (rSingleHeker.positions.map (·.status)) = [.mutarScoped, .assurFloor .derabanan] ∧
    (rSingleHeker.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["BAER_HEITEV.YD.88.1.single_diner_heker_strict"] ∧
    rNevCook.isKuliAlma = true ∧
    (rNevCook.positions.map (·.status)) = [.assurFloor (.doraisa .lav)] ∧
    (rNevCook.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["RAMBAM.MA.9.6.neveilah_cook"] ∧
    rNevEat.isKuliAlma = true ∧
    (rNevEat.positions.map (·.status)) = [.assurFloor (.doraisa .lav)] ∧
    (rNevEat.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["DEVARIM.14.21.neveilah"] ∧
    rNevHanaah.isKuliAlma = false ∧
    rNevHanaah.activeDisputes = [disputeNeveilahInMilkHanaah] ∧
    (rNevHanaah.positions.map (·.status)) = [.assurFloor (.doraisa .lav), .mutarScoped] ∧
    (rNevHanaah.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["CHASAM_SOFER.YD.92.neveilah_hanaah_assur"] ∧
    rTreifahChicken.isKuliAlma = true ∧
    (rTreifahChicken.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["SHEMOS.22.30.treifah"] ∧
    rTreifahMilk.isKuliAlma = true ∧
    (rTreifahMilk.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["SA.YD.81.1"] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **G18 (SA & Rema YD 89:1–4 — Waiting Times, Meat Between Teeth, Pareve in Meat Pot, Hard Cheese & Meat *Tavshil*):**
1. **90 min bentched after meat (YD 89:1):** Splits cleanly on `disputeWaitSixHours`
   (SA/Rema 6h → `ASSUR [FLOOR: D'Rabbanan]` vs. Rema 1h/Tosafos → `MUTAR [SCOPED]`).
2. **Meat between teeth after 1000 min (YD 89:1):** `ASSUR [FLOOR: D'Rabbanan]` *L'Kuli Alma*
   (`SA.YD.89.1.meat_between_teeth`).
3. **Pareve cooked in meat pot (Rema YD 89:3):** `MUTAR [SCOPED]` *L'Kuli Alma* (no waiting).
4. **Hard aged cheese before poultry (Rema YD 89:2 vs. SA YD 89:2):** Splits cleanly on
   `disputeHardCheeseWait` (Rema 89:2 `ASSUR [FLOOR: D'Rabbanan]` vs. SA 89:2 `MUTAR [SCOPED]`).
5. **Meat *tavshil* before cheese (Rema YD 89:3 vs. strict SA YD 89:3):** Splits cleanly on
   `disputeTavshilShelBasar` (Rema 89:3 `ASSUR [FLOOR: D'Rabbanan]` vs. strict SA 89:3 `MUTAR [SCOPED]`). -/
theorem golden_18_siman89_waiting_times_and_cleansing :
    let sc90 : AfterMeatScenario :=
      { priorMeat := .solidMeatLivestockOrChayah
        minutesElapsed := 90
        clearedAndBentched := true
        didKinuach := true
        didHadachah := true }
    let scTeeth : AfterMeatScenario :=
      { priorMeat := .solidMeatLivestockOrChayah
        minutesElapsed := 1000
        clearedAndBentched := true
        meatBetweenTeethRemaining := true }
    let scMeatPot : AfterMeatScenario :=
      { priorMeat := .pareveCookedInMeatPot
        minutesElapsed := 0 }
    let scHardCheese : AfterDairyScenario :=
      { priorDairy := .hardAgedCheese
        nextMeat := .poultry
        minutesElapsed := 30
        hands := .washedWithWater
        kinuach := .breadOrValidSolid
        hadachahWaterOrWine := true }
    let scTavshil : AfterMeatScenario :=
      { priorMeat := .meatDishOrBroth
        nextDairy := .actualCheeseOrMilk
        minutesElapsed := 15
        handsWashed := true }
    let r90         := evalAfterMeatReceipt "G18a: YD 89:1 90min Bentched After Meat" sc90
    let rTeeth      := evalAfterMeatReceipt "G18b: YD 89:1 Meat Between Teeth After 1000min" scTeeth
    let rMeatPot    := evalAfterMeatReceipt "G18c: YD 89:3 Pareve Cooked in Meat Pot" scMeatPot
    let rHardCheese := evalAfterDairyReceipt "G18d: YD 89:2 Hard Aged Cheese Before Poultry" scHardCheese
    let rTavshil    := evalAfterMeatReceipt "G18e: YD 89:3 Meat Tavshil Before Cheese" scTavshil
    r90.isKuliAlma = false ∧
    r90.activeDisputes = [disputeWaitSixHours] ∧
    (r90.positions.map (·.status)) = [.assurFloor .derabanan, .mutarScoped] ∧
    rTeeth.isKuliAlma = true ∧
    (rTeeth.positions.map (·.status)) = [.assurFloor .derabanan] ∧
    (rTeeth.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["SA.YD.89.1.meat_between_teeth"] ∧
    rMeatPot.isKuliAlma = true ∧
    (rMeatPot.positions.map (·.status)) = [.mutarScoped] ∧
    rHardCheese.isKuliAlma = false ∧
    rHardCheese.activeDisputes = [disputeHardCheeseWait] ∧
    (rHardCheese.positions.map (·.status)) = [.assurFloor .derabanan, .mutarScoped] ∧
    rTavshil.isKuliAlma = false ∧
    rTavshil.activeDisputes = [disputeTavshilShelBasar] ∧
    (rTavshil.positions.map (·.status)) = [.assurFloor .derabanan, .mutarScoped] := by
  decide

/-- **G19 (*Lomdus* Tier 4 — Rashi *Moshach Ta'am* vs. Rambam *Basar She'Bein Ha'Shinayim* Waiting Models):**
Verifies `compareWaitingModels` across all 3 canonical *nafkah minos* (Chullin 105a, Rambam MA 9:28,
Taz YD 89:4):
1. **Clear fatty broth (no solid fibers, 60 min):** Rashi forbids, Rambam permits (`diverges = true`).
2. **Hard aged cheese (Taz YD 89:4, 60 min):** Rashi forbids, Rambam permits (`diverges = true`).
3. **Lean chewed meat for infant (fibers only, no lingering fat, 60 min):** Rambam forbids, Rashi permits (`diverges = true`).
And in all 3 cases, `saRemaSynthesisModel` enforces `.assur .derabanan` (*l'chumra* like both *ta'amim*). -/
theorem golden_19_lomdus_rashi_vs_rambam_waiting_models :
    let mBroth : WaitingMetzius :=
      { solidMeatFibersInMouth := false
        chewedWithoutSwallowing := false
        lingeringMeatFatOrTaste := true
        minutesElapsed := 60 }
    let mHardCheese : WaitingMetzius :=
      { hardAgedCheeseLingeringFat := true
        minutesElapsed := 60
        performedKinuachAndHadachah := true }
    let mInfant : WaitingMetzius :=
      { solidMeatFibersInMouth := true
        chewedWithoutSwallowing := true
        lingeringMeatFatOrTaste := false
        minutesElapsed := 60 }
    let dBroth  := compareWaitingModels rashiMoshachTaamModel rambamBeinHaShinayimModel mBroth
    let dCheese := compareWaitingModels rashiMoshachTaamModel rambamBeinHaShinayimModel mHardCheese
    let dInfant := compareWaitingModels rashiMoshachTaamModel rambamBeinHaShinayimModel mInfant
    dBroth.rulingA = .assur .derabanan ∧
    dBroth.rulingB = .mutar ∧
    dBroth.diverges = true ∧
    saRemaSynthesisModel.evaluate mBroth = .assur .derabanan ∧
    dCheese.rulingA = .assur .derabanan ∧
    dCheese.rulingB = .mutar ∧
    dCheese.diverges = true ∧
    saRemaSynthesisModel.evaluate mHardCheese = .assur .derabanan ∧
    dInfant.rulingA = .mutar ∧
    dInfant.rulingB = .assur .derabanan ∧
    dInfant.diverges = true ∧
    saRemaSynthesisModel.evaluate mInfant = .assur .derabanan := by
  decide

end Tests.GoldenTeshuvos
