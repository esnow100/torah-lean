import HalachaLib.Spec.YorehDeah.Siman81
import HalachaLib.Text.YorehDeah.Siman81

/-!
# `HalachaLib.Proofs.YorehDeah.Siman81` — Constructive Derivations & Safety Theorems (SA YD 81:1, 5, 7)

Proof-carrying `Type`-valued derivations (`MilkBasicKashrusDeriv`), fine-grained *Lav* severity,
exact soundness against `evalMilkBasicKashrus`, and safety invariants for SA YD 81:1, 5, 7.
-/

namespace HalachaLib.YorehDeah.Siman81

open HalachaLib

attribute [simp]
  Seif01.seif_81_1_nonKosherMilk Seif01.isNonKosherMilkSource
  Seif05.seif_81_5_kosherMilk Seif07.seif_81_7_humanMilk
  evalMilkEating evalMilkBasicKashrusOutcome MilkBasicOutcome.toScopedVerdict

/-! ## 1. Constructive `Type`-Valued Derivation (`MilkBasicKashrusDeriv`) -/

/-- Constructive `Type`-valued derivation of baseline *Ma'achalos Asuros* for a mammal-only `MilkSubstance`. -/
inductive MilkBasicKashrusDeriv (liq : MilkSubstance) (act : MixtureAction) : ScopedVerdict → Type where
  | non_eating_action
      (h : match act with | .cook _ | .benefit _ => True | .eat _ => False) :
      MilkBasicKashrusDeriv liq act (.notApplicable .maachalosAsuros anchorYD81CookOrBenefit.toCitation)
  | non_kosher_animal_milk_lav
      (st : MixtureState) (h_act : act = .eat st)
      (src : MammalKind)
      (h_liq : (∃ b, liq = .liveAnimalMilk src b) ∨ liq = .deadAnimalMilk src ∨ liq = .maleAnimalMilk src)
      (h_non_kosher : Seif01.isNonKosherMilkSource src = true) :
      MilkBasicKashrusDeriv liq act (.applies .maachalosAsuros .doraisa anchorYD81NonKosherMilk.toCitation)
  | kosher_species_milk_permitted
      (st : MixtureState) (h_act : act = .eat st)
      (src : MammalKind)
      (h_liq : (∃ b, liq = .liveAnimalMilk src b) ∨ liq = .deadAnimalMilk src ∨ liq = .maleAnimalMilk src)
      (h_kosher : Seif05.isKosherMilkSource src = true) :
      MilkBasicKashrusDeriv liq act (.notApplicable .maachalosAsuros anchorYD81KosherMilk.toCitation)
  | human_milk_no_baseline_issur
      (st : MixtureState) (h_act : act = .eat st)
      (h_liq : (∃ b, liq = .liveAnimalMilk .human b) ∨ liq = .deadAnimalMilk .human ∨ liq = .maleAnimalMilk .human) :
      MilkBasicKashrusDeriv liq act (.notApplicable .maachalosAsuros anchorYD81HumanMilk.toCitation)
  | non_animal_or_derived_liquid_permitted
      (st : MixtureState) (h_act : act = .eat st)
      (h_liq : liq = .rawWheyNesiuvai ∨ liq = .boiledClearWheyWater ∨
               liq = .stomachMilkTzalul ∨ liq = .stomachMilkKarush ∨ liq = .pareveSubstitute) :
      MilkBasicKashrusDeriv liq act (.notApplicable .maachalosAsuros anchorYD81NonAnimalLiquid.toCitation)

def MilkBasicKashrusDeriv.findings {liq : MilkSubstance} {act : MixtureAction} {v : ScopedVerdict} :
    MilkBasicKashrusDeriv liq act v → List IssurFinding
  | .non_eating_action _                          => []
  | .non_kosher_animal_milk_lav _ _ _ _ _         => [⟨.maachalosAsuros, .doraisa .lav, anchorYD81NonKosherMilk⟩]
  | .kosher_species_milk_permitted _ _ _ _ _      => []
  | .human_milk_no_baseline_issur _ _ _           => []
  | .non_animal_or_derived_liquid_permitted _ _ _ => []

def MilkBasicKashrusDeriv.toDerivationNode {liq : MilkSubstance} {act : MixtureAction} {v : ScopedVerdict} :
    MilkBasicKashrusDeriv liq act v → DerivationNode
  | .non_eating_action _ =>
    .node "YD81.1.non_eating_action"
      "Baseline Ma'achalos Asuros on milk does not forbid cooking or hana'ah -> Not Applicable"
      anchorYD81CookOrBenefit
      [("liquid", liq.pretty), ("action", act.pretty)] [] []
  | .non_kosher_animal_milk_lav _ _ _ _ _ =>
    .node "YD81.1.non_kosher_animal_milk_lav"
      "Consuming milk of a non-kosher or treifah/neveilah mammal (SA YD 81:1) -> ASSUR (D'Oraisa — Lav)"
      anchorYD81NonKosherMilk
      [("liquid", liq.pretty), ("action", act.pretty), ("severity", "D'Oraisa — Lav (Malkos)")] [] []
  | .kosher_species_milk_permitted _ _ _ _ _ =>
    .node "YD81.5.kosher_species_milk_permitted"
      "Milk from kosher mammal species has no baseline Ma'achalos Asuros prohibition -> Not Applicable"
      anchorYD81KosherMilk
      [("liquid", liq.pretty), ("action", act.pretty)] [] []
  | .human_milk_no_baseline_issur _ _ _ =>
    .node "YD81.7.human_milk_no_baseline_issur"
      "Expressed human milk has no baseline Ma'achalos Asuros prohibition -> Not Applicable (check YD 87:4 Mar'is Ayin separately)"
      anchorYD81HumanMilk
      [("liquid", liq.pretty), ("action", act.pretty)] [] []
  | .non_animal_or_derived_liquid_permitted _ _ _ =>
    .node "YD81.other.non_animal_or_derived_liquid_permitted"
      "Liquid has no baseline Ma'achalos Asuros prohibition -> Not Applicable"
      anchorYD81NonAnimalLiquid
      [("liquid", liq.pretty), ("action", act.pretty)] [] []

private def deriveMammalMilkEating
    {liq : MilkSubstance} {act : MixtureAction} (st : MixtureState) (h_act : act = .eat st)
    (src : MammalKind)
    (h_liq : (∃ b, liq = .liveAnimalMilk src b) ∨ liq = .deadAnimalMilk src ∨ liq = .maleAnimalMilk src) :
    Σ v : ScopedVerdict, MilkBasicKashrusDeriv liq act v :=
  match src with
  | .behemahTemeah => ⟨_, .non_kosher_animal_milk_lav st h_act .behemahTemeah h_liq rfl⟩
  | .human         => ⟨_, .human_milk_no_baseline_issur st h_act h_liq⟩
  | .behemahTehorah sp sh =>
    match sp, sh with
    | .shor, .kosher   => ⟨_, .kosher_species_milk_permitted st h_act (.behemahTehorah .shor .kosher) h_liq rfl⟩
    | .seh,  .kosher   => ⟨_, .kosher_species_milk_permitted st h_act (.behemahTehorah .seh .kosher) h_liq rfl⟩
    | .ez,   .kosher   => ⟨_, .kosher_species_milk_permitted st h_act (.behemahTehorah .ez .kosher) h_liq rfl⟩
    | .shor, .neveilah => ⟨_, .non_kosher_animal_milk_lav st h_act (.behemahTehorah .shor .neveilah) h_liq rfl⟩
    | .seh,  .neveilah => ⟨_, .non_kosher_animal_milk_lav st h_act (.behemahTehorah .seh .neveilah) h_liq rfl⟩
    | .ez,   .neveilah => ⟨_, .non_kosher_animal_milk_lav st h_act (.behemahTehorah .ez .neveilah) h_liq rfl⟩
    | .shor, .treifah  => ⟨_, .non_kosher_animal_milk_lav st h_act (.behemahTehorah .shor .treifah) h_liq rfl⟩
    | .seh,  .treifah  => ⟨_, .non_kosher_animal_milk_lav st h_act (.behemahTehorah .seh .treifah) h_liq rfl⟩
    | .ez,   .treifah  => ⟨_, .non_kosher_animal_milk_lav st h_act (.behemahTehorah .ez .treifah) h_liq rfl⟩
  | .chayahTehorah sh =>
    match sh with
    | .kosher   => ⟨_, .kosher_species_milk_permitted st h_act (.chayahTehorah .kosher) h_liq rfl⟩
    | .neveilah => ⟨_, .non_kosher_animal_milk_lav st h_act (.chayahTehorah .neveilah) h_liq rfl⟩
    | .treifah  => ⟨_, .non_kosher_animal_milk_lav st h_act (.chayahTehorah .treifah) h_liq rfl⟩

/-- Exhaustive constructive deriver for `MilkSubstance` baseline kashrus (Rule A exhaustive, zero wildcards). -/
def deriveMilkBasicKashrus (liq : MilkSubstance) (act : MixtureAction) :
    Σ v : ScopedVerdict, MilkBasicKashrusDeriv liq act v :=
  match act with
  | .cook .fire | .cook .smoked | .cook .hotSprings => ⟨_, .non_eating_action trivial⟩
  | .benefit .cold | .benefit (.cooked .fire) | .benefit (.cooked .smoked) | .benefit (.cooked .hotSprings) =>
    ⟨_, .non_eating_action trivial⟩
  | .eat st =>
    match liq with
    | .liveAnimalMilk src b => deriveMammalMilkEating st rfl src (Or.inl ⟨b, rfl⟩)
    | .deadAnimalMilk src   => deriveMammalMilkEating st rfl src (Or.inr (Or.inl rfl))
    | .maleAnimalMilk src   => deriveMammalMilkEating st rfl src (Or.inr (Or.inr rfl))
    | .rawWheyNesiuvai =>
      ⟨_, .non_animal_or_derived_liquid_permitted st rfl (Or.inl rfl)⟩
    | .boiledClearWheyWater =>
      ⟨_, .non_animal_or_derived_liquid_permitted st rfl (Or.inr (Or.inl rfl))⟩
    | .stomachMilkTzalul =>
      ⟨_, .non_animal_or_derived_liquid_permitted st rfl (Or.inr (Or.inr (Or.inl rfl)))⟩
    | .stomachMilkKarush =>
      ⟨_, .non_animal_or_derived_liquid_permitted st rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    | .pareveSubstitute =>
      ⟨_, .non_animal_or_derived_liquid_permitted st rfl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩

/-! ## 2. Kernel-Checked Soundness, Severity & Safety Theorems -/

/-- **Exact Soundness Theorem:** `deriveMilkBasicKashrus` agrees identically with `evalMilkBasicKashrus`. -/
theorem deriveMilkBasicKashrus_eq_eval (liq : MilkSubstance) (act : MixtureAction) :
    (deriveMilkBasicKashrus liq act).1 = evalMilkBasicKashrus liq act := by
  cases act with
  | cook m => cases m <;> rfl
  | benefit st =>
    cases st with
    | cold => rfl
    | cooked m => cases m <;> rfl
  | eat st =>
    cases st with
    | cold =>
      cases liq with
      | liveAnimalMilk src b => cases b <;> cases src with
        | behemahTehorah sp sh => cases sp <;> cases sh <;> rfl
        | behemahTemeah => rfl
        | chayahTehorah sh => cases sh <;> rfl
        | human => rfl
      | deadAnimalMilk src | maleAnimalMilk src =>
        cases src with
        | behemahTehorah sp sh => cases sp <;> cases sh <;> rfl
        | behemahTemeah => rfl
        | chayahTehorah sh => cases sh <;> rfl
        | human => rfl
      | rawWheyNesiuvai | boiledClearWheyWater | stomachMilkTzalul
      | stomachMilkKarush | pareveSubstitute => rfl
    | cooked m =>
      cases m <;> cases liq with
      | liveAnimalMilk src b => cases b <;> cases src with
        | behemahTehorah sp sh => cases sp <;> cases sh <;> rfl
        | behemahTemeah => rfl
        | chayahTehorah sh => cases sh <;> rfl
        | human => rfl
      | deadAnimalMilk src | maleAnimalMilk src =>
        cases src with
        | behemahTehorah sp sh => cases sp <;> cases sh <;> rfl
        | behemahTemeah => rfl
        | chayahTehorah sh => cases sh <;> rfl
        | human => rfl
      | rawWheyNesiuvai | boiledClearWheyWater | stomachMilkTzalul
      | stomachMilkKarush | pareveSubstitute => rfl

/-- **Adversarial Safety Invariant:** Consuming milk of a non-kosher mammal (`live`, `dead`, or `male`)
ALWAYS evaluates to `.assur .doraisa`. -/
theorem nonKosher_live_milk_assur_doraisa (isMom : Bool) (st : MixtureState) :
    (evalMilkBasicKashrus (.liveAnimalMilk .behemahTemeah isMom) (.eat st)).floorRuling =
      .assur .doraisa := by
  cases isMom <;> cases st with
  | cold => rfl
  | cooked m => cases m <;> rfl

/-- **Adversarial Safety Invariant:** Post-mortem or male milk of a non-kosher mammal ALSO
ALWAYS evaluates to `.assur .doraisa` when eaten. -/
theorem nonKosher_dead_and_male_milk_assur_doraisa (st : MixtureState) :
    (evalMilkBasicKashrus (.deadAnimalMilk .behemahTemeah) (.eat st)).floorRuling = .assur .doraisa ∧
    (evalMilkBasicKashrus (.maleAnimalMilk .behemahTemeah) (.eat st)).floorRuling = .assur .doraisa := by
  cases st with
  | cold => exact ⟨rfl, rfl⟩
  | cooked m => cases m <;> exact ⟨rfl, rfl⟩

/-- **SA YD 81:1 *Treifah* & *Neveilah* Milk Safety Invariant:** Consuming milk of a *treifah* or
*neveilah* kosher cow/sheep/goat or wild game ALWAYS evaluates to `.assur .doraisa`. -/
theorem treifah_and_neveilah_milk_assur_doraisa (s : KosherLivestock) (isMom : Bool) (st : MixtureState) :
    (evalMilkBasicKashrus (.liveAnimalMilk (.behemahTehorah s .treifah) isMom) (.eat st)).floorRuling = .assur .doraisa ∧
    (evalMilkBasicKashrus (.liveAnimalMilk (.behemahTehorah s .neveilah) isMom) (.eat st)).floorRuling = .assur .doraisa ∧
    (evalMilkBasicKashrus (.liveAnimalMilk (.chayahTehorah .treifah) isMom) (.eat st)).floorRuling = .assur .doraisa ∧
    (evalMilkBasicKashrus (.liveAnimalMilk (.chayahTehorah .neveilah) isMom) (.eat st)).floorRuling = .assur .doraisa := by
  cases s <;> cases isMom <;> cases st with
  | cold => exact ⟨rfl, rfl, rfl, rfl⟩
  | cooked m => cases m <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **SA YD 81:1 *Treifah* Milk Safety Invariant (backwards-compatible name):** Consuming milk of a
*treifah* kosher cow ALWAYS evaluates to `.assur .doraisa`. -/
theorem treifah_cow_milk_assur_doraisa (s : KosherLivestock) (isMom : Bool) (st : MixtureState) :
    (evalMilkBasicKashrus (.liveAnimalMilk (.behemahTehorah s .treifah) isMom) (.eat st)).floorRuling =
      .assur .doraisa :=
  (treifah_and_neveilah_milk_assur_doraisa s isMom st).1

/-- **Fine-Grained Severity Theorem (Non-Kosher Milk = *Lav*):** Consuming non-kosher mammal milk
records the `.doraisa .lav` rung (`SA.YD.81.1`). -/
theorem deriveMilkBasicKashrus_nonKosher_is_lav (isMom : Bool) (st : MixtureState) :
    (deriveMilkBasicKashrus (.liveAnimalMilk .behemahTemeah isMom) (.eat st)).2.findings =
      [⟨.maachalosAsuros, .doraisa .lav, anchorYD81NonKosherMilk⟩] := rfl

/-- **SA YD 81:7 Invariant:** Expressed human milk has no baseline *Ma'achalos Asuros* prohibition
(YD 87:4 *Mar'is Ayin* with meat is evaluated separately). -/
theorem human_milk_no_baseline_issur (isMom : Bool) (st : MixtureState) :
    (evalMilkBasicKashrus (.liveAnimalMilk .human isMom) (.eat st)).floorRuling = .mutar := by
  cases isMom <;> cases st with
  | cold => rfl
  | cooked m => cases m <;> rfl

end HalachaLib.YorehDeah.Siman81
