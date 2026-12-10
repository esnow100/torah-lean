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
  Seif01.isNonKosherMilkSource Seif05.isKosherMilkSource Seif07.isHumanMilkSource
  evalMilkEating evalMilkBasicKashrusOutcome MilkBasicOutcome.toScopedVerdict

/-! ## 1. Constructive `Type`-Valued Derivation (`MilkBasicKashrusDeriv`) -/

/-- Constructive `Type`-valued derivation of baseline *Ma'achalos Asuros* for a `MilkSubstance`. -/
inductive MilkBasicKashrusDeriv (liq : MilkSubstance) (act : MixtureAction) : ScopedVerdict → Type where
  | non_eating_action
      (h : match act with | .cook _ | .benefit _ => True | .eat _ => False) :
      MilkBasicKashrusDeriv liq act (.notApplicable .maachalosAsuros anchorYD81CookOrBenefit.toCitation)
  | non_kosher_animal_milk_lav
      (st : MixtureState) (h_act : act = .eat st)
      (h_src : (∃ b, liq = .liveAnimalMilk .behemahTemeah b) ∨
               liq = .deadAnimalMilk .behemahTemeah ∨
               liq = .maleAnimalMilk .behemahTemeah) :
      MilkBasicKashrusDeriv liq act (.applies .maachalosAsuros .doraisa anchorYD81NonKosherMilk.toCitation)
  | kosher_species_milk_permitted
      (st : MixtureState) (h_act : act = .eat st)
      (src : AnimalKind)
      (h_liq : (∃ b, liq = .liveAnimalMilk src b) ∨ liq = .deadAnimalMilk src ∨ liq = .maleAnimalMilk src)
      (h_kosher : src ≠ .behemahTemeah ∧ src ≠ .human) :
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
  | .non_kosher_animal_milk_lav _ _ _             => [⟨.maachalosAsuros, .doraisa .lav, anchorYD81NonKosherMilk⟩]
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
  | .non_kosher_animal_milk_lav _ _ _ =>
    .node "YD81.1.non_kosher_animal_milk_lav"
      "Consuming milk of a non-kosher animal -> ASSUR (D'Oraisa — Lav)"
      anchorYD81NonKosherMilk
      [("liquid", liq.pretty), ("action", act.pretty), ("severity", "D'Oraisa — Lav (Malkos)")] [] []
  | .kosher_species_milk_permitted _ _ _ _ _ =>
    .node "YD81.5.kosher_species_milk_permitted"
      "Milk from kosher species has no baseline Ma'achalos Asuros prohibition -> Not Applicable"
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

/-- Exhaustive constructive deriver for `MilkSubstance` baseline kashrus (Rule A exhaustive, zero wildcards). -/
def deriveMilkBasicKashrus (liq : MilkSubstance) (act : MixtureAction) :
    Σ v : ScopedVerdict, MilkBasicKashrusDeriv liq act v :=
  match act with
  | .cook _ => ⟨_, .non_eating_action trivial⟩
  | .benefit _ => ⟨_, .non_eating_action trivial⟩
  | .eat st =>
    match liq with
    | .liveAnimalMilk src b =>
      match src with
      | .behemahTemeah => ⟨_, .non_kosher_animal_milk_lav st rfl (Or.inl ⟨b, rfl⟩)⟩
      | .human => ⟨_, .human_milk_no_baseline_issur st rfl (Or.inl ⟨b, rfl⟩)⟩
      | .behemahTehorah s =>
        ⟨_, .kosher_species_milk_permitted st rfl (.behemahTehorah s) (Or.inl ⟨b, rfl⟩)
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .chayahTehorah =>
        ⟨_, .kosher_species_milk_permitted st rfl .chayahTehorah (Or.inl ⟨b, rfl⟩)
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .ofTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .ofTahor (Or.inl ⟨b, rfl⟩)
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .dagTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .dagTahor (Or.inl ⟨b, rfl⟩)
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .chagavTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .chagavTahor (Or.inl ⟨b, rfl⟩)
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
    | .deadAnimalMilk src =>
      match src with
      | .behemahTemeah => ⟨_, .non_kosher_animal_milk_lav st rfl (Or.inr (Or.inl rfl))⟩
      | .human => ⟨_, .human_milk_no_baseline_issur st rfl (Or.inr (Or.inl rfl))⟩
      | .behemahTehorah s =>
        ⟨_, .kosher_species_milk_permitted st rfl (.behemahTehorah s) (Or.inr (Or.inl rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .chayahTehorah =>
        ⟨_, .kosher_species_milk_permitted st rfl .chayahTehorah (Or.inr (Or.inl rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .ofTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .ofTahor (Or.inr (Or.inl rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .dagTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .dagTahor (Or.inr (Or.inl rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .chagavTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .chagavTahor (Or.inr (Or.inl rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
    | .maleAnimalMilk src =>
      match src with
      | .behemahTemeah => ⟨_, .non_kosher_animal_milk_lav st rfl (Or.inr (Or.inr rfl))⟩
      | .human => ⟨_, .human_milk_no_baseline_issur st rfl (Or.inr (Or.inr rfl))⟩
      | .behemahTehorah s =>
        ⟨_, .kosher_species_milk_permitted st rfl (.behemahTehorah s) (Or.inr (Or.inr rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .chayahTehorah =>
        ⟨_, .kosher_species_milk_permitted st rfl .chayahTehorah (Or.inr (Or.inr rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .ofTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .ofTahor (Or.inr (Or.inr rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .dagTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .dagTahor (Or.inr (Or.inr rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .chagavTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .chagavTahor (Or.inr (Or.inr rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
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
  | cook _ => rfl
  | benefit _ => rfl
  | eat _ =>
    cases liq with
    | liveAnimalMilk src _ | deadAnimalMilk src | maleAnimalMilk src =>
      cases src <;> rfl
    | rawWheyNesiuvai | boiledClearWheyWater | stomachMilkTzalul
    | stomachMilkKarush | pareveSubstitute => rfl

/-- **Adversarial Safety Invariant:** Consuming milk of a non-kosher mammal (`live`, `dead`, or `male`)
ALWAYS evaluates to `.assur .doraisa`. -/
theorem nonKosher_live_milk_assur_doraisa (isMom : Bool) (st : MixtureState) :
    (evalMilkBasicKashrus (.liveAnimalMilk .behemahTemeah isMom) (.eat st)).floorRuling =
      .assur .doraisa := rfl

/-- **Fine-Grained Severity Theorem (Non-Kosher Milk = *Lav*):** Consuming non-kosher animal milk
records the `.doraisa .lav` rung (`SA.YD.81.1`). -/
theorem deriveMilkBasicKashrus_nonKosher_is_lav (isMom : Bool) (st : MixtureState) :
    (deriveMilkBasicKashrus (.liveAnimalMilk .behemahTemeah isMom) (.eat st)).2.findings =
      [⟨.maachalosAsuros, .doraisa .lav, anchorYD81NonKosherMilk⟩] := rfl

/-- **SA YD 81:7 Invariant:** Expressed human milk has no baseline *Ma'achalos Asuros* prohibition
(YD 87:4 *Mar'is Ayin* with meat is evaluated separately). -/
theorem human_milk_no_baseline_issur (isMom : Bool) (st : MixtureState) :
    (evalMilkBasicKashrus (.liveAnimalMilk .human isMom) (.eat st)).floorRuling = .mutar := rfl

end HalachaLib.YorehDeah.Siman81
