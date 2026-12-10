import HalachaLib.Spec.BasicKashrus
import HalachaLib.Text.BasicKashrus

/-!
# `HalachaLib.Proofs.BasicKashrus` — Constructive Derivations & Safety Theorems

Proof-carrying `Type`-valued derivations (`MeatBasicKashrusDeriv`,
`MilkBasicKashrusDeriv`), fine-grained *D'Oraisa* severity rungs (`kares`, `lav`,
`issurAseh`), exact soundness proofs against `HalachaLib.Spec.BasicKashrus`, and
adversarial safety invariants.
-/

namespace HalachaLib.Issurim

open HalachaLib

attribute [simp]
  evalMeatBasicKashrusOutcome evalMilkBasicKashrusOutcome
  Seif66_1_9_10.evalBloodEating Seif79_1.evalFleshEating Seif81_1_7.evalMilkEating
  MeatBasicOutcome.toScopedVerdict MilkBasicOutcome.toScopedVerdict

/-! ## Baseline Safety Theorems -/

/-- **Adversarial Safety Invariant:** Eating ANY human anatomical part (flesh,
blood, unlaid egg, etc.) NEVER evaluates to `.mutar` under `evalMeatBasicKashrus`. -/
theorem human_flesh_and_blood_never_mutar_to_eat
    (part : AnimalPart) (st : MixtureState) :
    (evalMeatBasicKashrus ⟨.human, part⟩ (.eat st)).floorRuling ≠ .mutar := by
  cases part <;> simp [evalMeatBasicKashrus, ScopedVerdict.floorRuling]

/-- **Adversarial Safety Invariant:** Eating ANY part of a non-kosher animal
(`behemahTemeah`) ALWAYS evaluates to `.assur .doraisa`. -/
theorem behemahTemeah_never_mutar_to_eat
    (part : AnimalPart) (st : MixtureState) :
    (evalMeatBasicKashrus ⟨.behemahTemeah, part⟩ (.eat st)).floorRuling = .assur .doraisa := by
  cases part <;> rfl

/-- **Cross-Torah YD 66:9 Verification:** Fish blood in a dish without scales
is `ASSUR (D'Rabbanan)` (*Mar'is Ayin*), and visible scales resolve it to `MUTAR`. -/
theorem fish_blood_scales_heker_resolves_maris_ayin
    [MarisAyinOnDerabananRule] :
    (evalSiman66FishBloodInDish false).floorRuling = .assur .derabanan ∧
    (evalSiman66FishBloodInDish true).floorRuling = .mutar := by
  simp [evalSiman66FishBloodInDish, Seif66_1_9_10.evalFishBloodInDishRuling,
        applyMarisAyin, ScopedVerdict.floorRuling]

/-! ## Constructive Derivations & Fine-Grained *D'Oraisa* Severity -/

/-- Constructive `Type`-valued derivation of baseline *Ma'achalos Asuros* & *Dam*
for a `MeatPortion`. Each constructor binds the exact `ScopedVerdict` to its
primary `SourceAnchor` and fine-grained `ProhibitionSeverity` rung. -/
inductive MeatBasicKashrusDeriv (m : MeatPortion) (act : MixtureAction) : ScopedVerdict → Type where
  | non_eating_action
      (h : match act with | .cook _ | .benefit _ => True | .eat _ => False) :
      MeatBasicKashrusDeriv m act (.notApplicable .maachalosAsuros anchorYD79CookOrBenefit.toCitation)
  | torah_blood_kares
      (st : MixtureState) (h_act : act = .eat st)
      (h_part : m.part = .blood) (h_dam : hasTorahBloodProhibition m.kind = true) :
      MeatBasicKashrusDeriv m act (.applies .dam .doraisa anchorYD66TorahDam.toCitation)
  | human_blood_maris_ayin
      (st : MixtureState) (h_act : act = .eat st)
      (h_part : m.part = .blood) (h_kind : m.kind = .human) :
      MeatBasicKashrusDeriv m act (.applies .marisAyin .derabanan anchorYD66HumanBlood.toCitation)
  | fish_or_locust_blood_excluded
      (st : MixtureState) (h_act : act = .eat st)
      (h_part : m.part = .blood)
      (h_kind : m.kind = .dagTahor ∨ m.kind = .chagavTahor) :
      MeatBasicKashrusDeriv m act (.notApplicable .dam anchorYD66FishLocustBlood.toCitation)
  | non_kosher_mammal_flesh_lav
      (st : MixtureState) (h_act : act = .eat st)
      (h_not_blood : m.part ≠ .blood) (h_kind : m.kind = .behemahTemeah) :
      MeatBasicKashrusDeriv m act (.applies .maachalosAsuros .doraisa anchorYD79NonKosherFlesh.toCitation)
  | human_flesh_issur_aseh
      (st : MixtureState) (h_act : act = .eat st)
      (h_not_blood : m.part ≠ .blood) (h_kind : m.kind = .human) :
      MeatBasicKashrusDeriv m act (.applies .maachalosAsuros .doraisa anchorYD79HumanFlesh.toCitation)
  | kosher_species_permitted
      (st : MixtureState) (h_act : act = .eat st)
      (h_not_blood : m.part ≠ .blood)
      (h_kosher : m.kind ≠ .behemahTemeah ∧ m.kind ≠ .human) :
      MeatBasicKashrusDeriv m act (.notApplicable .maachalosAsuros anchorYD79KosherSpecies.toCitation)

def MeatBasicKashrusDeriv.findings {m : MeatPortion} {act : MixtureAction} {v : ScopedVerdict} :
    MeatBasicKashrusDeriv m act v → List IssurFinding
  | .non_eating_action _                  => []
  | .torah_blood_kares _ _ _ _            => [⟨.dam, .doraisa .kares, anchorYD66TorahDam⟩]
  | .human_blood_maris_ayin _ _ _ _       => [⟨.marisAyin, .derabanan, anchorYD66HumanBlood⟩]
  | .fish_or_locust_blood_excluded _ _ _ _ => []
  | .non_kosher_mammal_flesh_lav _ _ _ _  => [⟨.maachalosAsuros, .doraisa .lav, anchorYD79NonKosherFlesh⟩]
  | .human_flesh_issur_aseh _ _ _ _       => [⟨.maachalosAsuros, .doraisa .issurAseh, anchorYD79HumanFlesh⟩]
  | .kosher_species_permitted _ _ _ _     => []

def MeatBasicKashrusDeriv.toDerivationNode {m : MeatPortion} {act : MixtureAction} {v : ScopedVerdict} :
    MeatBasicKashrusDeriv m act v → DerivationNode
  | .non_eating_action _ =>
    .node "BasicKashrus.meat.non_eating_action"
      "Baseline Ma'achalos Asuros & Dam do not apply to cooking or hana'ah -> Not Applicable"
      anchorYD79CookOrBenefit
      [("meat", m.pretty), ("action", act.pretty)] [] []
  | .torah_blood_kares _ _ _ _ =>
    .node "BasicKashrus.meat.torah_blood_kares"
      "Eating blood of mammal/game/poultry -> ASSUR (D'Oraisa — Kares)"
      anchorYD66TorahDam
      [("meat", m.pretty), ("action", act.pretty), ("severity", "D'Oraisa — Kares")] [] []
  | .human_blood_maris_ayin _ _ _ _ =>
    .node "BasicKashrus.meat.human_blood_maris_ayin"
      "Eating separated human blood -> ASSUR (D'Rabbanan — Mar'is Ayin)"
      anchorYD66HumanBlood
      [("meat", m.pretty), ("action", act.pretty)] [] []
  | .fish_or_locust_blood_excluded _ _ _ _ =>
    .node "BasicKashrus.meat.fish_or_locust_blood_excluded"
      "Fish/locust blood is excluded from Torah Dam -> Not Applicable (Torah Dam)"
      anchorYD66FishLocustBlood
      [("meat", m.pretty), ("action", act.pretty)] [] []
  | .non_kosher_mammal_flesh_lav _ _ _ _ =>
    .node "BasicKashrus.meat.non_kosher_mammal_flesh_lav"
      "Eating flesh/parts of a non-kosher mammal -> ASSUR (D'Oraisa — Lav)"
      anchorYD79NonKosherFlesh
      [("meat", m.pretty), ("action", act.pretty), ("severity", "D'Oraisa — Lav (Malkos)")] [] []
  | .human_flesh_issur_aseh _ _ _ _ =>
    .node "BasicKashrus.meat.human_flesh_issur_aseh"
      "Eating human flesh/parts -> ASSUR (D'Oraisa — Issur Aseh per Rambam)"
      anchorYD79HumanFlesh
      [("meat", m.pretty), ("action", act.pretty), ("severity", "D'Oraisa — Issur Aseh")] [] []
  | .kosher_species_permitted _ _ _ _ =>
    .node "BasicKashrus.meat.kosher_species_permitted"
      "Kosher species meat portion has no baseline Ma'achalos Asuros prohibition -> Not Applicable"
      anchorYD79KosherSpecies
      [("meat", m.pretty), ("action", act.pretty)] [] []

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
    .node "BasicKashrus.milk.non_eating_action"
      "Baseline Ma'achalos Asuros on milk does not forbid cooking or hana'ah -> Not Applicable"
      anchorYD81CookOrBenefit
      [("liquid", liq.pretty), ("action", act.pretty)] [] []
  | .non_kosher_animal_milk_lav _ _ _ =>
    .node "BasicKashrus.milk.non_kosher_animal_milk_lav"
      "Consuming milk of a non-kosher animal -> ASSUR (D'Oraisa — Lav)"
      anchorYD81NonKosherMilk
      [("liquid", liq.pretty), ("action", act.pretty), ("severity", "D'Oraisa — Lav (Malkos)")] [] []
  | .kosher_species_milk_permitted _ _ _ _ _ =>
    .node "BasicKashrus.milk.kosher_species_milk_permitted"
      "Milk from kosher species has no baseline Ma'achalos Asuros prohibition -> Not Applicable"
      anchorYD81KosherMilk
      [("liquid", liq.pretty), ("action", act.pretty)] [] []
  | .human_milk_no_baseline_issur _ _ _ =>
    .node "BasicKashrus.milk.human_milk_no_baseline_issur"
      "Expressed human milk has no baseline Ma'achalos Asuros prohibition -> Not Applicable (check YD 87:4 Mar'is Ayin separately)"
      anchorYD81HumanMilk
      [("liquid", liq.pretty), ("action", act.pretty)] [] []
  | .non_animal_or_derived_liquid_permitted _ _ _ =>
    .node "BasicKashrus.milk.non_animal_or_derived_liquid_permitted"
      "Liquid has no baseline Ma'achalos Asuros prohibition -> Not Applicable"
      anchorYD81NonAnimalLiquid
      [("liquid", liq.pretty), ("action", act.pretty)] [] []

/-- Exhaustive constructive deriver for `MeatPortion` baseline kashrus (zero wildcards). -/
def deriveMeatBasicKashrus (m : MeatPortion) (act : MixtureAction) :
    Σ v : ScopedVerdict, MeatBasicKashrusDeriv m act v :=
  match act with
  | .cook _ => ⟨_, .non_eating_action trivial⟩
  | .benefit _ => ⟨_, .non_eating_action trivial⟩
  | .eat st =>
    match m with
    | ⟨kind, part⟩ =>
      match part with
      | .blood =>
        match kind with
        | .behemahTehorah _ => ⟨_, .torah_blood_kares st rfl rfl rfl⟩
        | .behemahTemeah    => ⟨_, .torah_blood_kares st rfl rfl rfl⟩
        | .chayahTehorah    => ⟨_, .torah_blood_kares st rfl rfl rfl⟩
        | .ofTahor          => ⟨_, .torah_blood_kares st rfl rfl rfl⟩
        | .human            => ⟨_, .human_blood_maris_ayin st rfl rfl rfl⟩
        | .dagTahor         => ⟨_, .fish_or_locust_blood_excluded st rfl rfl (Or.inl rfl)⟩
        | .chagavTahor      => ⟨_, .fish_or_locust_blood_excluded st rfl rfl (Or.inr rfl)⟩
      | .flesh | .shalilFetus | .nonFleshStructural
      | .eggFinished | .eggUnfinishedYolkOnly | .eggUnlaid _ =>
        match kind with
        | .behemahTemeah =>
          ⟨_, .non_kosher_mammal_flesh_lav st rfl (fun h => nomatch h) rfl⟩
        | .human =>
          ⟨_, .human_flesh_issur_aseh st rfl (fun h => nomatch h) rfl⟩
        | .behemahTehorah _ | .chayahTehorah | .ofTahor | .dagTahor | .chagavTahor =>
          ⟨_, .kosher_species_permitted st rfl (fun h => nomatch h)
            (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩

/-- Exhaustive constructive deriver for `MilkSubstance` baseline kashrus (zero wildcards). -/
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

/-- Convert a `FoodMixture` baseline kashrus check into proof-carrying `CertifiedStep`s. -/
def deriveBasicKashrusSteps (mix : FoodMixture) (act : MixtureAction) : List CertifiedStep :=
  let dm := deriveMeatBasicKashrus mix.meat act
  let dl := deriveMilkBasicKashrus mix.liquid act
  [ { verdict := dm.1, findings := dm.2.findings, derivation := dm.2.toDerivationNode }
  , { verdict := dl.1, findings := dl.2.findings, derivation := dl.2.toDerivationNode } ]

/-- **Exact Soundness Theorem:** `deriveMeatBasicKashrus` agrees identically with `evalMeatBasicKashrus`. -/
theorem deriveMeatBasicKashrus_eq_eval (m : MeatPortion) (act : MixtureAction) :
    (deriveMeatBasicKashrus m act).1 = evalMeatBasicKashrus m act := by
  rcases m with ⟨kind, part⟩
  cases act with
  | cook _ => rfl
  | benefit _ => rfl
  | eat _ =>
    cases part <;> cases kind <;> rfl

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

/-- **Fine-Grained Severity Theorem (*Dam* = *Kares*):** Eating blood of a kosher cow
produces an `IssurFinding` at the `.doraisa .kares` rung (strictly stricter than a *Lav*). -/
theorem deriveMeatBasicKashrus_dam_is_kares (s : KosherLivestock) (st : MixtureState) :
    (deriveMeatBasicKashrus ⟨.behemahTehorah s, .blood⟩ (.eat st)).2.findings =
      [⟨.dam, .doraisa .kares, anchorYD66TorahDam⟩] := rfl

/-- **Fine-Grained Severity Theorem (Human Flesh = *Issur Aseh*):** Eating human flesh
records the Rambam `.doraisa .issurAseh` rung. -/
theorem deriveMeatBasicKashrus_human_is_issurAseh (st : MixtureState) :
    (deriveMeatBasicKashrus ⟨.human, .flesh⟩ (.eat st)).2.findings =
      [⟨.maachalosAsuros, .doraisa .issurAseh, anchorYD79HumanFlesh⟩] := rfl

end HalachaLib.Issurim
