import HalachaLib.Spec.YorehDeah.Siman66
import HalachaLib.Text.YorehDeah.Siman66

/-!
# `HalachaLib.Proofs.YorehDeah.Siman66` — Constructive Derivations & Safety Theorems (SA & Rema YD 66:1, 9–10)

Proof-carrying `Type`-valued derivations (`BloodEatingDeriv`), fine-grained *Kares* severity,
exact soundness against `evalBloodEatingVerdict`, and *Mar'is Ayin* / safety theorems for SA & Rema YD 66.
-/

namespace HalachaLib.YorehDeah.Siman66

open HalachaLib

attribute [simp]
  isBloodPortion Seif01.seif_66_1_animalBlood Seif01.hasTorahBloodProhibition
  Seif09.isFishOrLocustBlood Seif10.seif_66_10_humanBlood Seif10.isSeparatedHumanBlood
  evalBloodEating BloodEatingOutcome.toScopedVerdict

/-! ## 1. Constructive `Type`-Valued Derivation (`BloodEatingDeriv`) -/

/-- Constructive `Type`-valued derivation of blood eating under SA & Rema YD 66:1, 9–10. -/
inductive BloodEatingDeriv (m : MeatPortion) (isInMixture : Bool) : ScopedVerdict → Type where
  | not_blood
      (h_not_blood : isBloodPortion m = false) :
      BloodEatingDeriv m isInMixture (.notApplicable .dam anchorYD66NotBlood.toCitation)
  | torah_blood_kares
      (h_dam : hasTorahBloodProhibition m = true) :
      BloodEatingDeriv m isInMixture (.applies .dam .doraisa anchorYD66TorahDam.toCitation)
  | fish_or_locust_blood_excluded
      (h_fish : isFishOrLocustBlood m = true) :
      BloodEatingDeriv m isInMixture (.notApplicable .dam anchorYD66FishLocustBlood.toCitation)
  | human_blood_standalone_maris_ayin
      (h_human : m = .human .blood)
      (h_standalone : isInMixture = false) :
      BloodEatingDeriv m isInMixture (.applies .marisAyin .derabanan anchorYD66HumanBlood.toCitation)
  | human_blood_in_mixture_permitted
      (h_human : m = .human .blood)
      (h_mix : isInMixture = true) :
      BloodEatingDeriv m isInMixture (.notApplicable .marisAyin anchorYD66HumanBloodInMixture.toCitation)

def BloodEatingDeriv.findings {m : MeatPortion} {isInMixture : Bool} {v : ScopedVerdict} :
    BloodEatingDeriv m isInMixture v → List IssurFinding
  | .not_blood _                       => []
  | .torah_blood_kares _               => [⟨.dam, .doraisa .kares, anchorYD66TorahDam⟩]
  | .fish_or_locust_blood_excluded _   => []
  | .human_blood_standalone_maris_ayin _ _ => [⟨.marisAyin, .derabanan, anchorYD66HumanBlood⟩]
  | .human_blood_in_mixture_permitted _ _  => []

def BloodEatingDeriv.toDerivationNode {m : MeatPortion} {isInMixture : Bool} {v : ScopedVerdict}
    (actLabel : String := "Eating") : BloodEatingDeriv m isInMixture v → DerivationNode
  | .not_blood _ =>
    .node "YD66.1.not_blood"
      "Non-blood anatomical part is not governed by Hilchos Dam -> Not Applicable"
      anchorYD66NotBlood
      [("meat", m.pretty), ("action", actLabel)] [] []
  | .torah_blood_kares _ =>
    .node "YD66.1.torah_blood_kares"
      "Eating blood of mammal/game/poultry -> ASSUR (D'Oraisa — Kares)"
      anchorYD66TorahDam
      [("meat", m.pretty), ("action", actLabel), ("severity", "D'Oraisa — Kares")] [] []
  | .fish_or_locust_blood_excluded _ =>
    .node "YD66.9.fish_or_locust_blood_excluded"
      "Fish/locust blood is excluded from Torah Dam -> Not Applicable (Torah Dam)"
      anchorYD66FishLocustBlood
      [("meat", m.pretty), ("action", actLabel)] [] []
  | .human_blood_standalone_maris_ayin _ _ =>
    .node "YD66.10.human_blood_standalone_maris_ayin"
      "Eating standalone separated human blood -> ASSUR (D'Rabbanan — Mar'is Ayin)"
      anchorYD66HumanBlood
      [("meat", m.pretty), ("action", actLabel), ("inMixture", "false")] [] []
  | .human_blood_in_mixture_permitted _ _ =>
    .node "YD66.10.human_blood_in_mixture_permitted"
      "Human blood in a food/liquid mixture does not forbid its mixture (Rema YD 66:10, אינו אוסר תערובתו) -> Not Applicable"
      anchorYD66HumanBloodInMixture
      [("meat", m.pretty), ("action", actLabel), ("inMixture", "true")] [] []

/-- Exhaustive constructive deriver for SA & Rema YD 66 blood eating (Rule A exhaustive, zero wildcards). -/
def deriveBloodEating (m : MeatPortion) (isInMixture : Bool := false) :
    Σ v : ScopedVerdict, BloodEatingDeriv m isInMixture v :=
  match m with
  | .behemahTehorah sp part st =>
    match sp, part, st with
    | .shor, .blood, .kosher | .shor, .blood, .neveilah | .shor, .blood, .treifah
    | .seh,  .blood, .kosher | .seh,  .blood, .neveilah | .seh,  .blood, .treifah
    | .ez,   .blood, .kosher | .ez,   .blood, .neveilah | .ez,   .blood, .treifah =>
      ⟨_, .torah_blood_kares rfl⟩
    | .shor, .flesh, .kosher | .shor, .flesh, .neveilah | .shor, .flesh, .treifah
    | .seh,  .flesh, .kosher | .seh,  .flesh, .neveilah | .seh,  .flesh, .treifah
    | .ez,   .flesh, .kosher | .ez,   .flesh, .neveilah | .ez,   .flesh, .treifah
    | .shor, .shalilFetus, .kosher | .shor, .shalilFetus, .neveilah | .shor, .shalilFetus, .treifah
    | .seh,  .shalilFetus, .kosher | .seh,  .shalilFetus, .neveilah | .seh,  .shalilFetus, .treifah
    | .ez,   .shalilFetus, .kosher | .ez,   .shalilFetus, .neveilah | .ez,   .shalilFetus, .treifah
    | .shor, .nonFleshStructural, .kosher | .shor, .nonFleshStructural, .neveilah | .shor, .nonFleshStructural, .treifah
    | .seh,  .nonFleshStructural, .kosher | .seh,  .nonFleshStructural, .neveilah | .seh,  .nonFleshStructural, .treifah
    | .ez,   .nonFleshStructural, .kosher | .ez,   .nonFleshStructural, .neveilah | .ez,   .nonFleshStructural, .treifah =>
      ⟨_, .not_blood rfl⟩
  | .behemahTemeah part =>
    match part with
    | .blood => ⟨_, .torah_blood_kares rfl⟩
    | .flesh | .shalilFetus | .nonFleshStructural => ⟨_, .not_blood rfl⟩
  | .chayahTehorah part st =>
    match part, st with
    | .blood, .kosher | .blood, .neveilah | .blood, .treifah => ⟨_, .torah_blood_kares rfl⟩
    | .flesh, .kosher | .flesh, .neveilah | .flesh, .treifah
    | .shalilFetus, .kosher | .shalilFetus, .neveilah | .shalilFetus, .treifah
    | .nonFleshStructural, .kosher | .nonFleshStructural, .neveilah | .nonFleshStructural, .treifah =>
      ⟨_, .not_blood rfl⟩
  | .ofTahor part st =>
    match part, st with
    | .blood, .kosher | .blood, .neveilah | .blood, .treifah => ⟨_, .torah_blood_kares rfl⟩
    | .flesh, .kosher | .flesh, .neveilah | .flesh, .treifah
    | .eggFinished, .kosher | .eggFinished, .neveilah | .eggFinished, .treifah
    | .eggUnfinishedYolkOnly, .kosher | .eggUnfinishedYolkOnly, .neveilah | .eggUnfinishedYolkOnly, .treifah
    | .eggUnlaid _, .kosher | .eggUnlaid _, .neveilah | .eggUnlaid _, .treifah =>
      ⟨_, .not_blood rfl⟩
  | .dagTahor part =>
    match part with
    | .blood => ⟨_, .fish_or_locust_blood_excluded rfl⟩
    | .flesh => ⟨_, .not_blood rfl⟩
  | .chagavTahor part =>
    match part with
    | .blood => ⟨_, .fish_or_locust_blood_excluded rfl⟩
    | .flesh => ⟨_, .not_blood rfl⟩
  | .human part =>
    match part with
    | .flesh => ⟨_, .not_blood rfl⟩
    | .blood =>
      match isInMixture with
      | false => ⟨_, .human_blood_standalone_maris_ayin rfl rfl⟩
      | true  => ⟨_, .human_blood_in_mixture_permitted rfl rfl⟩

/-! ## 2. Kernel-Checked Soundness, Severity & Safety Theorems -/

/-- **Exact Soundness Theorem:** `deriveBloodEating` agrees identically with `evalBloodEatingVerdict`. -/
theorem deriveBloodEating_eq_eval (m : MeatPortion) (isInMixture : Bool) :
    (deriveBloodEating m isInMixture).1 = evalBloodEatingVerdict m isInMixture := by
  cases m with
  | behemahTehorah sp p st => cases sp <;> cases p <;> cases st <;> rfl
  | behemahTemeah p        => cases p <;> rfl
  | chayahTehorah p st     => cases p <;> cases st <;> rfl
  | ofTahor p st           => cases p <;> cases st <;> rfl
  | dagTahor p             => cases p <;> rfl
  | chagavTahor p          => cases p <;> rfl
  | human p                => cases p <;> cases isInMixture <;> rfl

/-- **Fine-Grained Severity Theorem (*Dam* = *Kares*):** Every Torah blood portion produces
an `IssurFinding` at the `.doraisa .kares` rung (strictly stricter than a *Lav*). -/
theorem deriveBloodEating_dam_is_kares (m : MeatPortion) (isInMixture : Bool)
    (h : hasTorahBloodProhibition m = true) :
    (deriveBloodEating m isInMixture).2.findings = [⟨.dam, .doraisa .kares, anchorYD66TorahDam⟩] := by
  cases m with
  | behemahTehorah sp p st => cases sp <;> cases p <;> cases st <;> simp at h <;> rfl
  | behemahTemeah p        => cases p <;> simp at h <;> rfl
  | chayahTehorah p st     => cases p <;> cases st <;> simp at h <;> rfl
  | ofTahor p st           => cases p <;> cases st <;> simp at h <;> rfl
  | dagTahor p             => cases p <;> simp at h
  | chagavTahor p          => cases p <;> simp at h
  | human p                => cases p <;> simp at h

/-- **Torah *Dam* Characterization:** `hasTorahBloodProhibition m = true` iff eating `m`
under Siman 66 evaluates to `.assur .doraisa` (regardless of `isInMixture`). -/
theorem hasTorahBloodProhibition_iff_doraisa (m : MeatPortion) (isInMixture : Bool) :
    hasTorahBloodProhibition m = true ↔ (evalBloodEatingVerdict m isInMixture).floorRuling = .assur .doraisa := by
  cases m with
  | behemahTehorah sp p st => cases sp <;> cases p <;> cases st <;> simp [evalBloodEatingVerdict, ScopedVerdict.floorRuling]
  | behemahTemeah p        => cases p <;> simp [evalBloodEatingVerdict, ScopedVerdict.floorRuling]
  | chayahTehorah p st     => cases p <;> cases st <;> simp [evalBloodEatingVerdict, ScopedVerdict.floorRuling]
  | ofTahor p st           => cases p <;> cases st <;> simp [evalBloodEatingVerdict, ScopedVerdict.floorRuling]
  | dagTahor p             => cases p <;> simp [evalBloodEatingVerdict, ScopedVerdict.floorRuling]
  | chagavTahor p          => cases p <;> simp [evalBloodEatingVerdict, ScopedVerdict.floorRuling]
  | human p                => cases p <;> cases isInMixture <;> simp [evalBloodEatingVerdict, ScopedVerdict.floorRuling]

/-- **SA & Rema YD 66:10 Invariant (Human Blood):**
Separated standalone human blood (`isInMixture = false`) is `ASSUR (D'Rabbanan)` (*Mar'is Ayin*, SA 66:10),
whereas human blood mixed into food/liquid (`isInMixture = true`) does NOT forbid its mixture
(*אינו אוסר תערובתו*, Rema 66:10). -/
theorem human_blood_standalone_assur_and_mixture_mutar :
    (evalBloodEatingVerdict (.human .blood) false).floorRuling = .assur .derabanan ∧
    (evalBloodEatingVerdict (.human .blood) true).floorRuling = .mutar :=
  ⟨rfl, rfl⟩

/-- **Adversarial Safety Invariant:** Separated standalone human blood NEVER evaluates to `.mutar`. -/
theorem human_blood_standalone_never_mutar :
    (evalBloodEatingVerdict (.human .blood) false).floorRuling = .assur .derabanan := rfl

/-- **Cross-Torah YD 66:9 Verification:** Fish blood in a dish without scales
is `ASSUR (D'Rabbanan)` (*Mar'is Ayin*), and visible scales resolve it to `MUTAR`. -/
theorem fish_blood_scales_heker_resolves_maris_ayin
    [MarisAyinOnDerabananRule] :
    (evalSiman66FishBloodInDish false).floorRuling = .assur .derabanan ∧
    (evalSiman66FishBloodInDish true).floorRuling = .mutar := by
  simp [evalSiman66FishBloodInDish, Seif09.seif_66_9_fishBloodInDish,
        applyMarisAyin, ScopedVerdict.floorRuling]

end HalachaLib.YorehDeah.Siman66
