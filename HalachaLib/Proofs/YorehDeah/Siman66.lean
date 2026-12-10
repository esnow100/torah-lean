import HalachaLib.Spec.YorehDeah.Siman66
import HalachaLib.Text.YorehDeah.Siman66

/-!
# `HalachaLib.Proofs.YorehDeah.Siman66` — Constructive Derivations & Safety Theorems (SA YD 66:1, 9–10)

Proof-carrying `Type`-valued derivations (`BloodEatingDeriv`), fine-grained *Kares* severity,
exact soundness against `evalBloodEatingVerdict`, and *Mar'is Ayin* / safety theorems for SA YD 66.
-/

namespace HalachaLib.YorehDeah.Siman66

open HalachaLib

attribute [simp]
  Seif01.hasTorahBloodProhibition Seif09.isFishOrLocustBlood Seif10.isSeparatedHumanBlood
  evalBloodEating BloodEatingOutcome.toScopedVerdict

/-! ## 1. Constructive `Type`-Valued Derivation (`BloodEatingDeriv`) -/

/-- Constructive `Type`-valued derivation of blood eating under SA YD 66:1, 9–10. -/
inductive BloodEatingDeriv (k : AnimalKind) : ScopedVerdict → Type where
  | torah_blood_kares
      (h_dam : hasTorahBloodProhibition k = true) :
      BloodEatingDeriv k (.applies .dam .doraisa anchorYD66TorahDam.toCitation)
  | human_blood_maris_ayin
      (h_kind : k = .human) :
      BloodEatingDeriv k (.applies .marisAyin .derabanan anchorYD66HumanBlood.toCitation)
  | fish_or_locust_blood_excluded
      (h_kind : k = .dagTahor ∨ k = .chagavTahor) :
      BloodEatingDeriv k (.notApplicable .dam anchorYD66FishLocustBlood.toCitation)

def BloodEatingDeriv.findings {k : AnimalKind} {v : ScopedVerdict} :
    BloodEatingDeriv k v → List IssurFinding
  | .torah_blood_kares _             => [⟨.dam, .doraisa .kares, anchorYD66TorahDam⟩]
  | .human_blood_maris_ayin _        => [⟨.marisAyin, .derabanan, anchorYD66HumanBlood⟩]
  | .fish_or_locust_blood_excluded _ => []

def BloodEatingDeriv.toDerivationNode {k : AnimalKind} {v : ScopedVerdict}
    (actLabel : String := "Eating") : BloodEatingDeriv k v → DerivationNode
  | .torah_blood_kares _ =>
    .node "YD66.1.torah_blood_kares"
      "Eating blood of mammal/game/poultry -> ASSUR (D'Oraisa — Kares)"
      anchorYD66TorahDam
      [("meat", (MeatPortion.mk k .blood).pretty), ("action", actLabel), ("severity", "D'Oraisa — Kares")] [] []
  | .human_blood_maris_ayin _ =>
    .node "YD66.10.human_blood_maris_ayin"
      "Eating separated human blood -> ASSUR (D'Rabbanan — Mar'is Ayin)"
      anchorYD66HumanBlood
      [("meat", (MeatPortion.mk k .blood).pretty), ("action", actLabel)] [] []
  | .fish_or_locust_blood_excluded _ =>
    .node "YD66.9.fish_or_locust_blood_excluded"
      "Fish/locust blood is excluded from Torah Dam -> Not Applicable (Torah Dam)"
      anchorYD66FishLocustBlood
      [("meat", (MeatPortion.mk k .blood).pretty), ("action", actLabel)] [] []

/-- Exhaustive constructive deriver for SA YD 66 blood eating (Rule A exhaustive, zero wildcards). -/
def deriveBloodEating (k : AnimalKind) : Σ v : ScopedVerdict, BloodEatingDeriv k v :=
  match k with
  | .behemahTehorah _         => ⟨_, .torah_blood_kares rfl⟩
  | .behemahTehorahNeveilah _ => ⟨_, .torah_blood_kares rfl⟩
  | .behemahTemeah            => ⟨_, .torah_blood_kares rfl⟩
  | .chayahTehorah            => ⟨_, .torah_blood_kares rfl⟩
  | .ofTahor                  => ⟨_, .torah_blood_kares rfl⟩
  | .human                    => ⟨_, .human_blood_maris_ayin rfl⟩
  | .dagTahor                 => ⟨_, .fish_or_locust_blood_excluded (Or.inl rfl)⟩
  | .chagavTahor              => ⟨_, .fish_or_locust_blood_excluded (Or.inr rfl)⟩

/-! ## 2. Kernel-Checked Soundness, Severity & Safety Theorems -/

/-- **Exact Soundness Theorem:** `deriveBloodEating` agrees identically with `evalBloodEatingVerdict`. -/
theorem deriveBloodEating_eq_eval (k : AnimalKind) :
    (deriveBloodEating k).1 = evalBloodEatingVerdict k := by
  cases k <;> rfl

/-- **Fine-Grained Severity Theorem (*Dam* = *Kares*):** Every Torah blood species produces
an `IssurFinding` at the `.doraisa .kares` rung (strictly stricter than a *Lav*). -/
theorem deriveBloodEating_dam_is_kares (k : AnimalKind) (h : hasTorahBloodProhibition k = true) :
    (deriveBloodEating k).2.findings = [⟨.dam, .doraisa .kares, anchorYD66TorahDam⟩] := by
  cases k <;> simp [hasTorahBloodProhibition] at h <;> rfl

/-- **Torah *Dam* Characterization:** `hasTorahBloodProhibition k = true` iff eating blood of `k`
evaluates to `.assur .doraisa`. -/
theorem hasTorahBloodProhibition_iff_doraisa (k : AnimalKind) :
    hasTorahBloodProhibition k = true ↔ (evalBloodEatingVerdict k).floorRuling = .assur .doraisa := by
  cases k <;> simp [hasTorahBloodProhibition, evalBloodEatingVerdict, ScopedVerdict.floorRuling]

/-- **Adversarial Safety Invariant:** Separated human blood NEVER evaluates to `.mutar`. -/
theorem human_blood_never_mutar :
    (evalBloodEatingVerdict .human).floorRuling = .assur .derabanan := rfl

/-- **Cross-Torah YD 66:9 Verification:** Fish blood in a dish without scales
is `ASSUR (D'Rabbanan)` (*Mar'is Ayin*), and visible scales resolve it to `MUTAR`. -/
theorem fish_blood_scales_heker_resolves_maris_ayin
    [MarisAyinOnDerabananRule] :
    (evalSiman66FishBloodInDish false).floorRuling = .assur .derabanan ∧
    (evalSiman66FishBloodInDish true).floorRuling = .mutar := by
  simp [evalSiman66FishBloodInDish, Seif09.evalFishBloodInDishRuling,
        applyMarisAyin, ScopedVerdict.floorRuling]

end HalachaLib.YorehDeah.Siman66
