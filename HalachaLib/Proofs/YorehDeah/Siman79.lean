import HalachaLib.Spec.YorehDeah.Siman79
import HalachaLib.Text.YorehDeah.Siman79

/-!
# `HalachaLib.Proofs.YorehDeah.Siman79` — Constructive Derivations & Safety Theorems (SA YD 79:1)

Proof-carrying `Type`-valued derivations (`FleshEatingDeriv`), fine-grained *Lav* / *Issur Aseh*
severity rungs, exact soundness against `evalFleshEatingVerdict`, and adversarial safety theorems
for SA YD 79:1 / Rambam *Ma'achalos Asuros* 2:3.
-/

namespace HalachaLib.YorehDeah.Siman79

open HalachaLib

attribute [simp]
  Seif01.evalFleshEating FleshEatingOutcome.toScopedVerdict

/-! ## 1. Constructive `Type`-Valued Derivation (`FleshEatingDeriv`) -/

/-- Constructive `Type`-valued derivation of non-blood flesh eating under SA YD 79:1. -/
inductive FleshEatingDeriv (k : AnimalKind) : ScopedVerdict → Type where
  | non_kosher_mammal_flesh_lav
      (h_kind : k = .behemahTemeah) :
      FleshEatingDeriv k (.applies .maachalosAsuros .doraisa anchorYD79NonKosherFlesh.toCitation)
  | neveilah_flesh_lav
      (s : KosherLivestock) (h_kind : k = .behemahTehorahNeveilah s) :
      FleshEatingDeriv k (.applies .maachalosAsuros .doraisa anchorYD79NeveilahFlesh.toCitation)
  | human_flesh_issur_aseh
      (h_kind : k = .human) :
      FleshEatingDeriv k (.applies .maachalosAsuros .doraisa anchorYD79HumanFlesh.toCitation)
  | kosher_species_permitted
      (h_kosher : k ≠ .behemahTemeah ∧ (∀ s, k ≠ .behemahTehorahNeveilah s) ∧ k ≠ .human) :
      FleshEatingDeriv k (.notApplicable .maachalosAsuros anchorYD79KosherSpecies.toCitation)

def FleshEatingDeriv.findings {k : AnimalKind} {v : ScopedVerdict} :
    FleshEatingDeriv k v → List IssurFinding
  | .non_kosher_mammal_flesh_lav _ => [⟨.maachalosAsuros, .doraisa .lav, anchorYD79NonKosherFlesh⟩]
  | .neveilah_flesh_lav _ _        => [⟨.maachalosAsuros, .doraisa .lav, anchorYD79NeveilahFlesh⟩]
  | .human_flesh_issur_aseh _      => [⟨.maachalosAsuros, .doraisa .issurAseh, anchorYD79HumanFlesh⟩]
  | .kosher_species_permitted _    => []

def FleshEatingDeriv.toDerivationNode {k : AnimalKind} {v : ScopedVerdict}
    (meatLabel : String := k.pretty) (actLabel : String := "Eating") :
    FleshEatingDeriv k v → DerivationNode
  | .non_kosher_mammal_flesh_lav _ =>
    .node "YD79.1.non_kosher_mammal_flesh_lav"
      "Eating flesh/parts of a non-kosher mammal -> ASSUR (D'Oraisa — Lav)"
      anchorYD79NonKosherFlesh
      [("meat", meatLabel), ("action", actLabel), ("severity", "D'Oraisa — Lav (Malkos)")] [] []
  | .neveilah_flesh_lav _ _ =>
    .node "YD79.1.neveilah_flesh_lav"
      "Eating flesh/parts of non-kosher-slaughtered kosher livestock (neveilah/treifah) -> ASSUR (D'Oraisa — Lav, Devarim 14:21)"
      anchorYD79NeveilahFlesh
      [("meat", meatLabel), ("action", actLabel), ("severity", "D'Oraisa — Lav (Malkos)")] [] []
  | .human_flesh_issur_aseh _ =>
    .node "YD79.1.human_flesh_issur_aseh"
      "Eating human flesh/parts -> ASSUR (D'Oraisa — Issur Aseh per Rambam)"
      anchorYD79HumanFlesh
      [("meat", meatLabel), ("action", actLabel), ("severity", "D'Oraisa — Issur Aseh")] [] []
  | .kosher_species_permitted _ =>
    .node "YD79.1.kosher_species_permitted"
      "Kosher species meat portion has no baseline Ma'achalos Asuros prohibition -> Not Applicable"
      anchorYD79KosherSpecies
      [("meat", meatLabel), ("action", actLabel)] [] []

/-- Exhaustive constructive deriver for SA YD 79:1 flesh eating (Rule A exhaustive, zero wildcards). -/
def deriveFleshEating (k : AnimalKind) : Σ v : ScopedVerdict, FleshEatingDeriv k v :=
  match k with
  | .behemahTemeah            => ⟨_, .non_kosher_mammal_flesh_lav rfl⟩
  | .behemahTehorahNeveilah s => ⟨_, .neveilah_flesh_lav s rfl⟩
  | .human                    => ⟨_, .human_flesh_issur_aseh rfl⟩
  | .behemahTehorah _ | .chayahTehorah | .ofTahor | .dagTahor | .chagavTahor =>
    ⟨_, .kosher_species_permitted
      (And.intro (fun h => by cases h) (And.intro (fun _ h => by cases h) (fun h => by cases h)))⟩

/-! ## 2. Kernel-Checked Soundness, Severity & Safety Theorems -/

/-- **Exact Soundness Theorem:** `deriveFleshEating` agrees identically with `evalFleshEatingVerdict`. -/
theorem deriveFleshEating_eq_eval (k : AnimalKind) :
    (deriveFleshEating k).1 = evalFleshEatingVerdict k := by
  cases k <;> rfl

/-- **Adversarial Safety Invariant:** Non-kosher mammal flesh ALWAYS evaluates to `.assur .doraisa`. -/
theorem behemahTemeah_flesh_assur_doraisa :
    (evalFleshEatingVerdict .behemahTemeah).floorRuling = .assur .doraisa := rfl

/-- **Adversarial Safety Invariant:** *Neveilah*/*treifah* kosher livestock flesh ALWAYS evaluates to `.assur .doraisa`. -/
theorem behemahTehorahNeveilah_flesh_assur_doraisa (s : KosherLivestock) :
    (evalFleshEatingVerdict (.behemahTehorahNeveilah s)).floorRuling = .assur .doraisa := rfl

/-- **Adversarial Safety Invariant:** Human flesh NEVER evaluates to `.mutar`. -/
theorem human_flesh_assur_doraisa :
    (evalFleshEatingVerdict .human).floorRuling = .assur .doraisa := rfl

/-- **Fine-Grained Severity Theorem (Non-Kosher Flesh = *Lav*):** Eating non-kosher mammal flesh
records the `.doraisa .lav` rung. -/
theorem deriveFleshEating_nonKosher_is_lav :
    (deriveFleshEating .behemahTemeah).2.findings =
      [⟨.maachalosAsuros, .doraisa .lav, anchorYD79NonKosherFlesh⟩] := rfl

/-- **Fine-Grained Severity Theorem (*Neveilah* Flesh = *Lav*):** Eating *neveilah* kosher livestock
flesh records the `.doraisa .lav` rung (`DEVARIM.14.21.neveilah`). -/
theorem deriveFleshEating_neveilah_is_lav (s : KosherLivestock) :
    (deriveFleshEating (.behemahTehorahNeveilah s)).2.findings =
      [⟨.maachalosAsuros, .doraisa .lav, anchorYD79NeveilahFlesh⟩] := rfl

/-- **Fine-Grained Severity Theorem (Human Flesh = *Issur Aseh*):** Eating human flesh
records the Rambam `.doraisa .issurAseh` rung. -/
theorem deriveFleshEating_human_is_issurAseh :
    (deriveFleshEating .human).2.findings =
      [⟨.maachalosAsuros, .doraisa .issurAseh, anchorYD79HumanFlesh⟩] := rfl

end HalachaLib.YorehDeah.Siman79
