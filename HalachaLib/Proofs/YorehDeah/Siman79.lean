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

/-- Constructive `Type`-valued derivation of non-blood flesh eating under SA YD 79:1 / Devarim 14:21 / Shemos 22:30. -/
inductive FleshEatingDeriv (k : AnimalKind) (st : ShechitaStatus) : ScopedVerdict → Type where
  | non_kosher_mammal_flesh_lav
      (h_kind : k = .behemahTemeah) :
      FleshEatingDeriv k st (.applies .maachalosAsuros .doraisa anchorYD79NonKosherFlesh.toCitation)
  | neveilah_flesh_lav
      (h_requires_shechita : (∃ s, k = .behemahTehorah s) ∨ k = .chayahTehorah ∨ k = .ofTahor)
      (h_st : st = .neveilah) :
      FleshEatingDeriv k st (.applies .maachalosAsuros .doraisa anchorYD79NeveilahFlesh.toCitation)
  | treifah_flesh_lav
      (h_requires_shechita : (∃ s, k = .behemahTehorah s) ∨ k = .chayahTehorah ∨ k = .ofTahor)
      (h_st : st = .treifah) :
      FleshEatingDeriv k st (.applies .maachalosAsuros .doraisa anchorYD79TreifahFlesh.toCitation)
  | human_flesh_issur_aseh
      (h_kind : k = .human) :
      FleshEatingDeriv k st (.applies .maachalosAsuros .doraisa anchorYD79HumanFlesh.toCitation)
  | kosher_species_permitted
      (h_ok : (k = .dagTahor ∨ k = .chagavTahor) ∨
              (st = .kosher ∧ k ≠ .behemahTemeah ∧ k ≠ .human)) :
      FleshEatingDeriv k st (.notApplicable .maachalosAsuros anchorYD79KosherSpecies.toCitation)

def FleshEatingDeriv.findings {k : AnimalKind} {st : ShechitaStatus} {v : ScopedVerdict} :
    FleshEatingDeriv k st v → List IssurFinding
  | .non_kosher_mammal_flesh_lav _ => [⟨.maachalosAsuros, .doraisa .lav, anchorYD79NonKosherFlesh⟩]
  | .neveilah_flesh_lav _ _        => [⟨.maachalosAsuros, .doraisa .lav, anchorYD79NeveilahFlesh⟩]
  | .treifah_flesh_lav _ _         => [⟨.maachalosAsuros, .doraisa .lav, anchorYD79TreifahFlesh⟩]
  | .human_flesh_issur_aseh _      => [⟨.maachalosAsuros, .doraisa .issurAseh, anchorYD79HumanFlesh⟩]
  | .kosher_species_permitted _    => []

def FleshEatingDeriv.toDerivationNode {k : AnimalKind} {st : ShechitaStatus} {v : ScopedVerdict}
    (meatLabel : String := s!"{k.pretty}{st.suffix}") (actLabel : String := "Eating") :
    FleshEatingDeriv k st v → DerivationNode
  | .non_kosher_mammal_flesh_lav _ =>
    .node "YD79.1.non_kosher_mammal_flesh_lav"
      "Eating flesh/parts of a non-kosher mammal -> ASSUR (D'Oraisa — Lav)"
      anchorYD79NonKosherFlesh
      [("meat", meatLabel), ("action", actLabel), ("severity", "D'Oraisa — Lav (Malkos)")] [] []
  | .neveilah_flesh_lav _ _ =>
    .node "YD79.1.neveilah_flesh_lav"
      "Eating flesh/parts of a non-kosher-slaughtered kosher animal (neveilah) -> ASSUR (D'Oraisa — Lav, Devarim 14:21)"
      anchorYD79NeveilahFlesh
      [("meat", meatLabel), ("action", actLabel), ("severity", "D'Oraisa — Lav (Malkos)")] [] []
  | .treifah_flesh_lav _ _ =>
    .node "YD79.1.treifah_flesh_lav"
      "Eating flesh/parts of a treifah kosher animal -> ASSUR (D'Oraisa — Lav, Shemos 22:30)"
      anchorYD79TreifahFlesh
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
def deriveFleshEating (k : AnimalKind) (st : ShechitaStatus := .kosher) :
    Σ v : ScopedVerdict, FleshEatingDeriv k st v :=
  match k with
  | .behemahTemeah => ⟨_, .non_kosher_mammal_flesh_lav rfl⟩
  | .human         => ⟨_, .human_flesh_issur_aseh rfl⟩
  | .dagTahor      => ⟨_, .kosher_species_permitted (Or.inl (Or.inl rfl))⟩
  | .chagavTahor   => ⟨_, .kosher_species_permitted (Or.inl (Or.inr rfl))⟩
  | .behemahTehorah s =>
    match st with
    | .kosher   => ⟨_, .kosher_species_permitted (Or.inr ⟨rfl, (fun h => by cases h), (fun h => by cases h)⟩)⟩
    | .neveilah => ⟨_, .neveilah_flesh_lav (Or.inl ⟨s, rfl⟩) rfl⟩
    | .treifah  => ⟨_, .treifah_flesh_lav (Or.inl ⟨s, rfl⟩) rfl⟩
  | .chayahTehorah =>
    match st with
    | .kosher   => ⟨_, .kosher_species_permitted (Or.inr ⟨rfl, (fun h => by cases h), (fun h => by cases h)⟩)⟩
    | .neveilah => ⟨_, .neveilah_flesh_lav (Or.inr (Or.inl rfl)) rfl⟩
    | .treifah  => ⟨_, .treifah_flesh_lav (Or.inr (Or.inl rfl)) rfl⟩
  | .ofTahor =>
    match st with
    | .kosher   => ⟨_, .kosher_species_permitted (Or.inr ⟨rfl, (fun h => by cases h), (fun h => by cases h)⟩)⟩
    | .neveilah => ⟨_, .neveilah_flesh_lav (Or.inr (Or.inr rfl)) rfl⟩
    | .treifah  => ⟨_, .treifah_flesh_lav (Or.inr (Or.inr rfl)) rfl⟩

/-! ## 2. Kernel-Checked Soundness, Severity & Safety Theorems -/

/-- **Exact Soundness Theorem:** `deriveFleshEating` agrees identically with `evalFleshEatingVerdict`. -/
theorem deriveFleshEating_eq_eval (k : AnimalKind) (st : ShechitaStatus) :
    (deriveFleshEating k st).1 = evalFleshEatingVerdict k st := by
  cases k <;> cases st <;> rfl

/-- **Adversarial Safety Invariant:** Non-kosher mammal flesh ALWAYS evaluates to `.assur .doraisa`. -/
theorem behemahTemeah_flesh_assur_doraisa (st : ShechitaStatus) :
    (evalFleshEatingVerdict .behemahTemeah st).floorRuling = .assur .doraisa := rfl

/-- **Adversarial Safety Invariant:** *Neveilah* and *treifah* of kosher livestock, wild game, or
poultry ALWAYS evaluate to `.assur .doraisa`. -/
theorem neveilah_and_treifah_flesh_assur_doraisa (s : KosherLivestock) :
    (evalFleshEatingVerdict (.behemahTehorah s) .neveilah).floorRuling = .assur .doraisa ∧
    (evalFleshEatingVerdict (.behemahTehorah s) .treifah).floorRuling = .assur .doraisa ∧
    (evalFleshEatingVerdict .chayahTehorah .neveilah).floorRuling = .assur .doraisa ∧
    (evalFleshEatingVerdict .ofTahor .treifah).floorRuling = .assur .doraisa :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Adversarial Safety Invariant:** Human flesh NEVER evaluates to `.mutar`. -/
theorem human_flesh_assur_doraisa (st : ShechitaStatus) :
    (evalFleshEatingVerdict .human st).floorRuling = .assur .doraisa := rfl

/-- **Fine-Grained Severity Theorem (Non-Kosher Flesh = *Lav*):** Eating non-kosher mammal flesh
records the `.doraisa .lav` rung. -/
theorem deriveFleshEating_nonKosher_is_lav (st : ShechitaStatus) :
    (deriveFleshEating .behemahTemeah st).2.findings =
      [⟨.maachalosAsuros, .doraisa .lav, anchorYD79NonKosherFlesh⟩] := rfl

/-- **Fine-Grained Severity Theorem (*Neveilah* & *Treifah* Flesh = *Lav*):** Eating *neveilah* or
*treifah* kosher livestock flesh records `.doraisa .lav` (`DEVARIM.14.21.neveilah` / `SHEMOS.22.30.treifah`). -/
theorem deriveFleshEating_neveilah_treifah_is_lav (s : KosherLivestock) :
    (deriveFleshEating (.behemahTehorah s) .neveilah).2.findings =
      [⟨.maachalosAsuros, .doraisa .lav, anchorYD79NeveilahFlesh⟩] ∧
    (deriveFleshEating (.behemahTehorah s) .treifah).2.findings =
      [⟨.maachalosAsuros, .doraisa .lav, anchorYD79TreifahFlesh⟩] :=
  ⟨rfl, rfl⟩

/-- **Fine-Grained Severity Theorem (Human Flesh = *Issur Aseh*):** Eating human flesh
records the Rambam `.doraisa .issurAseh` rung. -/
theorem deriveFleshEating_human_is_issurAseh (st : ShechitaStatus) :
    (deriveFleshEating .human st).2.findings =
      [⟨.maachalosAsuros, .doraisa .issurAseh, anchorYD79HumanFlesh⟩] := rfl

end HalachaLib.YorehDeah.Siman79
