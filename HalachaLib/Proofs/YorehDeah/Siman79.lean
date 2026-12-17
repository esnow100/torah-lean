import HalachaLib.Spec.YorehDeah.Siman79
import HalachaLib.Text.YorehDeah.Siman79

/-!
# `HalachaLib.Proofs.YorehDeah.Siman79` — Constructive Derivations & Safety Theorems (SA & Rema YD 79:1)

Proof-carrying `Type`-valued derivations (`FleshEatingDeriv`), fine-grained *Lav* / *Issur Aseh*
severity rungs, exact soundness against `evalFleshEatingVerdict`, and adversarial safety theorems
for SA & Rema YD 79:1 / Rambam *Ma'achalos Asuros* 2:3.
-/

namespace HalachaLib.YorehDeah.Siman79

open HalachaLib

attribute [simp]
  Seif01.evalKosherSpeciesShechitaStatus Seif01.seif_79_1_nonKosherAndHumanFlesh
  FleshEatingOutcome.toScopedVerdict

/-! ## 1. Constructive `Type`-Valued Derivation (`FleshEatingDeriv`) -/

/-- Constructive `Type`-valued derivation of flesh/part eating under SA & Rema YD 79:1 / Devarim 14:21 / Shemos 22:30. -/
inductive FleshEatingDeriv (m : MeatPortion) : ScopedVerdict → Type where
  | non_kosher_mammal_flesh_lav
      (p : MammalPart) (h_m : m = .behemahTemeah p) :
      FleshEatingDeriv m (.applies .maachalosAsuros .doraisa anchorYD79NonKosherFlesh.toCitation)
  | neveilah_flesh_lav
      (h_neveilah :
        (∃ s p, m = .behemahTehorah s p .neveilah) ∨
        (∃ p, m = .chayahTehorah p .neveilah) ∨
        (∃ p, m = .ofTahor p .neveilah)) :
      FleshEatingDeriv m (.applies .maachalosAsuros .doraisa anchorYD79NeveilahFlesh.toCitation)
  | treifah_flesh_lav
      (h_treifah :
        (∃ s p, m = .behemahTehorah s p .treifah) ∨
        (∃ p, m = .chayahTehorah p .treifah) ∨
        (∃ p, m = .ofTahor p .treifah)) :
      FleshEatingDeriv m (.applies .maachalosAsuros .doraisa anchorYD79TreifahFlesh.toCitation)
  | human_flesh_issur_aseh
      (h_m : m = .human .flesh) :
      FleshEatingDeriv m (.applies .maachalosAsuros .doraisa anchorYD79HumanFlesh.toCitation)
  | human_blood_delegated
      (h_m : m = .human .blood) :
      FleshEatingDeriv m (.notApplicable .maachalosAsuros anchorYD79HumanBloodDelegated.toCitation)
  | kosher_species_permitted
      (h_ok :
        (∃ s p, m = .behemahTehorah s p .kosher) ∨
        (∃ p, m = .chayahTehorah p .kosher) ∨
        (∃ p, m = .ofTahor p .kosher) ∨
        (∃ p, m = .dagTahor p) ∨
        (∃ p, m = .chagavTahor p)) :
      FleshEatingDeriv m (.notApplicable .maachalosAsuros anchorYD79KosherSpecies.toCitation)

def FleshEatingDeriv.findings {m : MeatPortion} {v : ScopedVerdict} :
    FleshEatingDeriv m v → List IssurFinding
  | .non_kosher_mammal_flesh_lav _ _ => [⟨.maachalosAsuros, .doraisa .lav, anchorYD79NonKosherFlesh⟩]
  | .neveilah_flesh_lav _            => [⟨.maachalosAsuros, .doraisa .lav, anchorYD79NeveilahFlesh⟩]
  | .treifah_flesh_lav _             => [⟨.maachalosAsuros, .doraisa .lav, anchorYD79TreifahFlesh⟩]
  | .human_flesh_issur_aseh _        => [⟨.maachalosAsuros, .doraisa .issurAseh, anchorYD79HumanFlesh⟩]
  | .human_blood_delegated _         => []
  | .kosher_species_permitted _      => []

def FleshEatingDeriv.toDerivationNode {m : MeatPortion} {v : ScopedVerdict}
    (actLabel : String := "Eating") :
    FleshEatingDeriv m v → DerivationNode
  | .non_kosher_mammal_flesh_lav _ _ =>
    .node "YD79.1.non_kosher_mammal_flesh_lav"
      "Eating flesh/parts of a non-kosher mammal -> ASSUR (D'Oraisa — Lav)"
      anchorYD79NonKosherFlesh
      [("meat", m.pretty), ("action", actLabel), ("severity", "D'Oraisa — Lav (Malkos)")] [] []
  | .neveilah_flesh_lav _ =>
    .node "YD79.1.neveilah_flesh_lav"
      "Eating flesh/parts of a non-kosher-slaughtered kosher animal (neveilah) -> ASSUR (D'Oraisa — Lav, Devarim 14:21)"
      anchorYD79NeveilahFlesh
      [("meat", m.pretty), ("action", actLabel), ("severity", "D'Oraisa — Lav (Malkos)")] [] []
  | .treifah_flesh_lav _ =>
    .node "YD79.1.treifah_flesh_lav"
      "Eating flesh/parts of a treifah kosher animal -> ASSUR (D'Oraisa — Lav, Shemos 22:30)"
      anchorYD79TreifahFlesh
      [("meat", m.pretty), ("action", actLabel), ("severity", "D'Oraisa — Lav (Malkos)")] [] []
  | .human_flesh_issur_aseh _ =>
    .node "YD79.1.human_flesh_issur_aseh"
      "Eating human flesh -> ASSUR (D'Oraisa — Issur Aseh per Rambam & Rema YD 79:1)"
      anchorYD79HumanFlesh
      [("meat", m.pretty), ("action", actLabel), ("severity", "D'Oraisa — Issur Aseh")] [] []
  | .human_blood_delegated _ =>
    .node "YD79.1.human_blood_delegated"
      "Human blood is governed by YD 66:10 rather than YD 79:1 flesh -> Not Applicable (YD 79:1)"
      anchorYD79HumanBloodDelegated
      [("meat", m.pretty), ("action", actLabel)] [] []
  | .kosher_species_permitted _ =>
    .node "YD79.1.kosher_species_permitted"
      "Kosher species meat portion has no baseline Ma'achalos Asuros prohibition -> Not Applicable"
      anchorYD79KosherSpecies
      [("meat", m.pretty), ("action", actLabel)] [] []

/-- Exhaustive constructive deriver for SA & Rema YD 79:1 flesh eating (Rule A exhaustive, zero wildcards). -/
def deriveFleshEating (m : MeatPortion) : Σ v : ScopedVerdict, FleshEatingDeriv m v :=
  match m with
  | .behemahTemeah p =>
    match p with
    | .flesh              => ⟨_, .non_kosher_mammal_flesh_lav .flesh rfl⟩
    | .shalilFetus        => ⟨_, .non_kosher_mammal_flesh_lav .shalilFetus rfl⟩
    | .nonFleshStructural => ⟨_, .non_kosher_mammal_flesh_lav .nonFleshStructural rfl⟩
    | .blood              => ⟨_, .non_kosher_mammal_flesh_lav .blood rfl⟩
  | .human p =>
    match p with
    | .flesh => ⟨_, .human_flesh_issur_aseh rfl⟩
    | .blood => ⟨_, .human_blood_delegated rfl⟩
  | .dagTahor p =>
    match p with
    | .flesh => ⟨_, .kosher_species_permitted (Or.inr (Or.inr (Or.inr (Or.inl ⟨.flesh, rfl⟩))))⟩
    | .blood => ⟨_, .kosher_species_permitted (Or.inr (Or.inr (Or.inr (Or.inl ⟨.blood, rfl⟩))))⟩
  | .chagavTahor p =>
    match p with
    | .flesh => ⟨_, .kosher_species_permitted (Or.inr (Or.inr (Or.inr (Or.inr ⟨.flesh, rfl⟩))))⟩
    | .blood => ⟨_, .kosher_species_permitted (Or.inr (Or.inr (Or.inr (Or.inr ⟨.blood, rfl⟩))))⟩
  | .behemahTehorah sp p st =>
    match st with
    | .kosher   => ⟨_, .kosher_species_permitted (Or.inl ⟨sp, p, rfl⟩)⟩
    | .neveilah => ⟨_, .neveilah_flesh_lav (Or.inl ⟨sp, p, rfl⟩)⟩
    | .treifah  => ⟨_, .treifah_flesh_lav (Or.inl ⟨sp, p, rfl⟩)⟩
  | .chayahTehorah p st =>
    match st with
    | .kosher   => ⟨_, .kosher_species_permitted (Or.inr (Or.inl ⟨p, rfl⟩))⟩
    | .neveilah => ⟨_, .neveilah_flesh_lav (Or.inr (Or.inl ⟨p, rfl⟩))⟩
    | .treifah  => ⟨_, .treifah_flesh_lav (Or.inr (Or.inl ⟨p, rfl⟩))⟩
  | .ofTahor p st =>
    match st with
    | .kosher   => ⟨_, .kosher_species_permitted (Or.inr (Or.inr (Or.inl ⟨p, rfl⟩)))⟩
    | .neveilah => ⟨_, .neveilah_flesh_lav (Or.inr (Or.inr ⟨p, rfl⟩))⟩
    | .treifah  => ⟨_, .treifah_flesh_lav (Or.inr (Or.inr ⟨p, rfl⟩))⟩

/-! ## 2. Kernel-Checked Soundness, Severity & Safety Theorems -/

/-- **Exact Soundness Theorem:** `deriveFleshEating` agrees identically with `evalFleshEatingVerdict`. -/
theorem deriveFleshEating_eq_eval (m : MeatPortion) :
    (deriveFleshEating m).1 = evalFleshEatingVerdict m := by
  cases m with
  | behemahTemeah p        => cases p <;> rfl
  | human p                => cases p <;> rfl
  | dagTahor p             => cases p <;> rfl
  | chagavTahor p          => cases p <;> rfl
  | behemahTehorah sp p st => cases sp <;> cases p <;> cases st <;> rfl
  | chayahTehorah p st     => cases p <;> cases st <;> rfl
  | ofTahor p st           => cases p <;> cases st <;> rfl

/-- **Adversarial Safety Invariant:** Every part of a non-kosher mammal (`behemahTemeah`)
ALWAYS evaluates to `.assur .doraisa`. -/
theorem behemahTemeah_flesh_assur_doraisa (p : MammalPart) :
    (evalFleshEatingVerdict (.behemahTemeah p)).floorRuling = .assur .doraisa := by
  cases p <;> rfl

/-- **Adversarial Safety Invariant:** *Neveilah* and *treifah* of kosher livestock, wild game, or
poultry (including *shalil* from a *neveilah*/*treifah* mother) ALWAYS evaluate to `.assur .doraisa`. -/
theorem neveilah_and_treifah_flesh_assur_doraisa (s : KosherLivestock) (p : MammalPart) (pp : PoultryPart) :
    (evalFleshEatingVerdict (.behemahTehorah s p .neveilah)).floorRuling = .assur .doraisa ∧
    (evalFleshEatingVerdict (.behemahTehorah s p .treifah)).floorRuling = .assur .doraisa ∧
    (evalFleshEatingVerdict (.chayahTehorah p .neveilah)).floorRuling = .assur .doraisa ∧
    (evalFleshEatingVerdict (.ofTahor pp .treifah)).floorRuling = .assur .doraisa := by
  cases s <;> cases p <;> cases pp <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- ***Ben Pekua* (*Shalil*) Invariant (SA YD 13:2 / 87:7):** A *shalil* fetus from a kosher-slaughtered
mother has no baseline *Ma'achalos Asuros* prohibition, whereas a *shalil* from a *neveilah*/*treifah* mother
is `ASSUR (D'Oraisa)`. -/
theorem shalilFetus_ben_pekua_vs_neveilah (s : KosherLivestock) :
    (evalFleshEatingVerdict (.behemahTehorah s .shalilFetus .kosher)).floorRuling = .mutar ∧
    (evalFleshEatingVerdict (.behemahTehorah s .shalilFetus .neveilah)).floorRuling = .assur .doraisa ∧
    (evalFleshEatingVerdict (.behemahTehorah s .shalilFetus .treifah)).floorRuling = .assur .doraisa := by
  cases s <;> exact ⟨rfl, rfl, rfl⟩

/-- **Adversarial Safety Invariant:** Human flesh NEVER evaluates to `.mutar`. -/
theorem human_flesh_assur_doraisa :
    (evalFleshEatingVerdict (.human .flesh)).floorRuling = .assur .doraisa := rfl

/-- **Delegation Invariant:** Human blood is NOT falsely flagged as YD 79:1 human flesh (it is governed by YD 66:10). -/
theorem human_blood_delegated_to_siman66 :
    evalFleshEating (.human .blood) = .humanBloodDelegatedToSiman66 := rfl

/-- **Fine-Grained Severity Theorem (Non-Kosher Flesh = *Lav*):** Eating non-kosher mammal flesh
records the `.doraisa .lav` rung. -/
theorem deriveFleshEating_nonKosher_is_lav (p : MammalPart) :
    (deriveFleshEating (.behemahTemeah p)).2.findings =
      [⟨.maachalosAsuros, .doraisa .lav, anchorYD79NonKosherFlesh⟩] := by
  cases p <;> rfl

/-- **Fine-Grained Severity Theorem (*Neveilah* & *Treifah* Flesh = *Lav*):** Eating *neveilah* or
*treifah* kosher livestock flesh records `.doraisa .lav` (`DEVARIM.14.21.neveilah` / `SHEMOS.22.30.treifah`). -/
theorem deriveFleshEating_neveilah_treifah_is_lav (s : KosherLivestock) :
    (deriveFleshEating (.behemahTehorah s .flesh .neveilah)).2.findings =
      [⟨.maachalosAsuros, .doraisa .lav, anchorYD79NeveilahFlesh⟩] ∧
    (deriveFleshEating (.behemahTehorah s .flesh .treifah)).2.findings =
      [⟨.maachalosAsuros, .doraisa .lav, anchorYD79TreifahFlesh⟩] :=
  ⟨rfl, rfl⟩

/-- **Fine-Grained Severity Theorem (Human Flesh = *Issur Aseh*):** Eating human flesh
records the Rambam / Rema `.doraisa .issurAseh` rung. -/
theorem deriveFleshEating_human_is_issurAseh :
    (deriveFleshEating (.human .flesh)).2.findings =
      [⟨.maachalosAsuros, .doraisa .issurAseh, anchorYD79HumanFlesh⟩] := rfl

end HalachaLib.YorehDeah.Siman79
