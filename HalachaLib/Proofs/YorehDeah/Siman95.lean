import HalachaLib.Spec.YorehDeah.Siman95
import HalachaLib.Text.YorehDeah.Siman95

/-!
# `HalachaLib.Proofs.YorehDeah.Siman95` — Derivations & Soundness Proofs (SA & Rema YD 95:1–2)

Per-Siman constructive `Type`-valued derivations (`DirectResidueDeriv`, `SecondDegreeDeriv`),
exact soundness theorems, trace-equivalence proofs, tier-ceiling invariants, and *L'Kuli Alma* /
*machlokes* regressions for SA & Rema YD 95:1–2 (*Nat bar Nat* & direct residue *b'ein*).

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman95` and `HalachaLib.Text.YorehDeah.Siman95`
via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman95

open HalachaLib

/-! ## 1. Constructive `Type`-Valued Derivations -/

/-- Constructive derivation for direct meat/dairy residue *b'ein* conflicting with companion food (SA YD 95:1 & 87:1). -/
inductive DirectResidueDeriv (cookedWithCompanion : Bool) : ScopedVerdict → Type where
  | cooked (h : cookedWithCompanion = true) :
      DirectResidueDeriv cookedWithCompanion
        (.applies .basarBeChalav .doraisa anchorYD95_1_direct_residue_bbc_cooked.toCitation)
  | cold (h : cookedWithCompanion = false) :
      DirectResidueDeriv cookedWithCompanion
        (.applies .basarBeChalav .derabanan anchorYD95_1_direct_residue_bbc_cold.toCitation)

def deriveDirectResidueBbcConflict (cookedWithCompanion : Bool) :
    Σ v : ScopedVerdict, DirectResidueDeriv cookedWithCompanion v :=
  match cookedWithCompanion with
  | true  => ⟨_, .cooked rfl⟩
  | false => ⟨_, .cold rfl⟩

theorem deriveDirectResidueBbcConflict_eq_eval (cookedWithCompanion : Bool) :
    (deriveDirectResidueBbcConflict cookedWithCompanion).1 =
      Seif01_02.evalDirectResidueBbcConflict cookedWithCompanion := by
  cases cookedWithCompanion <;> rfl

/-- Constructive derivation for conflicting *Nat bar Nat d'Heteira* (SA & Rema YD 95:1–2). -/
inductive SecondDegreeDeriv
    [natRule : NatBarNatLchatchilaRule] (ctx : RulingContext) : ScopedVerdict → Type where
  | bdieved (h : ctx = .bdieved) :
      SecondDegreeDeriv ctx
        (.notApplicable .basarBeChalav anchorYD95_2_dheteira_bdieved.toCitation)
  | lchatchila_mechaber
      (h : ctx = .lchatchila) (hrule : natRule.permitsLchatchila = true) :
      SecondDegreeDeriv ctx
        (.notApplicable .basarBeChalav anchorYD95_1_2_dheteira_mechaber.toCitation)
  | lchatchila_rema
      (h : ctx = .lchatchila) (hrule : natRule.permitsLchatchila = false) :
      SecondDegreeDeriv ctx
        (.applies .basarBeChalav .derabanan anchorYD95_2_dheteira_lchatchila.toCitation)

def deriveSecondDegreeConflict
    [natRule : NatBarNatLchatchilaRule] (ctx : RulingContext) :
    Σ v : ScopedVerdict, SecondDegreeDeriv ctx v :=
  match ctx with
  | .bdieved => ⟨_, .bdieved rfl⟩
  | .lchatchila =>
    match hrule : natRule.permitsLchatchila with
    | true  => ⟨_, .lchatchila_mechaber rfl hrule⟩
    | false => ⟨_, .lchatchila_rema rfl hrule⟩

theorem deriveSecondDegreeConflict_eq_eval
    [natRule : NatBarNatLchatchilaRule] (ctx : RulingContext) :
    (deriveSecondDegreeConflict ctx).1 = Seif01_02.evalSecondDegreeConflict ctx := by
  rcases natRule with ⟨perm⟩
  cases ctx <;> cases perm <;> rfl

/-! ## 2. Trace Equivalence, Tier-Ceiling & *Machlokes* Theorems -/

/-- Exact trace equivalence for `Seif01_02.evalSecondDegreeConflictTree`. -/
theorem evalSecondDegreeConflictTree_eval (ctx : RulingContext) (v : String → Bool) :
    (Seif01_02.evalSecondDegreeConflictTree ctx).eval v =
      (letI : NatBarNatLchatchilaRule := ⟨v disputeNatBarNatLchatchila.id⟩
       Seif01_02.evalSecondDegreeConflict ctx) := by
  cases ctx with
  | bdieved => rfl
  | lchatchila =>
    cases h : v disputeNatBarNatLchatchila.id <;>
      simp [Seif01_02.evalSecondDegreeConflictTree, Seif01_02.evalSecondDegreeConflict,
            Seif01_02.evalSecondDegreeConflictOutcome, Seif01_02.SecondDegreeOutcome.toScopedVerdict,
            Bind.bind, Pure.pure, h]

/-- Direct meat/dairy residue *b'ein* eaten cold (`cookedWithCompanion = false`) is never *D'Oraisa*. -/
theorem directResidue_cold_never_doraisa :
    (Seif01_02.evalDirectResidueBbcConflict false).floorRuling = .assur .derabanan := rfl

/-- Direct meat/dairy residue *b'ein* cooked with opposite food (`cookedWithCompanion = true`) is *D'Oraisa*. -/
theorem directResidue_cooked_is_doraisa :
    (Seif01_02.evalDirectResidueBbcConflict true).floorRuling = .assur .doraisa := rfl

/-- Cooking direct residue *b'ein* with opposite food never weakens severity vs. eating cold. -/
theorem directResidue_cooking_monotonic :
    (Seif01_02.evalDirectResidueBbcConflict false).floorRuling.severity ≤
    (Seif01_02.evalDirectResidueBbcConflict true).floorRuling.severity := by
  decide

/-- *Nat bar Nat d'Heteira* is NEVER *D'Oraisa* under any *shita* or context (SA & Rema YD 95:1–2). -/
theorem secondDegree_dheteira_never_doraisa
    [natRule : NatBarNatLchatchilaRule] (ctx : RulingContext) :
    (Seif01_02.evalSecondDegreeConflict ctx).floorRuling ≠ .assur .doraisa := by
  rcases natRule with ⟨perm⟩
  cases ctx <;> cases perm <;> decide

/-- *Nat bar Nat d'Heteira* *b'dieved* is `MUTAR` *L'Kuli Alma* (SA & Rema YD 95:2). -/
theorem secondDegree_bdieved_kuli_alma_mutar [NatBarNatLchatchilaRule] :
    (Seif01_02.evalSecondDegreeConflict .bdieved).floorRuling = .mutar ∧
    (combineVerdictTrees [Seif01_02.evalSecondDegreeConflictTree .bdieved]).toResolution.isKuliAlma = true := by
  exact ⟨rfl, by decide⟩

/-- *Nat bar Nat d'Heteira* *l'chatchila* splits cleanly between Mechaber (`MUTAR`) and Rema (`ASSUR D'Rabbanan`). -/
theorem secondDegree_lchatchila_exact_split :
    (letI : NatBarNatLchatchilaRule := ⟨true⟩
     (Seif01_02.evalSecondDegreeConflict .lchatchila).floorRuling = .mutar) ∧
    (letI : NatBarNatLchatchilaRule := ⟨false⟩
     (Seif01_02.evalSecondDegreeConflict .lchatchila).floorRuling = .assur .derabanan) ∧
    (combineVerdictTrees [Seif01_02.evalSecondDegreeConflictTree .lchatchila]).toResolution.activeDisputes =
      [disputeNatBarNatLchatchila] := by
  exact ⟨rfl, rfl, by decide⟩

end HalachaLib.YorehDeah.Siman95
