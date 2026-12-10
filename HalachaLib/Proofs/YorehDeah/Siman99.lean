import HalachaLib.Spec.YorehDeah.Siman99
import HalachaLib.Text.YorehDeah.Siman99

/-!
# `HalachaLib.Proofs.YorehDeah.Siman99` — Derivations & Soundness Proofs (YD 99:5 & *Ma'amid*)

All proof machinery for SA YD 99:5 (*Ein Mevatlin Issur L'Chatchila* and *Sole Ma'amid*):
trigger equivalence, intentional-nullification monotonicity, lock-filter completeness,
constructive `EinMevatlinDeriv`, and strong soundness (`deriveEinMevatlin_eq_eval`).

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman99` and `HalachaLib.Text.YorehDeah.Siman99`
via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman99

open HalachaLib

/-! ## 1. *Ein Mevatlin* & *Sole Ma'amid* Structural Theorems (SA YD 99:5) -/

/-- Exact equivalence between the Rule A exhaustive `isEinMevatlinTriggered`
and the boolean guard `intentional || ctx == .lchatchila`. -/
theorem isEinMevatlinTriggered_eq_or (intentional : Bool) (ctx : RulingContext) :
    isEinMevatlinTriggered intentional ctx = (intentional || ctx == .lchatchila) := by
  cases ctx <;> cases intentional <;> rfl

/-- *L'Chatchila* context ALWAYS triggers *Ein Mevatlin Issur L'Chatchila* (SA YD 99:5). -/
theorem einMevatlin_forbids_lchatchila (intentional : Bool) :
    evalEinMevatlinOutcome intentional .lchatchila = .forbiddenEinMevatlin := by
  rfl

/-- Intentional nullification ALWAYS triggers *Ein Mevatlin* (*k'nas*, SA YD 99:5). -/
theorem einMevatlin_forbids_intentional (ctx : RulingContext) :
    evalEinMevatlinOutcome true ctx = .forbiddenEinMevatlin := by
  cases ctx <;> rfl

/-- **Monotonicity (*Ein Mevatlin*):** Setting `intentional := true` never weakens the verdict. -/
theorem einMevatlin_monotone_in_intentional (iss : IssurId) (ctx : RulingContext) :
    (Seif05.evalEinMevatlinVerdict iss false ctx).floorRuling.severity ≤
    (Seif05.evalEinMevatlinVerdict iss true ctx).floorRuling.severity := by
  cases ctx <;> simp [Seif05.evalEinMevatlinVerdict, Seif05.evalEinMevatlinOutcome,
                      Seif05.isEinMevatlinTriggered, ScopedVerdict.floorRuling, Ruling.severity]

/-- Every ingredient carrying `isSoleMaamid = true` is retained in `soleMaamidLockedItems`. -/
theorem mem_soleMaamidLockedItems_of_mem
    {x : PotIngredient} {xs : List PotIngredient}
    (hmem : x ∈ xs) (hma : x.isSoleMaamid = true) :
    x ∈ soleMaamidLockedItems xs := by
  unfold soleMaamidLockedItems
  exact List.mem_filter.mpr ⟨hmem, hma⟩

/-- Every ingredient in `soleMaamidLockedItems` genuinely carries `isSoleMaamid = true`. -/
theorem soleMaamid_attribution_sound
    {x : PotIngredient} {xs : List PotIngredient}
    (hmem : x ∈ soleMaamidLockedItems xs) :
    x.isSoleMaamid = true := by
  unfold soleMaamidLockedItems at hmem
  exact (List.mem_filter.mp hmem).2

/-- `hasSoleMaamidLock` fires if and only if `soleMaamidLockedItems` is non-empty. -/
theorem soleMaamid_lock_iff_nonempty (xs : List PotIngredient) :
    hasSoleMaamidLock xs = true ↔ (soleMaamidLockedItems xs).isEmpty = false := by
  unfold hasSoleMaamidLock soleMaamidLockedItems
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases h : x.isSoleMaamid <;> simp [h, ih]

/-! ## 2. Constructive `Type`-Valued Derivation (`EinMevatlinDeriv`) & Soundness -/

/-- Constructive `Type`-valued derivation for SA YD 99:5 *Ein Mevatlin Issur L'Chatchila*. -/
inductive EinMevatlinDeriv (iss : IssurId) (intentional : Bool) (ctx : RulingContext) :
    ScopedVerdict → Type where
  | triggered
      (h : isEinMevatlinTriggered intentional ctx = true) :
      EinMevatlinDeriv iss intentional ctx
        (.applies iss .derabanan anchorYD99_5_ein_mevatlin.toCitation)
  | permitted_bdieved
      (h : isEinMevatlinTriggered intentional ctx = false) :
      EinMevatlinDeriv iss intentional ctx
        (.notApplicable iss
          ⟨anchorYD99_5_ein_mevatlin.ref,
           "B'dieved unintentional mixture: Ein Mevatlin Issur L'Chatchila does not bar bitul"⟩)

/-- Exhaustive constructive deriver for SA YD 99:5 *Ein Mevatlin Issur L'Chatchila*. -/
def deriveEinMevatlin (iss : IssurId) (intentional : Bool) (ctx : RulingContext) :
    Σ v : ScopedVerdict, EinMevatlinDeriv iss intentional ctx v :=
  if h : isEinMevatlinTriggered intentional ctx = true then
    ⟨_, .triggered h⟩
  else
    ⟨_, .permitted_bdieved (Bool.eq_false_iff.mpr h)⟩

/-- **Strong Soundness Theorem (`EinMevatlinDeriv`):**
`deriveEinMevatlin` agrees with `Seif05.evalEinMevatlinVerdict` on `floorRuling` everywhere. -/
theorem deriveEinMevatlin_eq_eval (iss : IssurId) (intentional : Bool) (ctx : RulingContext) :
    (deriveEinMevatlin iss intentional ctx).1.floorRuling =
      (Seif05.evalEinMevatlinVerdict iss intentional ctx).floorRuling := by
  cases ctx <;> cases intentional <;> rfl

end HalachaLib.YorehDeah.Siman99
