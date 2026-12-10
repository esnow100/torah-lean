import HalachaLib.Spec.YorehDeah.Siman100
import HalachaLib.Text.YorehDeah.Siman100

/-!
# `HalachaLib.Proofs.YorehDeah.Siman100` — Derivations & Soundness Proofs (SA YD 100:1 *Beryah*)

All proof machinery for SA YD 100:1 (*Beryah Lo Batlah*): lock-filter completeness, strict
lock attribution (excluding non-*Beryah* items), tier lower-bound invariant, constructive
`BeryahDeriv`, and strong soundness (`deriveBeryah_eq_eval`).

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman100` and `HalachaLib.Text.YorehDeah.Siman100`
via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman100

open HalachaLib

/-! ## 1. *Beryah* Lock & Attribution Invariants (SA YD 100:1) -/

/-- Any list headed by a *Beryah* triggers `hasBeryahLock`. -/
theorem hasBeryahLock_cons_true (b : PotIngredient) (rest : List PotIngredient)
    (h_ber : b.isBeryah = true) :
    hasBeryahLock (b :: rest) = true := by
  unfold hasBeryahLock
  simp [h_ber]

/-- Every *Beryah* member of `xs` is retained in `beryahLockedItems xs`. -/
theorem mem_beryahLockedItems_of_mem
    {x : PotIngredient} {xs : List PotIngredient}
    (hmem : x ∈ xs) (h_ber : x.isBeryah = true) :
    x ∈ beryahLockedItems xs := by
  unfold beryahLockedItems
  exact List.mem_filter.mpr ⟨hmem, h_ber⟩

/-- Every ingredient in `beryahLockedItems` genuinely carries `isBeryah = true`
(non-*Beryah* ingredients can NEVER leak into *Beryah* lock attribution). -/
theorem beryah_attribution_excludes_non_beryah
    {x : PotIngredient} {xs : List PotIngredient}
    (hmem : x ∈ beryahLockedItems xs) :
    x.isBeryah = true := by
  unfold beryahLockedItems at hmem
  exact (List.mem_filter.mp hmem).2

/-- `hasBeryahLock` fires if and only if `beryahLockedItems` is non-empty. -/
theorem beryah_lock_iff_nonempty (xs : List PotIngredient) :
    hasBeryahLock xs = true ↔ (beryahLockedItems xs).isEmpty = false := by
  unfold hasBeryahLock beryahLockedItems
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases h : x.isBeryah <;> simp [h, ih]

private theorem tier_le_strictest
    (x : PotIngredient) (xs : List PotIngredient) (iss : IssurId) (tier : NormTier)
    (hmem : x ∈ xs) (hforb : x.status = .forbidden iss tier) :
    (Ruling.assur tier).severity ≤ (Ruling.assur (strictestForbiddenTier xs)).severity := by
  cases tier with
  | derabanan =>
    cases strictestForbiddenTier xs <;> simp [Ruling.severity]
  | doraisa =>
    have h_st : strictestForbiddenTier xs = .doraisa := by
      unfold strictestForbiddenTier
      split
      · rfl
      · next h =>
        exfalso
        apply h
        rw [List.any_eq_true]
        exact ⟨x, hmem, by simp [hforb]⟩
    rw [h_st]
    exact Nat.le_refl _

/-- **Tier Lower-Bound Theorem (SA YD 100:1):** If `forbItems` contains any forbidden *Beryah*,
`Seif01.evalBeryahVerdict` forbids at a tier at least as strict as that *Beryah*'s own tier. -/
theorem beryah_forbids_at_least_own_tier
    (b : PotIngredient) (forbItems : List PotIngredient)
    (iss : IssurId) (tier : NormTier)
    (hmem : b ∈ forbItems)
    (hforb : b.status = .forbidden iss tier)
    (h_ber : b.isBeryah = true) :
    ∃ t, (Seif01.evalBeryahVerdict forbItems).floorRuling = .assur t ∧
      (Ruling.assur tier).severity ≤ (Ruling.assur t).severity := by
  have hlock : hasBeryahLock forbItems = true := by
    unfold hasBeryahLock
    rw [List.any_eq_true]
    exact ⟨b, hmem, h_ber⟩
  have hb_locked : b ∈ beryahLockedItems forbItems := mem_beryahLockedItems_of_mem hmem h_ber
  refine ⟨strictestForbiddenTier (beryahLockedItems forbItems), ?_,
          tier_le_strictest b _ iss tier hb_locked hforb⟩
  simp [Seif01.evalBeryahVerdict, Seif01.evalBeryahOutcome, hlock,
        Seif01.evalBeryahLockVerdict, ScopedVerdict.floorRuling]

/-! ## 2. Constructive `Type`-Valued Derivation (`BeryahDeriv`) & Soundness -/

/-- Constructive `Type`-valued derivation for SA YD 100:1 *Beryah Lo Batlah*. -/
inductive BeryahDeriv (forbItems : List PotIngredient) : ScopedVerdict → Type where
  | locked
      (h_ber : hasBeryahLock forbItems = true)
      (locked : List PotIngredient)
      (h_locked : locked = beryahLockedItems forbItems) :
      BeryahDeriv forbItems
        (.applies ((primaryForbiddenIssur? locked).getD (.custom "Taaruvos"))
          (strictestForbiddenTier locked)
          anchorYD100_1_beryah.toCitation)
  | no_beryah
      (h_no : hasBeryahLock forbItems = false) :
      BeryahDeriv forbItems
        (.notApplicable (.custom "Taaruvos")
          ⟨anchorYD100_1_beryah.ref, "No whole forbidden creature (Beryah) present among forbidden items"⟩)

/-- Exhaustive constructive deriver for SA YD 100:1 *Beryah Lo Batlah*. -/
def deriveBeryah (forbItems : List PotIngredient) : Σ v : ScopedVerdict, BeryahDeriv forbItems v :=
  if h : hasBeryahLock forbItems = true then
    ⟨_, .locked h (beryahLockedItems forbItems) rfl⟩
  else
    ⟨_, .no_beryah (Bool.eq_false_iff.mpr h)⟩

/-- **Strong Soundness Theorem (`BeryahDeriv`):**
`deriveBeryah` agrees with `Seif01.evalBeryahVerdict` on `floorRuling` everywhere. -/
theorem deriveBeryah_eq_eval (forbItems : List PotIngredient) :
    (deriveBeryah forbItems).1.floorRuling = (Seif01.evalBeryahVerdict forbItems).floorRuling := by
  unfold deriveBeryah Seif01.evalBeryahVerdict Seif01.evalBeryahOutcome
  by_cases h : hasBeryahLock forbItems = true
  · simp [h, Seif01.evalBeryahLockVerdict, ScopedVerdict.floorRuling]
  · simp [h, ScopedVerdict.floorRuling]

end HalachaLib.YorehDeah.Siman100
