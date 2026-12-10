import HalachaLib.Spec.YorehDeah.Siman101
import HalachaLib.Text.YorehDeah.Siman101

/-!
# `HalachaLib.Proofs.YorehDeah.Siman101` — Derivations & Soundness Proofs (SA & Rema YD 101:1)

All proof machinery for SA & Rema YD 101:1 (*Chatichah Ha'Re'uyah L'Hiskabed / Davar Chashuv*):
lock-filter completeness, strict lock attribution (excluding non-*Davar Chashuv* items), tier
lower-bound invariant (including Rabbinic pieces per Rema YD 101:1), constructive
`DavarChashuvDeriv`, and strong soundness (`deriveDavarChashuv_eq_eval`).

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman101` and `HalachaLib.Text.YorehDeah.Siman101`
via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman101

open HalachaLib

/-! ## 1. *Davar Chashuv* Lock & Attribution Invariants (SA & Rema YD 101:1) -/

/-- Any list headed by a *Davar Chashuv* triggers `hasDavarChashuvLock`. -/
theorem hasDavarChashuvLock_cons_true (c : PotIngredient) (rest : List PotIngredient)
    (h_ch : c.isDavarChashuv = true) :
    hasDavarChashuvLock (c :: rest) = true := by
  unfold hasDavarChashuvLock
  simp [h_ch]

/-- Every *Davar Chashuv* member of `xs` is retained in `davarChashuvLockedItems xs`. -/
theorem mem_davarChashuvLockedItems_of_mem
    {x : PotIngredient} {xs : List PotIngredient}
    (hmem : x ∈ xs) (h_ch : x.isDavarChashuv = true) :
    x ∈ davarChashuvLockedItems xs := by
  unfold davarChashuvLockedItems
  exact List.mem_filter.mpr ⟨hmem, h_ch⟩

/-- Every ingredient in `davarChashuvLockedItems` genuinely carries `isDavarChashuv = true`
(non-*Davar Chashuv* ingredients can NEVER leak into *Davar Chashuv* lock attribution). -/
theorem davarChashuv_attribution_excludes_non_chashuv
    {x : PotIngredient} {xs : List PotIngredient}
    (hmem : x ∈ davarChashuvLockedItems xs) :
    x.isDavarChashuv = true := by
  unfold davarChashuvLockedItems at hmem
  exact (List.mem_filter.mp hmem).2

/-- `hasDavarChashuvLock` fires if and only if `davarChashuvLockedItems` is non-empty. -/
theorem davarChashuv_lock_iff_nonempty (xs : List PotIngredient) :
    hasDavarChashuvLock xs = true ↔ (davarChashuvLockedItems xs).isEmpty = false := by
  unfold hasDavarChashuvLock davarChashuvLockedItems
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases h : x.isDavarChashuv <;> simp [h, ih]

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

/-- **Tier Lower-Bound Theorem (SA & Rema YD 101:1):** If `forbItems` contains any forbidden
*Davar Chashuv* (whether *D'Oraisa* or *D'Rabbanan* per Rema YD 101:1), `Seif01.evalDavarChashuvVerdict`
forbids at a tier at least as strict as that piece's own tier. -/
theorem davarChashuv_forbids_at_least_own_tier
    (c : PotIngredient) (forbItems : List PotIngredient)
    (iss : IssurId) (tier : NormTier)
    (hmem : c ∈ forbItems)
    (hforb : c.status = .forbidden iss tier)
    (h_ch : c.isDavarChashuv = true) :
    ∃ t, (Seif01.evalDavarChashuvVerdict forbItems).floorRuling = .assur t ∧
      (Ruling.assur tier).severity ≤ (Ruling.assur t).severity := by
  have hlock : hasDavarChashuvLock forbItems = true := by
    unfold hasDavarChashuvLock
    rw [List.any_eq_true]
    exact ⟨c, hmem, h_ch⟩
  have hc_locked : c ∈ davarChashuvLockedItems forbItems := mem_davarChashuvLockedItems_of_mem hmem h_ch
  refine ⟨strictestForbiddenTier (davarChashuvLockedItems forbItems), ?_,
          tier_le_strictest c _ iss tier hc_locked hforb⟩
  simp [Seif01.evalDavarChashuvVerdict, Seif01.evalDavarChashuvOutcome, hlock,
        Seif01.evalDavarChashuvLockVerdict, ScopedVerdict.floorRuling]

/-! ## 2. Constructive `Type`-Valued Derivation (`DavarChashuvDeriv`) & Soundness -/

/-- Constructive `Type`-valued derivation for SA & Rema YD 101:1 *Davar Chashuv*. -/
inductive DavarChashuvDeriv (forbItems : List PotIngredient) : ScopedVerdict → Type where
  | locked
      (h_ch : hasDavarChashuvLock forbItems = true)
      (locked : List PotIngredient)
      (h_locked : locked = davarChashuvLockedItems forbItems) :
      DavarChashuvDeriv forbItems
        (.applies ((primaryForbiddenIssur? locked).getD (.custom "Taaruvos"))
          (strictestForbiddenTier locked)
          anchorYD101_1_davar_chashuv.toCitation)
  | no_davar_chashuv
      (h_no : hasDavarChashuvLock forbItems = false) :
      DavarChashuvDeriv forbItems
        (.notApplicable (.custom "Taaruvos")
          ⟨anchorYD101_1_davar_chashuv.ref,
           "No dignified forbidden piece (Davar Chashuv) present among forbidden items"⟩)

/-- Exhaustive constructive deriver for SA & Rema YD 101:1 *Davar Chashuv*. -/
def deriveDavarChashuv (forbItems : List PotIngredient) :
    Σ v : ScopedVerdict, DavarChashuvDeriv forbItems v :=
  if h : hasDavarChashuvLock forbItems = true then
    ⟨_, .locked h (davarChashuvLockedItems forbItems) rfl⟩
  else
    ⟨_, .no_davar_chashuv (Bool.eq_false_iff.mpr h)⟩

/-- **Strong Soundness Theorem (`DavarChashuvDeriv`):**
`deriveDavarChashuv` agrees with `Seif01.evalDavarChashuvVerdict` on `floorRuling` everywhere. -/
theorem deriveDavarChashuv_eq_eval (forbItems : List PotIngredient) :
    (deriveDavarChashuv forbItems).1.floorRuling =
      (Seif01.evalDavarChashuvVerdict forbItems).floorRuling := by
  unfold deriveDavarChashuv Seif01.evalDavarChashuvVerdict Seif01.evalDavarChashuvOutcome
  by_cases h : hasDavarChashuvLock forbItems = true
  · simp [h, Seif01.evalDavarChashuvLockVerdict, ScopedVerdict.floorRuling]
  · simp [h, ScopedVerdict.floorRuling]

end HalachaLib.YorehDeah.Siman101
