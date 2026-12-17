import HalachaLib.Spec.YorehDeah.Siman101
import HalachaLib.Text.YorehDeah.Siman101

/-!
# `HalachaLib.Proofs.YorehDeah.Siman101` — Derivations & Soundness Proofs (SA & Rema YD 101:1)

All proof machinery for SA & Rema YD 101:1 (*Chatichah Ha'Re'uyah L'Hiskabed / Davar Chashuv*):
lock-filter completeness, strict lock attribution (excluding permitted and non-*Davar Chashuv*
items), tier lower-bound invariant (including Rabbinic pieces per Rema YD 101:1), constructive
`DavarChashuvDeriv`, and strong soundness (`deriveDavarChashuv_eq_eval`).

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman101` and `HalachaLib.Text.YorehDeah.Siman101`
via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman101

open HalachaLib

/-! ## 1. *Davar Chashuv* Lock & Attribution Invariants (SA & Rema YD 101:1) -/

/-- Any list headed by a forbidden *Davar Chashuv* triggers `hasDavarChashuvLock`. -/
theorem hasDavarChashuvLock_cons_true (c : PotIngredient) (rest : List PotIngredient)
    (h_forb : c.isForbidden = true) (h_ch : c.isDavarChashuv = true) :
    hasDavarChashuvLock (c :: rest) = true := by
  unfold hasDavarChashuvLock
  simp [h_forb, h_ch]

/-- Every forbidden *Davar Chashuv* member of `xs` is retained in `davarChashuvLockedItems xs`. -/
theorem mem_davarChashuvLockedItems_of_mem
    {x : PotIngredient} {xs : List PotIngredient}
    (hmem : x ∈ xs) (h_forb : x.isForbidden = true) (h_ch : x.isDavarChashuv = true) :
    x ∈ davarChashuvLockedItems xs := by
  unfold davarChashuvLockedItems
  exact List.mem_filter.mpr ⟨hmem, by simp [h_forb, h_ch]⟩

/-- Every ingredient in `davarChashuvLockedItems` genuinely carries BOTH `isForbidden = true` AND
`isDavarChashuv = true` (permitted and non-*Davar Chashuv* items NEVER leak into attribution). -/
theorem davarChashuv_attribution_excludes_non_chashuv
    {x : PotIngredient} {xs : List PotIngredient}
    (hmem : x ∈ davarChashuvLockedItems xs) :
    x.isForbidden = true ∧ x.isDavarChashuv = true := by
  unfold davarChashuvLockedItems at hmem
  have h := (List.mem_filter.mp hmem).2
  simpa [Bool.and_eq_true] using h

/-- `hasDavarChashuvLock` fires if and only if `davarChashuvLockedItems` is non-empty. -/
theorem davarChashuv_lock_iff_nonempty (xs : List PotIngredient) :
    hasDavarChashuvLock xs = true ↔ (davarChashuvLockedItems xs).isEmpty = false := by
  unfold hasDavarChashuvLock davarChashuvLockedItems
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases h : (x.isForbidden && x.isDavarChashuv) <;> simp [h, ih]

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

/-- **Tier Lower-Bound Theorem (SA & Rema YD 101:1):** If `xs` contains any forbidden
*Davar Chashuv* (whether *D'Oraisa* or *D'Rabbanan* per Rema YD 101:1), `Seif01.evalDavarChashuvVerdict`
forbids at a tier at least as strict as that piece's own tier. -/
theorem davarChashuv_forbids_at_least_own_tier
    (c : PotIngredient) (xs : List PotIngredient)
    (iss : IssurId) (tier : NormTier)
    (hmem : c ∈ xs)
    (hforb : c.status = .forbidden iss tier)
    (h_ch : c.isDavarChashuv = true) :
    ∃ t, (Seif01.evalDavarChashuvVerdict xs).floorRuling = .assur t ∧
      (Ruling.assur tier).severity ≤ (Ruling.assur t).severity := by
  have hc_forb : c.isForbidden = true := by
    rcases c with ⟨n, st, v, ber, ch, ma⟩
    simp only at hforb
    subst hforb
    rfl
  have hc_locked : c ∈ davarChashuvLockedItems xs := mem_davarChashuvLockedItems_of_mem hmem hc_forb h_ch
  have hne : (davarChashuvLockedItems xs).isEmpty = false := by
    cases h : davarChashuvLockedItems xs with
    | nil => rw [h] at hc_locked; cases hc_locked
    | cons _ _ => rfl
  refine ⟨strictestForbiddenTier (davarChashuvLockedItems xs), ?_,
          tier_le_strictest c _ iss tier hc_locked hforb⟩
  simp [Seif01.evalDavarChashuvVerdict, Seif01.seif_101_1_davarChashuv, hne,
        Seif01.evalDavarChashuvLockVerdict, ScopedVerdict.floorRuling]

/-! ## 2. Constructive `Type`-Valued Derivation (`DavarChashuvDeriv`) & Soundness -/

/-- Constructive `Type`-valued derivation for SA & Rema YD 101:1 *Davar Chashuv*. -/
inductive DavarChashuvDeriv (xs : List PotIngredient) : ScopedVerdict → Type where
  | locked
      (locked : List PotIngredient)
      (h_locked : locked = davarChashuvLockedItems xs)
      (h_ne : locked.isEmpty = false) :
      DavarChashuvDeriv xs
        (.applies ((primaryForbiddenIssur? locked).getD (.custom "Taaruvos"))
          (strictestForbiddenTier locked)
          anchorYD101_1_davar_chashuv.toCitation)
  | no_davar_chashuv
      (h_emp : (davarChashuvLockedItems xs).isEmpty = true) :
      DavarChashuvDeriv xs
        (.notApplicable (.custom "Taaruvos")
          ⟨anchorYD101_1_davar_chashuv.ref,
           "No dignified forbidden piece (Davar Chashuv) present in pot"⟩)

/-- Exhaustive constructive deriver for SA & Rema YD 101:1 *Davar Chashuv*. -/
def deriveDavarChashuv (xs : List PotIngredient) :
    Σ v : ScopedVerdict, DavarChashuvDeriv xs v :=
  let locked := davarChashuvLockedItems xs
  if h : locked.isEmpty = true then
    ⟨_, .no_davar_chashuv h⟩
  else
    ⟨_, .locked locked rfl (Bool.eq_false_iff.mpr h)⟩

/-- **Strong Soundness Theorem (`DavarChashuvDeriv`):**
`deriveDavarChashuv` agrees with `Seif01.evalDavarChashuvVerdict` on `floorRuling` everywhere. -/
theorem deriveDavarChashuv_eq_eval (xs : List PotIngredient) :
    (deriveDavarChashuv xs).1.floorRuling =
      (Seif01.evalDavarChashuvVerdict xs).floorRuling := by
  unfold deriveDavarChashuv Seif01.evalDavarChashuvVerdict Seif01.seif_101_1_davarChashuv
  dsimp only
  by_cases h : (davarChashuvLockedItems xs).isEmpty = true
  · simp [h, ScopedVerdict.floorRuling]
  · simp [h, Seif01.evalDavarChashuvLockVerdict, ScopedVerdict.floorRuling]

end HalachaLib.YorehDeah.Siman101
