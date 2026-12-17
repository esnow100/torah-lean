import HalachaLib.Spec.YorehDeah.Siman100
import HalachaLib.Text.YorehDeah.Siman100

/-!
# `HalachaLib.Proofs.YorehDeah.Siman100` — Derivations & Soundness Proofs (SA YD 100:1 *Beryah*)

All proof machinery for SA YD 100:1 & 100:3 (*Beryah Lo Batlah*):
- Zero-volume-inclusive lock-filter completeness (`beryah_never_nullified_at_any_volume` — holds
  even at `volume = 0`!)
- Strict lock attribution (excluding permitted and non-*Beryah* items)
- Tier lower-bound invariant (`beryah_forbids_at_least_own_tier`)
- Constructive `BeryahDeriv` and strong soundness (`deriveBeryah_eq_eval`)

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman100` and `HalachaLib.Text.YorehDeah.Siman100`
via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman100

open HalachaLib

/-! ## 1. *Beryah* Lock & Zero-Volume Attribution Invariants (SA YD 100:1) -/

/-- Any list headed by a forbidden *Beryah* triggers `hasBeryahLock` (at ANY volume, incl. `0`). -/
theorem hasBeryahLock_cons_true (b : PotIngredient) (rest : List PotIngredient)
    (h_forb : b.isForbidden = true) (h_ber : b.isBeryah = true) :
    hasBeryahLock (b :: rest) = true := by
  unfold hasBeryahLock
  simp [h_forb, h_ber]

/-- Every forbidden *Beryah* member of `xs` (at ANY volume, incl. `0`) is retained in
`beryahLockedItems xs`. -/
theorem mem_beryahLockedItems_of_mem
    {x : PotIngredient} {xs : List PotIngredient}
    (hmem : x ∈ xs) (h_forb : x.isForbidden = true) (h_ber : x.isBeryah = true) :
    x ∈ beryahLockedItems xs := by
  unfold beryahLockedItems
  exact List.mem_filter.mpr ⟨hmem, by simp [h_forb, h_ber]⟩

/-- Every ingredient in `beryahLockedItems` genuinely carries BOTH `isForbidden = true` AND
`isBeryah = true` (permitted and non-*Beryah* ingredients can NEVER leak into lock attribution). -/
theorem beryah_attribution_excludes_non_beryah
    {x : PotIngredient} {xs : List PotIngredient}
    (hmem : x ∈ beryahLockedItems xs) :
    x.isForbidden = true ∧ x.isBeryah = true := by
  unfold beryahLockedItems at hmem
  have h := (List.mem_filter.mp hmem).2
  simpa [Bool.and_eq_true] using h

/-- `hasBeryahLock` fires if and only if `beryahLockedItems` is non-empty. -/
theorem beryah_lock_iff_nonempty (xs : List PotIngredient) :
    hasBeryahLock xs = true ↔ (beryahLockedItems xs).isEmpty = false := by
  unfold hasBeryahLock beryahLockedItems
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases h : (x.isForbidden && x.isBeryah) <;> simp [h, ih]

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

/-- **Tier Lower-Bound Theorem (SA YD 100:1 — Zero-Volume Inclusive):**
If `xs` contains ANY forbidden *Beryah* (even with `volume = 0`!), `Seif01.evalBeryahVerdict`
forbids at a tier at least as strict as that *Beryah*'s own tier. -/
theorem beryah_forbids_at_least_own_tier
    (b : PotIngredient) (xs : List PotIngredient)
    (iss : IssurId) (tier : NormTier)
    (hmem : b ∈ xs)
    (hforb : b.status = .forbidden iss tier)
    (h_ber : b.isBeryah = true) :
    ∃ t, (Seif01.evalBeryahVerdict xs).floorRuling = .assur t ∧
      (Ruling.assur tier).severity ≤ (Ruling.assur t).severity := by
  have hb_forb : b.isForbidden = true := by
    rcases b with ⟨n, st, v, ber, ch, ma⟩
    simp only at hforb
    subst hforb
    rfl
  have hb_locked : b ∈ beryahLockedItems xs := mem_beryahLockedItems_of_mem hmem hb_forb h_ber
  have hne : (beryahLockedItems xs).isEmpty = false := by
    cases h : beryahLockedItems xs with
    | nil => rw [h] at hb_locked; cases hb_locked
    | cons _ _ => rfl
  refine ⟨strictestForbiddenTier (beryahLockedItems xs), ?_,
          tier_le_strictest b _ iss tier hb_locked hforb⟩
  simp [Seif01.evalBeryahVerdict, Seif01.seif_100_1_beryah, hne,
        Seif01.evalBeryahLockVerdict, ScopedVerdict.floorRuling]

/-- **Zero-Volume *Beryah* Invariant (SA YD 100:1 & 100:3 — PR #5 Audit #5):**
Even a `volume = 0` whole forbidden *Beryah* (e.g. a tiny ant/gnat rounded down to `0` mL)
is NEVER nullified by `Seif01.evalBeryahVerdict`! -/
theorem beryah_never_nullified_at_any_volume
    (b : PotIngredient) (others : List PotIngredient)
    (iss : IssurId) (tier : NormTier)
    (h_forb : b.status = .forbidden iss tier)
    (h_ber : b.isBeryah = true) :
    ∃ t, (Seif01.evalBeryahVerdict (b :: others)).floorRuling = .assur t ∧
      (Ruling.assur tier).severity ≤ (Ruling.assur t).severity :=
  beryah_forbids_at_least_own_tier b (b :: others) iss tier (List.mem_cons_self ..) h_forb h_ber

/-- Concrete regression: a `volume = 0` forbidden ant in 100,000 units of soup is `ASSUR (D'Oraisa)`. -/
theorem zero_volume_beryah_is_assur :
    let xs : List PotIngredient :=
      [ ⟨"soup", .permitted, 100000, false, false, false⟩,
        ⟨"tiny ant", .forbidden .maachalosAsuros .doraisa, 0, true, false, false⟩ ]
    (Seif01.evalBeryahVerdict xs).floorRuling = .assur .doraisa := by
  decide

/-! ## 2. Constructive `Type`-Valued Derivation (`BeryahDeriv`) & Soundness -/

/-- Constructive `Type`-valued derivation for SA YD 100:1 *Beryah Lo Batlah*. -/
inductive BeryahDeriv (xs : List PotIngredient) : ScopedVerdict → Type where
  | locked
      (locked : List PotIngredient)
      (h_locked : locked = beryahLockedItems xs)
      (h_ne : locked.isEmpty = false) :
      BeryahDeriv xs
        (.applies ((primaryForbiddenIssur? locked).getD (.custom "Taaruvos"))
          (strictestForbiddenTier locked)
          anchorYD100_1_beryah.toCitation)
  | no_beryah
      (h_emp : (beryahLockedItems xs).isEmpty = true) :
      BeryahDeriv xs
        (.notApplicable (.custom "Taaruvos")
          ⟨anchorYD100_1_beryah.ref, "No whole forbidden creature (Beryah) present in pot"⟩)

/-- Exhaustive constructive deriver for SA YD 100:1 *Beryah Lo Batlah*. -/
def deriveBeryah (xs : List PotIngredient) : Σ v : ScopedVerdict, BeryahDeriv xs v :=
  let locked := beryahLockedItems xs
  if h : locked.isEmpty = true then
    ⟨_, .no_beryah h⟩
  else
    ⟨_, .locked locked rfl (Bool.eq_false_iff.mpr h)⟩

/-- **Strong Soundness Theorem (`BeryahDeriv`):**
`deriveBeryah` agrees with `Seif01.evalBeryahVerdict` on `floorRuling` everywhere. -/
theorem deriveBeryah_eq_eval (xs : List PotIngredient) :
    (deriveBeryah xs).1.floorRuling = (Seif01.evalBeryahVerdict xs).floorRuling := by
  unfold deriveBeryah Seif01.evalBeryahVerdict Seif01.seif_100_1_beryah
  dsimp only
  by_cases h : (beryahLockedItems xs).isEmpty = true
  · simp [h, ScopedVerdict.floorRuling]
  · simp [h, Seif01.evalBeryahLockVerdict, ScopedVerdict.floorRuling]

end HalachaLib.YorehDeah.Siman100
