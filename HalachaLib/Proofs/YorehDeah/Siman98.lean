import HalachaLib.Spec.YorehDeah.Siman98
import HalachaLib.Text.YorehDeah.Siman98

/-!
# `HalachaLib.Proofs.YorehDeah.Siman98` — Derivations, Soundness & 60× Monotonicity Proofs (YD 98:1)

All proof machinery for SA YD 98:1 (*Bitul b'Shishim*): volume arithmetic lemmas,
60× monotonicity under adding permitted ingredients (`pot_bitul_monotone_in_permitted`),
constructive `Type`-valued derivation (`Siman98Deriv`), and strong soundness (`deriveSiman98_eq_eval`).

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman98` and `HalachaLib.Text.YorehDeah.Siman98`
via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman98

open HalachaLib

/-! ## 1. Volume Arithmetic & 60× Monotonicity Theorems (SA YD 98:1) -/

private theorem foldl_add_shift {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x)]
    omega

theorem totalPermittedVol_cons_permitted (x : PotIngredient) (xs : List PotIngredient)
    (h_perm : x.isForbidden = false) :
    totalPermittedVol (x :: xs) = x.volume + totalPermittedVol xs := by
  unfold totalPermittedVol
  simp only [List.foldl_cons, h_perm, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  have h_eq :
      (fun acc (y : PotIngredient) => if y.isForbidden then acc else acc + y.volume) =
      (fun acc (y : PotIngredient) => acc + if y.isForbidden then 0 else y.volume) := by
    funext acc y
    cases y.isForbidden <;> simp
  rw [h_eq, foldl_add_shift]

theorem totalForbiddenVol_cons_permitted (x : PotIngredient) (xs : List PotIngredient)
    (h_perm : x.isForbidden = false) :
    totalForbiddenVol (x :: xs) = totalForbiddenVol xs := by
  unfold totalForbiddenVol
  simp [List.foldl_cons, h_perm]

/-- Equivalence between `hasSixtyFold` and the `Nat` inequality `perm ≥ 60 * forb`. -/
theorem hasSixtyFold_iff_ge (perm forb : Nat) :
    hasSixtyFold perm forb = true ↔ perm ≥ 60 * forb := by
  unfold hasSixtyFold
  cases forb with
  | zero => simp
  | succ n => simp

/-- **Pot Bitul Monotonicity Theorem (SA YD 98:1):** Adding any permitted ingredient to a pot
that already has 60× volume ALWAYS preserves 60× nullification! -/
theorem pot_bitul_monotone_in_permitted
    (x : PotIngredient) (xs : List PotIngredient)
    (h_perm : x.isForbidden = false)
    (h_60 : hasSixtyFold (totalPermittedVol xs) (totalForbiddenVol xs) = true) :
    hasSixtyFold (totalPermittedVol (x :: xs)) (totalForbiddenVol (x :: xs)) = true := by
  rw [totalPermittedVol_cons_permitted x xs h_perm,
      totalForbiddenVol_cons_permitted x xs h_perm]
  rw [Nat.add_comm]
  exact adding_permitted_preserves_sixty_fold _ x.volume _ h_60

/-- **Soundness (`below_sixty_fold_forbids`):** Whenever positive-volume forbidden items exist
and `totalPermittedVol < 60 * totalForbiddenVol`, `evalSiman98Verdict` forbids the mixture at
the strictest forbidden tier. -/
theorem below_sixty_fold_forbids
    (xs : List PotIngredient)
    (h_ne : (positiveForbiddenItems xs).isEmpty = false)
    (h_lt : totalPermittedVol xs < 60 * totalForbiddenVol xs) :
    (evalSiman98Verdict xs).floorRuling =
      .assur (strictestForbiddenTier (positiveForbiddenItems xs)) := by
  have h60 : meetsSixtyFold (totalPermittedVol xs) (totalForbiddenVol xs) = false := by
    unfold meetsSixtyFold
    cases h : hasSixtyFold (totalPermittedVol xs) (totalForbiddenVol xs) with
    | false => rfl
    | true =>
      have hge := (hasSixtyFold_iff_ge _ _).mp h
      omega
  unfold evalSiman98Verdict Seif01.evalBitulRatioVerdict Seif01.evalBitulRatioOutcome
  simp [h_ne, h60, ScopedVerdict.floorRuling]

/-- **Soundness (`sixty_fold_met_permits`):** Whenever `totalPermittedVol ≥ 60 * totalForbiddenVol`,
the standalone 60× ratio rule returns `.mutar` (subject to Simanim 99–101 locks/guards). -/
theorem sixty_fold_met_permits
    (xs : List PotIngredient)
    (h_ge : totalPermittedVol xs ≥ 60 * totalForbiddenVol xs) :
    (evalSiman98Verdict xs).floorRuling = .mutar := by
  have h60 : meetsSixtyFold (totalPermittedVol xs) (totalForbiddenVol xs) = true :=
    (hasSixtyFold_iff_ge _ _).mpr h_ge
  unfold evalSiman98Verdict Seif01.evalBitulRatioVerdict Seif01.evalBitulRatioOutcome
  by_cases h_emp : (positiveForbiddenItems xs).isEmpty = true
  · simp [h_emp, ScopedVerdict.floorRuling]
  · simp [h_emp, h60, ScopedVerdict.floorRuling]

/-! ## 2. Constructive `Type`-Valued Derivation (`Siman98Deriv`) & Soundness -/

/-- Constructive `Type`-valued derivation for SA YD 98:1 60× *Bitul b'Shishim*. -/
inductive Siman98Deriv (xs : List PotIngredient) : ScopedVerdict → Type where
  | no_forbidden
      (h_empty : (positiveForbiddenItems xs).isEmpty = true) :
      Siman98Deriv xs (.notApplicable (.custom "Taaruvos") anchorYD98_no_issur.toCitation)
  | below_sixty_fold
      (forbItems : List PotIngredient)
      (h_forb : forbItems = positiveForbiddenItems xs)
      (h_ne : forbItems.isEmpty = false)
      (permV forbV : Nat)
      (h_perm : permV = totalPermittedVol xs)
      (h_fvol : forbV = totalForbiddenVol xs)
      (h_lt : permV < 60 * forbV) :
      Siman98Deriv xs
        (.applies ((primaryForbiddenIssur? forbItems).getD (.custom "Taaruvos"))
          (strictestForbiddenTier forbItems)
          anchorYD98_1_below_60.toCitation)
  | sixty_fold_met
      (forbItems : List PotIngredient)
      (h_forb : forbItems = positiveForbiddenItems xs)
      (h_ne : forbItems.isEmpty = false)
      (permV forbV : Nat)
      (h_perm : permV = totalPermittedVol xs)
      (h_fvol : forbV = totalForbiddenVol xs)
      (h_ge : permV ≥ 60 * forbV) :
      Siman98Deriv xs
        (.notApplicable ((primaryForbiddenIssur? forbItems).getD (.custom "Taaruvos"))
          anchorYD98_1_bitul_ok.toCitation)

/-- Exhaustive constructive deriver for SA YD 98:1 60× *Bitul b'Shishim*. -/
def deriveSiman98 (xs : List PotIngredient) : Σ v : ScopedVerdict, Siman98Deriv xs v :=
  let forbItems := positiveForbiddenItems xs
  if h_empty : forbItems.isEmpty = true then
    ⟨_, .no_forbidden h_empty⟩
  else
    have h_ne : forbItems.isEmpty = false := Bool.eq_false_iff.mpr h_empty
    let permV := totalPermittedVol xs
    let forbV := totalForbiddenVol xs
    if h_ge : permV ≥ 60 * forbV then
      ⟨_, .sixty_fold_met forbItems rfl h_ne permV forbV rfl rfl h_ge⟩
    else
      ⟨_, .below_sixty_fold forbItems rfl h_ne permV forbV rfl rfl (Nat.lt_of_not_ge h_ge)⟩

/-- **Strong Soundness Theorem (`Siman98Deriv`):**
`deriveSiman98` agrees with `evalSiman98Verdict` on `floorRuling` across ALL ingredient lists. -/
theorem deriveSiman98_eq_eval (xs : List PotIngredient) :
    (deriveSiman98 xs).1.floorRuling = (evalSiman98Verdict xs).floorRuling := by
  unfold deriveSiman98 evalSiman98Verdict Seif01.evalBitulRatioVerdict Seif01.evalBitulRatioOutcome
  dsimp only
  by_cases h_emp : (positiveForbiddenItems xs).isEmpty = true
  · simp [h_emp, ScopedVerdict.floorRuling]
  · simp only [h_emp, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    by_cases h_ge : totalPermittedVol xs ≥ 60 * totalForbiddenVol xs
    · have h60 : meetsSixtyFold (totalPermittedVol xs) (totalForbiddenVol xs) = true :=
        (hasSixtyFold_iff_ge _ _).mpr h_ge
      simp [h_ge, h60, ScopedVerdict.floorRuling]
    · have h60 : meetsSixtyFold (totalPermittedVol xs) (totalForbiddenVol xs) = false := by
        unfold meetsSixtyFold
        cases h : hasSixtyFold (totalPermittedVol xs) (totalForbiddenVol xs) with
        | false => rfl
        | true => exact False.elim (h_ge ((hasSixtyFold_iff_ge _ _).mp h))
      simp [h_ge, h60, ScopedVerdict.floorRuling]

end HalachaLib.YorehDeah.Siman98
