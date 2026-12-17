import HalachaLib.Spec.YorehDeah.Siman98
import HalachaLib.Text.YorehDeah.Siman98

/-!
# `HalachaLib.Proofs.YorehDeah.Siman98` — Derivations, Soundness & SA YD 98:9 Proofs

All proof machinery for SA YD 98:1 & 98:9 (*Bitul b'Shishim* & distinct *issurim*):
- Volume arithmetic lemmas & 60× monotonicity (`pot_bitul_monotone_in_permitted`)
- Distinct-*issur* independence (`sa_98_9_distinct_issurim_join_heter`)
- *D'Oraisa* / *D'Rabbanan* tier separation (`sa_98_9_batel_doraisa_does_not_upgrade_derabanan`)
- Universal order-invariance of *D'Oraisa* > *D'Rabbanan* and *Kares* > *Lav*
  (`strictestFailingIssur_preserves_doraisa`, `strictestFailingIssur_preserves_kares`,
   `sa_98_9_doraisa_beats_derabanan_regardless_of_order`)
- Constructive `Type`-valued derivation (`Siman98Deriv`) and strong soundness (`deriveSiman98_eq_eval`)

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

/-! ## 2. Distinct *Issurim*, Tier Separation & Order-Invariance Theorems (SA YD 98:9) -/

private theorem foldl_strictestFailing_ge
    (fs : List FailingIssur) (init : Option FailingIssur) :
    match fs.foldl (fun acc f =>
      match acc with
      | none => some f
      | some best => if f.severity.rank > best.severity.rank then some f else some best) init with
    | none => init = none ∧ fs = []
    | some best =>
      (∀ i, init = some i → i.severity.rank ≤ best.severity.rank) ∧
      (∀ f ∈ fs, f.severity.rank ≤ best.severity.rank) := by
  induction fs generalizing init with
  | nil =>
    cases init with
    | none => simp
    | some i => simp
  | cons f rest ih =>
    simp only [List.foldl_cons]
    cases init with
    | none =>
      have h := ih (some f)
      cases hres : rest.foldl (fun acc g =>
        match acc with
        | none => some g
        | some best => if g.severity.rank > best.severity.rank then some g else some best) (some f) with
      | none =>
        rw [hres] at h
        cases h.1
      | some best =>
        rw [hres] at h
        refine ⟨(fun i hi => by cases hi), fun g hg => ?_⟩
        cases List.mem_cons.mp hg with
        | inl heq => rw [heq]; exact h.1 f rfl
        | inr hmem => exact h.2 g hmem
    | some i =>
      by_cases hgt : f.severity.rank > i.severity.rank
      · simp only [hgt, ↓reduceIte]
        have h := ih (some f)
        cases hres : rest.foldl (fun acc g =>
          match acc with
          | none => some g
          | some best => if g.severity.rank > best.severity.rank then some g else some best) (some f) with
        | none =>
          rw [hres] at h
          cases h.1
        | some best =>
          rw [hres] at h
          refine ⟨fun i' hi' => ?_, fun g hg => ?_⟩
          · cases hi'
            have hf := h.1 f rfl
            omega
          · cases List.mem_cons.mp hg with
            | inl heq => rw [heq]; exact h.1 f rfl
            | inr hmem => exact h.2 g hmem
      · simp only [hgt, ↓reduceIte]
        have h := ih (some i)
        cases hres : rest.foldl (fun acc g =>
          match acc with
          | none => some g
          | some best => if g.severity.rank > best.severity.rank then some g else some best) (some i) with
        | none =>
          rw [hres] at h
          cases h.1
        | some best =>
          rw [hres] at h
          refine ⟨fun i' hi' => ?_, fun g hg => ?_⟩
          · cases hi'
            exact h.1 i rfl
          · cases List.mem_cons.mp hg with
            | inl heq =>
              rw [heq]
              have hi_le := h.1 i rfl
              omega
            | inr hmem => exact h.2 g hmem

/-- **Universal Order-Invariant Max-Severity Theorem (SA YD 98:9):**
For EVERY failing *issur* `f ∈ fs`, `strictestFailingIssur? fs` returns `some best` with
`f.severity.rank ≤ best.severity.rank` regardless of list order! -/
theorem strictestFailingIssur_dominates_all
    (fs : List FailingIssur) (f : FailingIssur) (hmem : f ∈ fs) :
    ∃ best, strictestFailingIssur? fs = some best ∧ f.severity.rank ≤ best.severity.rank := by
  unfold strictestFailingIssur?
  have h := foldl_strictestFailing_ge fs none
  cases hres : fs.foldl (fun acc g =>
    match acc with
    | none => some g
    | some best => if g.severity.rank > best.severity.rank then some g else some best) none with
  | none =>
    rw [hres] at h
    rcases h with ⟨_, hnil⟩
    subst hnil
    cases hmem
  | some best =>
    rw [hres] at h
    exact ⟨best, hres, h.2 f hmem⟩

private theorem doraisa_rank_gt_derabanan (iss : IssurId) :
    (issurSeverityForPot iss .doraisa).rank > 1 := by
  cases iss <;> simp [issurSeverityForPot, ProhibitionSeverity.rank, DoraisaRung.rank]

private theorem rank_gt_one_implies_doraisa (f : FailingIssur) (h : f.severity.rank > 1) :
    f.tier = .doraisa := by
  rcases f with ⟨fi, ft, _, _⟩
  cases ft with
  | doraisa => rfl
  | derabanan =>
    change (ProhibitionSeverity.derabanan).rank > 1 at h
    simp [ProhibitionSeverity.rank] at h

/-- **Universal *D'Oraisa* Order-Invariance Theorem (SA YD 98:9):**
If ANY failing *issur* `f ∈ fs` has `tier = .doraisa`, then `strictestFailingIssur? fs` ALWAYS
selects a `.doraisa` failing *issur* — regardless of how many `.derabanan` *issurim* appear
earlier in the list! -/
theorem strictestFailingIssur_preserves_doraisa
    (fs : List FailingIssur) (f : FailingIssur)
    (hmem : f ∈ fs) (hdor : f.tier = .doraisa) :
    ∃ best, strictestFailingIssur? fs = some best ∧ best.tier = .doraisa := by
  rcases strictestFailingIssur_dominates_all fs f hmem with ⟨best, hbest, hle⟩
  have hgt : f.severity.rank > 1 := by
    change (issurSeverityForPot f.issur f.tier).rank > 1
    rw [hdor]
    exact doraisa_rank_gt_derabanan f.issur
  exact ⟨best, hbest, rank_gt_one_implies_doraisa best (by omega)⟩

/-- **Universal *Kares* Order-Invariance Theorem (SA YD 98:9):**
If ANY failing *issur* `f ∈ fs` is *D'Oraisa* `.dam` (*Kares*), then `strictestFailingIssur? fs`
ALWAYS selects a *Kares*-rank failing *issur* regardless of list order! -/
theorem strictestFailingIssur_preserves_kares
    (fs : List FailingIssur) (f : FailingIssur)
    (hmem : f ∈ fs) (hdam : f.issur = .dam) (hdor : f.tier = .doraisa) :
    ∃ best, strictestFailingIssur? fs = some best ∧ best.severity = .doraisa .kares := by
  rcases strictestFailingIssur_dominates_all fs f hmem with ⟨best, hbest, hle⟩
  have hfk : f.severity.rank = 5 := by
    change (issurSeverityForPot f.issur f.tier).rank = 5
    rw [hdam, hdor]
    rfl
  rw [hfk] at hle
  have hbk : best.severity = .doraisa .kares := by
    rcases best with ⟨bi, bt, _, _⟩
    cases bt with
    | derabanan =>
      change 5 ≤ 1 at hle
      omega
    | doraisa =>
      cases bi with
      | dam => rfl
      | basarBeChalav => change 5 ≤ 4 at hle; omega
      | maachalosAsuros => change 5 ≤ 4 at hle; omega
      | marisAyin => change 5 ≤ 2 at hle; omega
      | custom _ => change 5 ≤ 2 at hle; omega
  exact ⟨best, hbest, hbk⟩

/-- **SA YD 98:9 Verification (Distinct *Issurim* Join *Heter*):**
59mL soup + 1mL blood (`.dam`) + 1mL cheilev (`.maachalosAsuros`) → **`MUTAR`**
(each distinct *issur* joins the 59mL of *heter* to reach 60× against the other!),
whereas 59mL soup + 1mL blood + 1mL blood (same *issur*) → **`ASSUR (D'Oraisa)`**! -/
theorem sa_98_9_distinct_issurim_join_heter :
    let potDistinct : List PotIngredient :=
      [ ⟨"soup",    .permitted, 59, false, false, false⟩,
        ⟨"blood",   .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"cheilev", .forbidden .maachalosAsuros .doraisa, 1, false, false, false⟩ ]
    let potSame : List PotIngredient :=
      [ ⟨"soup",    .permitted, 59, false, false, false⟩,
        ⟨"blood 1", .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"blood 2", .forbidden .dam .doraisa, 1, false, false, false⟩ ]
    (evalSiman98Verdict potDistinct).floorRuling = .mutar ∧
    (evalSiman98Verdict potSame).floorRuling = .assur .doraisa := by
  decide

/-- **SA YD 98:9 Tier-Separation Verification:**
When a *D'Oraisa* item is nullified in 60× (`1` mL in `500 + 10` mL), a non-nullified
*D'Rabbanan* item (`10` mL in `501` mL) yields **`ASSUR (D'Rabbanan)`**, NOT `D'Oraisa`
(both for distinct *issurim* AND for mixed-tier items of the same *issur*)! -/
theorem sa_98_9_batel_doraisa_does_not_upgrade_derabanan :
    let potDistinct : List PotIngredient :=
      [ ⟨"soup",      .permitted, 500, false, false, false⟩,
        ⟨"blood",     .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"poultry+m", .forbidden .basarBeChalav .derabanan, 10, false, false, false⟩ ]
    let potSameIssur : List PotIngredient :=
      [ ⟨"soup",      .permitted, 600, false, false, false⟩,
        ⟨"beef+milk", .forbidden .basarBeChalav .doraisa, 1, false, false, false⟩,
        ⟨"chick+m",   .forbidden .basarBeChalav .derabanan, 10, false, false, false⟩ ]
    (evalSiman98Verdict potDistinct).floorRuling = .assur .derabanan ∧
    (evalSiman98Verdict potSameIssur).floorRuling = .assur .derabanan := by
  decide

/-- **Order-Invariance Regression (*D'Oraisa* Beats *D'Rabbanan* & *Kares* Beats *Lav*):**
Regardless of ingredient list order, failing `.doraisa` beats failing `.derabanan`, and failing
`.dam` (*Kares*) beats failing `.maachalosAsuros` (*Lav*)! -/
theorem sa_98_9_doraisa_beats_derabanan_regardless_of_order :
    let potDerFirst : List PotIngredient :=
      [ ⟨"soup",     .permitted, 40, false, false, false⟩,
        ⟨"rabbinic", .forbidden .basarBeChalav .derabanan, 1, false, false, false⟩,
        ⟨"blood",    .forbidden .dam .doraisa, 1, false, false, false⟩ ]
    let potDorFirst : List PotIngredient :=
      [ ⟨"soup",     .permitted, 40, false, false, false⟩,
        ⟨"blood",    .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"rabbinic", .forbidden .basarBeChalav .derabanan, 1, false, false, false⟩ ]
    (evalSiman98Verdict potDerFirst).floorRuling = .assur .doraisa ∧
    (evalSiman98Verdict potDorFirst).floorRuling = .assur .doraisa := by
  decide

/-! ## 3. Constructive `Type`-Valued Derivation (`Siman98Deriv`) & Soundness -/

/-- Constructive `Type`-valued derivation for SA YD 98:1 & 98:9 per-*issur* 60× *Bitul b'Shishim*. -/
inductive Siman98Deriv (xs : List PotIngredient) : ScopedVerdict → Type where
  | no_forbidden
      (h_empty : (positiveForbiddenItems xs).isEmpty = true) :
      Siman98Deriv xs (.notApplicable (.custom "Taaruvos") anchorYD98_no_issur.toCitation)
  | below_sixty_fold
      (forbItems : List PotIngredient)
      (h_forb : forbItems = positiveForbiddenItems xs)
      (h_ne : forbItems.isEmpty = false)
      (failing : List FailingIssur)
      (h_failing : failing = failingIssurim xs)
      (strictest : FailingIssur)
      (h_strict : strictestFailingIssur? failing = some strictest) :
      Siman98Deriv xs
        (.applies strictest.issur strictest.tier anchorYD98_9_distinct_issurim.toCitation)
  | sixty_fold_met
      (forbItems : List PotIngredient)
      (h_forb : forbItems = positiveForbiddenItems xs)
      (h_ne : forbItems.isEmpty = false)
      (h_no_fail : strictestFailingIssur? (failingIssurim xs) = none) :
      Siman98Deriv xs
        (.notApplicable ((primaryForbiddenIssur? forbItems).getD (.custom "Taaruvos"))
          anchorYD98_1_bitul_ok.toCitation)

/-- Exhaustive constructive deriver for SA YD 98:1 & 98:9 per-*issur* 60× *Bitul b'Shishim*. -/
def deriveSiman98 (xs : List PotIngredient) : Σ v : ScopedVerdict, Siman98Deriv xs v :=
  let forbItems := positiveForbiddenItems xs
  if h_empty : forbItems.isEmpty = true then
    ⟨_, .no_forbidden h_empty⟩
  else
    have h_ne : forbItems.isEmpty = false := Bool.eq_false_iff.mpr h_empty
    let failing := failingIssurim xs
    match h_strict : strictestFailingIssur? failing with
    | some strictest =>
      ⟨_, .below_sixty_fold forbItems rfl h_ne failing rfl strictest h_strict⟩
    | none =>
      ⟨_, .sixty_fold_met forbItems rfl h_ne h_strict⟩

/-- **Strong Soundness Theorem (`Siman98Deriv`):**
`deriveSiman98` agrees with `evalSiman98Verdict` on `floorRuling` across ALL ingredient lists. -/
theorem deriveSiman98_eq_eval (xs : List PotIngredient) :
    (deriveSiman98 xs).1.floorRuling = (evalSiman98Verdict xs).floorRuling := by
  unfold deriveSiman98 evalSiman98Verdict Seif09.evalDistinctIssurimVerdict
    Seif09.seif_98_9_distinctIssurim
  dsimp only
  by_cases h_emp : (positiveForbiddenItems xs).isEmpty = true
  · simp [h_emp, ScopedVerdict.floorRuling]
  · simp only [h_emp, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    split
    · next strictest h_strict =>
      simp only [h_strict]
      cases strictest.tier <;> simp [ScopedVerdict.floorRuling]
    · next h_strict =>
      simp [h_strict, ScopedVerdict.floorRuling]

end HalachaLib.YorehDeah.Siman98
