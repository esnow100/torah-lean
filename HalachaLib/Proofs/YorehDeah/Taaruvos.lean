import HalachaLib.Spec.YorehDeah.Taaruvos

/-!
# `HalachaLib.Proofs.YorehDeah.Taaruvos` — Derivations, Soundness Proofs & Receipts (YD 92, 98–101)

All proof machinery, constructive `Type`-valued derivations (`PotBitulDeriv`, `ChananDeriv`),
strong soundness theorems (`derivePotBitul_eq_eval`, `deriveChanan_eq_eval`), arithmetic and
structural invariants, trace-equivalence proofs, *L'Kuli Alma* universality proofs, and 4-part
`PsakReceipt` entrypoints for *Ta'aruvos*, *Bitul b'Shishim*, and *Chanan* (YD 92, 98–101).

Strictly separated from `HalachaLib.Spec.YorehDeah.Taaruvos` via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Taaruvos

open HalachaLib

/-! ## 1. Arithmetic & Structural Theorems on Multi-Ingredient Pots (SA YD 98–101) -/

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

/-- **Pot Bitul Monotonicity Theorem:** Adding any permitted ingredient to a pot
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

/-- **Beryah Invariant Theorem (SA YD 100:1):** If a pot contains ANY whole
forbidden *Beryah* (`vol > 0`), `evalCookedPotBitul` ALWAYS forbids the pot at a
tier at least as strict as the *Beryah*'s own tier — no matter how many permitted
ingredients or how large their volumes are! -/
theorem beryah_never_nullified_at_any_volume
    (b : PotIngredient) (others : List PotIngredient)
    (iss : IssurId) (tier : NormTier) (intent : Bool) (ctx : RulingContext)
    (h_forb : b.status = .forbidden iss tier)
    (h_pos : 0 < b.volume)
    (h_beryah : b.isBeryah = true) :
    ∃ t, (evalCookedPotBitul ⟨b :: others, intent, ctx⟩).floorRuling = .assur t ∧
      (Ruling.assur tier).severity ≤ (Ruling.assur t).severity := by
  have hb_forb : b.isForbidden = true := by
    rcases b with ⟨n, st, v, ber, ch, ma⟩
    simp only at h_forb
    subst h_forb
    rfl
  have hb_keep : (b.isForbidden && decide (b.volume > 0)) = true := by
    simp [hb_forb, h_pos]
  have hforb_cons : (b :: others).filter (fun x => x.isForbidden && x.volume > 0) =
      b :: others.filter (fun x => x.isForbidden && x.volume > 0) := by
    simp [hb_keep]
  unfold evalCookedPotBitul
  dsimp only
  rw [hforb_cons]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  cases h60 : hasSixtyFold (totalPermittedVol (b :: others)) (totalForbiddenVol (b :: others)) with
  | false =>
    refine ⟨strictestForbiddenTier (b :: others.filter (fun x => x.isForbidden && x.volume > 0)),
            ?_, tier_le_strictest b _ iss tier (List.mem_cons_self ..) h_forb⟩
    simp [Seif98_99.evalRatioAndEinMevatlin, h60, ScopedVerdict.floorRuling]
  | true =>
    have hlock : Seif100_101.detectLock (b :: others.filter (fun x => x.isForbidden && x.volume > 0)) =
        some .beryah := by
      unfold Seif100_101.detectLock
      simp [h_beryah]
    have hb_mem_locked : b ∈ lockedItems (b :: others.filter (fun x => x.isForbidden && x.volume > 0)) .beryah := by
      unfold lockedItems
      simp [h_beryah]
    refine ⟨strictestForbiddenTier (lockedItems (b :: others.filter (fun x => x.isForbidden && x.volume > 0)) .beryah),
            ?_, tier_le_strictest b _ iss tier hb_mem_locked h_forb⟩
    simp [hlock, Seif100_101.evalLockVerdict, ScopedVerdict.floorRuling]

/-- **Systemic No-Downgrade Invariant (*Ein Mevatlin*):**
Setting `intentionalNullification := true` can NEVER weaken a pot's ruling
severity (e.g., it can NEVER downgrade a `< 60×` *D'Oraisa* mixture to *D'Rabbanan*). -/
theorem intentional_nullification_never_weakens_pot_ruling (pot : CookedPot) :
    (evalCookedPotBitul { pot with intentionalNullification := false }).floorRuling.severity ≤
    (evalCookedPotBitul { pot with intentionalNullification := true }).floorRuling.severity := by
  rcases pot with ⟨ings, intent, ctx⟩
  unfold evalCookedPotBitul
  dsimp only
  split
  · exact Nat.le_refl _
  · cases h60 : hasSixtyFold (totalPermittedVol ings) (totalForbiddenVol ings) with
    | false =>
      simp [Seif98_99.evalRatioAndEinMevatlin, h60, ScopedVerdict.floorRuling, Ruling.severity]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hlock : Seif100_101.detectLock (ings.filter (fun x => x.isForbidden && x.volume > 0)) with
      | some lock =>
        cases lock <;> exact Nat.le_refl _
      | none =>
        unfold Seif98_99.evalRatioAndEinMevatlin
        cases ctx <;> simp [h60, ScopedVerdict.floorRuling, Ruling.severity]

/-! ## 2. Trace Equivalence, *L'Kuli Alma* & Arithmetic Theorems for *Chanan* (SA YD 92:1–4) -/

/-- **Exact Trace Equivalence Theorem (`Taaruvos`):**
Evaluating `evalChananRestOfPotTree sc` under ANY valuation `v` yields the
exact same `ScopedVerdict` as `evalChananRestOfPot sc` under `ChananOnOtherIssurimRule`. -/
theorem evalChananRestOfPotTree_eval (sc : ChananDropScenario) (v : String → Bool) :
    (evalChananRestOfPotTree sc).eval v =
      (letI : ChananOnOtherIssurimRule := ⟨v disputeChananOnOtherIssurim.id⟩
       evalChananRestOfPot sc) := by
  unfold evalChananRestOfPotTree
  cases h0 : (sc.dropVol == 0)
  · cases hs : sc.stirredOrCovered
    · cases hp : hasSixtyFold sc.pieceVol sc.dropVol
      · cases hk : sc.dropKind
        · simp [evalChananRestOfPot, Seif92_1_4.evalRestOfPot,
                Seif92_1_4.effectiveForbiddenVol, Seif92_1_4.chananAppliesForKind,
                h0, hs, hp, hk]
        · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure,
                     DisputeTree.eval_bind, DisputeTree.eval_leaf]
          rw [DisputeTree.eval_ask]
      · simp [evalChananRestOfPot, Seif92_1_4.evalRestOfPot, h0, hs, hp]
    · simp [evalChananRestOfPot, Seif92_1_4.evalRestOfPot, h0, hs]
  · simp [evalChananRestOfPot, Seif92_1_4.evalRestOfPot, h0]

/-- **Universal *L'Kuli Alma* Outcome Theorem (`Chanan`):**
Whenever `evalChananResolution sc` is *L'Kuli Alma*, BOTH `ruling` and
`posekBoundaries` are guaranteed identical for Mechaber (`false`) and Rema (`true`). -/
theorem evalChananResolution_kuliAlma_universal_outcome
    (sc : ChananDropScenario)
    (h_kuli : (evalChananResolution sc).isKuliAlma = true)
    (b1 b2 : Bool) :
    (letI : ChananOnOtherIssurimRule := ⟨b1⟩; combineVerdicts [evalChananRestOfPot sc]).outcomeKey =
    (letI : ChananOnOtherIssurimRule := ⟨b2⟩; combineVerdicts [evalChananRestOfPot sc]).outcomeKey := by
  let v1 : String → Bool := fun _ => b1
  let v2 : String → Bool := fun _ => b2
  have h1 := combineVerdictTrees_eval_outcomeKey v1 [evalChananRestOfPotTree sc]
  have h2 := combineVerdictTrees_eval_outcomeKey v2 [evalChananRestOfPotTree sc]
  have hu := DisputeTree.toResolution_kuliAlma_universal_outcome
    (combineVerdictTrees [evalChananRestOfPotTree sc]) h_kuli v1 v2
  simp only [List.map_cons, List.map_nil, evalChananRestOfPotTree_eval] at h1 h2
  rw [← h1, ← h2]
  exact hu

/-- **Theorem 1 (*Chanan* Volume Amplification):**
Whenever a non-zero drop lands on an unstirred piece that lacks 60× locally
(`pieceVol < 60 * dropVol`), and *Chanan* applies (either *Basar B'Chalav* or
Rema's `appliesToOtherIssurim = true`), the forbidden volume strictly amplifies
from `dropVol` to `pieceVol + dropVol` (multiplying the required 60× threshold!). -/
theorem chanan_amplifies_required_volume
    [chananRule : ChananOnOtherIssurimRule]
    (sc : ChananDropScenario)
    (h_drop_pos : 0 < sc.dropVol)
    (h_piece_pos : 0 < sc.pieceVol)
    (h_unstirred : sc.stirredOrCovered = false)
    (h_piece_lt : sc.pieceVol < 60 * sc.dropVol)
    (h_chanan_on : sc.dropKind = .milkOnMeat ∨ chananRule.appliesToOtherIssurim = true) :
    effectiveForbiddenVolForPot sc = sc.pieceVol + sc.dropVol ∧
    60 * sc.dropVol < 60 * effectiveForbiddenVolForPot sc := by
  have h_ne : (sc.dropVol == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have h_no60 : hasSixtyFold sc.pieceVol sc.dropVol = false :=
    below_sixty_fold_fails_bitul sc.pieceVol sc.dropVol h_drop_pos h_piece_lt
  have h_eff : effectiveForbiddenVolForPot sc = sc.pieceVol + sc.dropVol := by
    unfold effectiveForbiddenVolForPot Seif92_1_4.effectiveForbiddenVol
    cases h_chanan_on with
    | inl h_milk =>
      simp [h_ne, h_unstirred, h_no60, h_milk, Seif92_1_4.chananAppliesForKind]
    | inr h_rem =>
      cases hk : sc.dropKind <;>
        simp [h_ne, h_unstirred, h_no60, h_rem, Seif92_1_4.chananAppliesForKind]
  exact ⟨h_eff, by omega⟩

/-- **Theorem 2 (Exact Mechaber vs. Rema *Chanan* Divergence Window — SA YD 92:4):**
For ANY *She'ar Issur* drop scenario (unstirred, `pieceVol < 60 * dropVol`, no
*Hefsed Merubah* override), inside the exact arithmetic window
`60 * dropVol ≤ restOfPotVol < 60 * (pieceVol + dropVol)`:
- **Mechaber (`false`)** rules the rest of the pot **`MUTAR`**,
- **Rema (`true`)** rules the rest of the pot **`ASSUR (D'Rabbanan)`** (Shach YD 92:4)! -/
theorem chanan_divergence_window
    (sc : ChananDropScenario)
    (h_other : sc.dropKind = .otherTorahIssur)
    (h_drop_pos : 0 < sc.dropVol)
    (h_unstirred : sc.stirredOrCovered = false)
    (h_no_hm : sc.hefsedMerubah = false)
    (h_piece_lt : sc.pieceVol < 60 * sc.dropVol)
    (h_ge_drop : sc.restOfPotVol ≥ 60 * sc.dropVol)
    (h_lt_chanan : sc.restOfPotVol < 60 * (sc.pieceVol + sc.dropVol)) :
    (letI : ChananOnOtherIssurimRule := ⟨false⟩; (evalChananRestOfPot sc).floorRuling = .mutar) ∧
    (letI : ChananOnOtherIssurimRule := ⟨true⟩;  (evalChananRestOfPot sc).floorRuling = .assur .derabanan) := by
  have h_ne : (sc.dropVol == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have h_no60_piece : hasSixtyFold sc.pieceVol sc.dropVol = false :=
    below_sixty_fold_fails_bitul sc.pieceVol sc.dropVol h_drop_pos h_piece_lt
  have h_60_drop : hasSixtyFold sc.restOfPotVol sc.dropVol = true := by
    unfold hasSixtyFold; simp [h_ge_drop]
  have h_60_whole : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol = true := by
    unfold hasSixtyFold; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    right; omega
  have h_no60_chanan : hasSixtyFold sc.restOfPotVol (sc.pieceVol + sc.dropVol) = false :=
    below_sixty_fold_fails_bitul sc.restOfPotVol (sc.pieceVol + sc.dropVol) (by omega) h_lt_chanan
  constructor
  · simp [evalChananRestOfPot, Seif92_1_4.evalRestOfPot,
          Seif92_1_4.chananAppliesForKind, h_other, h_ne, h_unstirred,
          h_no60_piece, h_60_whole, ScopedVerdict.floorRuling]
  · simp [evalChananRestOfPot, Seif92_1_4.evalRestOfPot, Seif92_1_4.effectiveForbiddenVol,
          Seif92_1_4.chananAppliesForKind, h_other, h_ne, h_unstirred,
          h_no_hm, h_no60_piece, h_60_drop, h_no60_chanan, ScopedVerdict.floorRuling]

/-- **M1 Regression (SA YD 92:4 *Ein Chanan b'She'ar Issurim*):**
For `dropVol = 2`, `pieceVol = 50`, `restOfPotVol = 100`, unstirred, `.otherTorahIssur`:
- **Mechaber (`false`)**: the hit piece does NOT become *neveilah*, so its permitted `pieceVol`
  joins `restOfPotVol` (`50 + 100 = 150 ≥ 120`) → **`MUTAR`**.
- **Rema (`true`)**: the hit piece becomes *Chanan*, so `restOfPotVol = 100 < 120` → **`ASSUR (D'Oraisa)`**! -/
theorem chanan_mechaber_piece_joins_rest_of_pot :
    let sc : ChananDropScenario :=
      { dropKind := .otherTorahIssur, dropVol := 2, pieceVol := 50,
        restOfPotVol := 100, stirredOrCovered := false, hefsedMerubah := false }
    (letI : ChananOnOtherIssurimRule := ⟨false⟩; (evalChananRestOfPot sc).floorRuling = .mutar) ∧
    (letI : ChananOnOtherIssurimRule := ⟨true⟩;  (evalChananRestOfPot sc).floorRuling = .assur .doraisa) := by
  decide

/-- **Tier-Ceiling Invariant (Shach YD 92:4):**
When a *She'ar Issur* drop has 60× in `restOfPotVol` against the original drop
(`restOfPotVol ≥ 60 * dropVol`), `evalChananRestOfPot` NEVER rules `.assur .doraisa`
(under any `ChananOnOtherIssurimRule`, `stirredOrCovered`, or `hefsedMerubah`). -/
theorem chanan_shear_issur_with_60x_against_drop_never_doraisa
    [chananRule : ChananOnOtherIssurimRule]
    (sc : ChananDropScenario)
    (h_other : sc.dropKind = .otherTorahIssur)
    (h_ge_drop : sc.restOfPotVol ≥ 60 * sc.dropVol) :
    (evalChananRestOfPot sc).floorRuling ≠ .assur .doraisa := by
  have h_60_rest : hasSixtyFold sc.restOfPotVol sc.dropVol = true := by
    unfold hasSixtyFold; simp [h_ge_drop]
  have h_60_whole : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol = true := by
    unfold hasSixtyFold; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    right; omega
  unfold evalChananRestOfPot Seif92_1_4.evalRestOfPot
  by_cases h0 : sc.dropVol = 0
  · simp [h0, ScopedVerdict.floorRuling]
  · have h_ne : (sc.dropVol == 0) = false := by simp [h0]
    cases hs : sc.stirredOrCovered
    · cases hp : hasSixtyFold sc.pieceVol sc.dropVol
      · cases hr : chananRule.appliesToOtherIssurim
        · simp [Seif92_1_4.chananAppliesForKind,
                h_other, h_ne, hr, h_60_whole, ScopedVerdict.floorRuling]
        · cases hc : hasSixtyFold sc.restOfPotVol (sc.pieceVol + sc.dropVol)
          · cases sc.hefsedMerubah <;>
              simp [Seif92_1_4.effectiveForbiddenVol, Seif92_1_4.chananAppliesForKind,
                    h_other, h_ne, hs, hp, hr, h_60_rest, hc, ScopedVerdict.floorRuling]
          · simp [Seif92_1_4.effectiveForbiddenVol, Seif92_1_4.chananAppliesForKind,
                  h_other, h_ne, hs, hp, hr, hc, ScopedVerdict.floorRuling]
      · simp [h_ne, ScopedVerdict.floorRuling]
    · simp [h_ne, h_60_whole, ScopedVerdict.floorRuling]

/-- **Hit-Piece Invariant (SA YD 92:1):**
Whenever a non-zero drop lands on an unstirred piece lacking 60× locally,
the hit piece itself is `ASSUR (D'Oraisa)` regardless of how large `restOfPotVol` is. -/
theorem hit_piece_assur_when_unstirred_below_60x
    (sc : ChananDropScenario)
    (h_drop_pos : 0 < sc.dropVol)
    (h_unstirred : sc.stirredOrCovered = false)
    (h_piece_lt : sc.pieceVol < 60 * sc.dropVol) :
    (evalChananHitPiece sc).floorRuling = .assur .doraisa := by
  have h_ne : (sc.dropVol == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have h_no60 : hasSixtyFold sc.pieceVol sc.dropVol = false :=
    below_sixty_fold_fails_bitul sc.pieceVol sc.dropVol h_drop_pos h_piece_lt
  simp [evalChananHitPiece, Seif92_1_4.evalHitPiece, h_ne, h_unstirred, h_no60,
        ScopedVerdict.floorRuling]

/-- **Theorem 3 (Stirring / Covering Prevents *Chanan* — SA YD 92:1–2):**
Even when `pieceVol < 60 * dropVol` AND `restOfPotVol < 60 * (pieceVol + dropVol)`
(which would forbid the pot under *Chanan*!), if the pot is stirred or covered
(`stirredOrCovered = true`) and `pieceVol + restOfPotVol ≥ 60 * dropVol`, the
entire pot is **`MUTAR` *L'Kuli Alma*** (for EVERY `ChananOnOtherIssurimRule`)! -/
theorem stirring_saves_pot_from_chanan
    [ChananOnOtherIssurimRule]
    (sc : ChananDropScenario)
    (h_stir : sc.stirredOrCovered = true)
    (h_60_whole : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol) :
    (evalChananRestOfPot sc).floorRuling = .mutar := by
  unfold evalChananRestOfPot Seif92_1_4.evalRestOfPot
  by_cases h0 : sc.dropVol = 0
  · simp [h0, ScopedVerdict.floorRuling]
  · have h_ne : (sc.dropVol == 0) = false := by simp [h0]
    have h_60 : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol = true := by
      unfold hasSixtyFold; simp [h_60_whole]
    simp [h_ne, h_stir, h_60, ScopedVerdict.floorRuling]

/-- **Theorem 4 (*Basar B'Chalav Chanan* is *L'Kuli Alma* with Zero Branching):**
When `dropKind = .milkOnMeat`, `disputeChananOnOtherIssurim` is never even queried
(`branchCount = 0`) and `evalChananResolution` is ALWAYS *L'Kuli Alma*! -/
theorem milk_drop_chanan_zero_branches
    (sc : ChananDropScenario)
    (h_milk : sc.dropKind = .milkOnMeat) :
    (evalChananRestOfPotTree sc).branchCount = 0 := by
  unfold evalChananRestOfPotTree
  by_cases h : (sc.dropVol == 0 || sc.stirredOrCovered || hasSixtyFold sc.pieceVol sc.dropVol) = true
  · simp [h, DisputeTree.branchCount]
  · simp [h, h_milk, DisputeTree.branchCount]

theorem milk_drop_chanan_is_kuli_alma
    (sc : ChananDropScenario)
    (h_milk : sc.dropKind = .milkOnMeat) :
    (evalChananResolution sc).isKuliAlma = true := by
  have h_leaf : evalChananRestOfPotTree sc =
      .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananRestOfPot sc) := by
    unfold evalChananRestOfPotTree
    by_cases h : (sc.dropVol == 0 || sc.stirredOrCovered || hasSixtyFold sc.pieceVol sc.dropVol) = true
    · simp [h]
    · simp [h, h_milk]
  simp [evalChananResolution, combineVerdictTrees, h_leaf, DisputeTree.bind, DisputeTree.map,
        DisputeTree.simplify, DisputeTree.pruneWith, DisputeTree.reduce,
        DisputeTree.toResolution, DisputeTree.toPositions, HalachicResolution.isKuliAlma]

/-! ## 3. Constructive `Type`-Valued Derivations (`PotBitulDeriv`, `ChananDeriv`) & Receipts -/

/-- Map an `(IssurId, NormTier)` pair to its canonical fine-grained `ProhibitionSeverity` rung
without ever overclaiming a stronger penalty than warranted. -/
def issurSeverity (iss : IssurId) : NormTier → ProhibitionSeverity
  | .derabanan => .derabanan
  | .doraisa =>
    match iss with
    | .dam             => .doraisa .kares
    | .basarBeChalav   => .doraisa .lav
    | .maachalosAsuros => .doraisa .lav
    | .marisAyin       => .doraisa .unspecified
    | .custom _        => .doraisa .unspecified

/-- Predicate distinguishing open `PosekBoundary` verdicts from closed formal verdicts. -/
def isNeedsPosek : ScopedVerdict → Bool
  | .needsPosek _ _ _ _ => true
  | .notApplicable _ _  => false
  | .applies _ _ _      => false

private theorem hasSixtyFold_iff_ge (perm forb : Nat) :
    hasSixtyFold perm forb = true ↔ perm ≥ 60 * forb := by
  unfold hasSixtyFold
  cases forb with
  | zero => simp
  | succ n => simp

/-! ### 3.1 Constructive Multi-Ingredient Pot *Bitul b'Shishim* Derivation (`PotBitulDeriv`) -/

/-- Emit distinct `IssurFinding`s for every forbidden item in `items`, preserving
all active *shemos issur* and fine-grained `ProhibitionSeverity` rungs (e.g., BOTH
`Ma'achalos Asuros [Lav]` AND `Dam [Kares]`). -/
def findingsForPotItems (items : List PotIngredient) (anchor : SourceAnchor) : List IssurFinding :=
  (items.filterMap fun x =>
    match x.status with
    | .permitted => none
    | .forbidden iss tier => some ⟨iss, issurSeverityForPot iss tier, anchor⟩).eraseDups

/-- Constructive `Type`-valued derivation for multi-ingredient pot *Bitul b'Shishim*
(SA YD 98–101), carrying exact `Nat` arithmetic witnesses (`permittedVol`, `forbiddenVol`,
`60 * forbiddenVol`, and `permittedVol ≥ 60 * forbiddenVol` or `permittedVol < 60 * forbiddenVol`).
Checks `< 60×` first (all forbidden items fail to nullify), and when `≥ 60×` attributes any
non-nullifiable lock strictly to its locked subset (`lockedItems`). -/
inductive PotBitulDeriv
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) :
    ScopedVerdict → Type where
  | no_forbidden
      (h_empty : (pot.filter (fun x => x.isForbidden && x.volume > 0)).isEmpty = true) :
      PotBitulDeriv pot ctx intentional
        (.notApplicable (.custom "Taaruvos") anchorYD98_no_issur.toCitation)
  | below_sixty_fold
      (forbItems : List PotIngredient)
      (h_forb : forbItems = pot.filter (fun x => x.isForbidden && x.volume > 0))
      (h_ne : forbItems.isEmpty = false)
      (permittedVol forbiddenVol : Nat)
      (h_perm : permittedVol = totalPermittedVol pot)
      (h_fvol : forbiddenVol = totalForbiddenVol pot)
      (h_lt : permittedVol < 60 * forbiddenVol) :
      PotBitulDeriv pot ctx intentional
        (.applies (primaryForbiddenIssur forbItems) (strictestForbiddenTier forbItems)
          anchorYD98_1_below_60.toCitation)
  | beryah_lock
      (forbItems locked : List PotIngredient)
      (h_forb : forbItems = pot.filter (fun x => x.isForbidden && x.volume > 0))
      (h_ne : forbItems.isEmpty = false)
      (permittedVol forbiddenVol : Nat)
      (h_perm : permittedVol = totalPermittedVol pot)
      (h_fvol : forbiddenVol = totalForbiddenVol pot)
      (h_ge : permittedVol ≥ 60 * forbiddenVol)
      (h_ber : forbItems.any (fun x => x.isBeryah) = true)
      (h_locked : locked = lockedItems forbItems .beryah) :
      PotBitulDeriv pot ctx intentional
        (.applies (primaryForbiddenIssur locked) (strictestForbiddenTier locked)
          anchorYD100_1_beryah.toCitation)
  | davar_chashuv_lock
      (forbItems locked : List PotIngredient)
      (h_forb : forbItems = pot.filter (fun x => x.isForbidden && x.volume > 0))
      (h_ne : forbItems.isEmpty = false)
      (permittedVol forbiddenVol : Nat)
      (h_perm : permittedVol = totalPermittedVol pot)
      (h_fvol : forbiddenVol = totalForbiddenVol pot)
      (h_ge : permittedVol ≥ 60 * forbiddenVol)
      (h_no_ber : forbItems.any (fun x => x.isBeryah) = false)
      (h_chashuv : forbItems.any (fun x => x.isDavarChashuv) = true)
      (h_locked : locked = lockedItems forbItems .davarChashuv) :
      PotBitulDeriv pot ctx intentional
        (.applies (primaryForbiddenIssur locked) (strictestForbiddenTier locked)
          anchorYD101_1_davar_chashuv.toCitation)
  | sole_maamid_lock
      (forbItems locked : List PotIngredient)
      (h_forb : forbItems = pot.filter (fun x => x.isForbidden && x.volume > 0))
      (h_ne : forbItems.isEmpty = false)
      (permittedVol forbiddenVol : Nat)
      (h_perm : permittedVol = totalPermittedVol pot)
      (h_fvol : forbiddenVol = totalForbiddenVol pot)
      (h_ge : permittedVol ≥ 60 * forbiddenVol)
      (h_no_ber : forbItems.any (fun x => x.isBeryah) = false)
      (h_no_chashuv : forbItems.any (fun x => x.isDavarChashuv) = false)
      (h_maamid : forbItems.any (fun x => x.isSoleMaamid) = true)
      (h_locked : locked = lockedItems forbItems .soleMaamid) :
      PotBitulDeriv pot ctx intentional
        (.applies (primaryForbiddenIssur locked) (strictestForbiddenTier locked)
          anchorYD99_maamid_sole.toCitation)
  | ein_mevatlin_lchatchila
      (forbItems : List PotIngredient)
      (h_forb : forbItems = pot.filter (fun x => x.isForbidden && x.volume > 0))
      (h_ne : forbItems.isEmpty = false)
      (permittedVol forbiddenVol : Nat)
      (h_perm : permittedVol = totalPermittedVol pot)
      (h_fvol : forbiddenVol = totalForbiddenVol pot)
      (h_ge : permittedVol ≥ 60 * forbiddenVol)
      (h_no_ber : forbItems.any (fun x => x.isBeryah) = false)
      (h_no_chashuv : forbItems.any (fun x => x.isDavarChashuv) = false)
      (h_no_maamid : forbItems.any (fun x => x.isSoleMaamid) = false)
      (h_ein : (intentional || ctx == .lchatchila) = true) :
      PotBitulDeriv pot ctx intentional
        (.applies (primaryForbiddenIssur forbItems) .derabanan
          anchorYD99_5_ein_mevatlin.toCitation)
  | bitul_bshishim_ok
      (forbItems : List PotIngredient)
      (h_forb : forbItems = pot.filter (fun x => x.isForbidden && x.volume > 0))
      (h_ne : forbItems.isEmpty = false)
      (permittedVol forbiddenVol : Nat)
      (h_perm : permittedVol = totalPermittedVol pot)
      (h_fvol : forbiddenVol = totalForbiddenVol pot)
      (h_ge : permittedVol ≥ 60 * forbiddenVol)
      (h_no_ber : forbItems.any (fun x => x.isBeryah) = false)
      (h_no_chashuv : forbItems.any (fun x => x.isDavarChashuv) = false)
      (h_no_maamid : forbItems.any (fun x => x.isSoleMaamid) = false)
      (h_no_ein : (intentional || ctx == .lchatchila) = false) :
      PotBitulDeriv pot ctx intentional
        (.notApplicable (primaryForbiddenIssur forbItems)
          anchorYD98_1_bitul_ok.toCitation)

def PotBitulDeriv.findings
    {pot : List PotIngredient} {ctx : RulingContext} {intentional : Bool} {v : ScopedVerdict} :
    PotBitulDeriv pot ctx intentional v → List IssurFinding
  | .no_forbidden _ => []
  | .below_sixty_fold forbItems _ _ _ _ _ _ _ =>
    findingsForPotItems forbItems anchorYD98_1_below_60
  | .beryah_lock _ locked _ _ _ _ _ _ _ _ _ =>
    findingsForPotItems locked anchorYD100_1_beryah
  | .davar_chashuv_lock _ locked _ _ _ _ _ _ _ _ _ _ =>
    findingsForPotItems locked anchorYD101_1_davar_chashuv
  | .sole_maamid_lock _ locked _ _ _ _ _ _ _ _ _ _ _ =>
    findingsForPotItems locked anchorYD99_maamid_sole
  | .ein_mevatlin_lchatchila forbItems _ _ _ _ _ _ _ _ _ _ _ =>
    [⟨primaryForbiddenIssur forbItems, .derabanan, anchorYD99_5_ein_mevatlin⟩]
  | .bitul_bshishim_ok _ _ _ _ _ _ _ _ _ _ _ _ => []

def PotBitulDeriv.toDerivationNode
    {pot : List PotIngredient} {ctx : RulingContext} {intentional : Bool} {v : ScopedVerdict} :
    PotBitulDeriv pot ctx intentional v → DerivationNode
  | .no_forbidden _ =>
    .node "Taaruvos.pot.no_forbidden"
      "No positive-volume forbidden ingredients in pot -> Not Applicable"
      anchorYD98_no_issur
      [("permittedVol", toString (totalPermittedVol pot)), ("forbiddenVol", "0")] [] []
  | .below_sixty_fold forbItems _ _ permV forbV _ _ _ =>
    let iss := primaryForbiddenIssur forbItems
    let sev := issurSeverityForPot iss (strictestForbiddenTier forbItems)
    .node "Taaruvos.pot.below_sixty_fold"
      s!"Insufficient 60x volume for Bitul b'Shishim -> ASSUR ({sev.pretty})"
      anchorYD98_1_below_60
      [("permittedVol", toString permV),
       ("forbiddenVol", toString forbV),
       ("threshold_60x", s!"60 * {forbV} = {60 * forbV}"),
       ("witness", s!"{permV} < {60 * forbV}")] [] []
  | .beryah_lock _ locked _ _ permV forbV _ _ _ _ _ =>
    let iss := primaryForbiddenIssur locked
    let sev := issurSeverityForPot iss (strictestForbiddenTier locked)
    .node "Taaruvos.pot.beryah_lock"
      s!"Whole forbidden creature (Beryah) is never nullified -> ASSUR ({sev.pretty})"
      anchorYD100_1_beryah
      [("permittedVol", toString permV),
       ("forbiddenVol", toString forbV),
       ("lock", "Beryah (YD 100:1)")] [] []
  | .davar_chashuv_lock _ locked _ _ permV forbV _ _ _ _ _ _ =>
    let iss := primaryForbiddenIssur locked
    let sev := issurSeverityForPot iss (strictestForbiddenTier locked)
    .node "Taaruvos.pot.davar_chashuv_lock"
      s!"Dignified forbidden piece (Davar Chashuv) is not nullified -> ASSUR ({sev.pretty})"
      anchorYD101_1_davar_chashuv
      [("permittedVol", toString permV),
       ("forbiddenVol", toString forbV),
       ("lock", "Davar Chashuv (YD 101:1)")] [] []
  | .sole_maamid_lock _ locked _ _ permV forbV _ _ _ _ _ _ _ =>
    let iss := primaryForbiddenIssur locked
    let sev := issurSeverityForPot iss (strictestForbiddenTier locked)
    .node "Taaruvos.pot.sole_maamid_lock"
      s!"Intrinsically forbidden sole Ma'amid is never nullified -> ASSUR ({sev.pretty})"
      anchorYD99_maamid_sole
      [("permittedVol", toString permV),
       ("forbiddenVol", toString forbV),
       ("lock", "Davar HaMa'amid (YD 87:11 / 99)")] [] []
  | .ein_mevatlin_lchatchila _ _ _ permV forbV _ _ _ _ _ _ _ =>
    .node "Taaruvos.pot.ein_mevatlin_lchatchila"
      "60x volume exists, but Ein Mevatlin Issur L'Chatchila forbids relying on bitul -> ASSUR (D'Rabbanan)"
      anchorYD99_5_ein_mevatlin
      [("permittedVol", toString permV),
       ("forbiddenVol", toString forbV),
       ("threshold_60x", s!"60 * {forbV} = {60 * forbV}"),
       ("witness", s!"{permV} >= {60 * forbV}"),
       ("intentionalNullification", toString intentional),
       ("context", ctx.pretty)] [] []
  | .bitul_bshishim_ok _ _ _ permV forbV _ _ _ _ _ _ _ =>
    .node "Taaruvos.pot.bitul_bshishim_ok"
      "Nullified in 60x b'dieved (Bitul b'Shishim) with no non-nullifiable lock -> Not Applicable"
      anchorYD98_1_bitul_ok
      [("permittedVol", toString permV),
       ("forbiddenVol", toString forbV),
       ("threshold_60x", s!"60 * {forbV} = {60 * forbV}"),
       ("witness", s!"{permV} >= {60 * forbV}")] [] []

/-- Exhaustive constructive deriver for multi-ingredient pot *Bitul b'Shishim* (SA YD 98–101). -/
def derivePotBitul
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) :
    Σ v : ScopedVerdict, PotBitulDeriv pot ctx intentional v :=
  let forbItems := pot.filter (fun x => x.isForbidden && x.volume > 0)
  if h_empty : forbItems.isEmpty = true then
    ⟨_, .no_forbidden h_empty⟩
  else
    have h_ne : forbItems.isEmpty = false := Bool.eq_false_iff.mpr h_empty
    let permV := totalPermittedVol pot
    let forbV := totalForbiddenVol pot
    if h_ge : permV ≥ 60 * forbV then
      if h_ber : forbItems.any (fun x => x.isBeryah) = true then
        ⟨_, .beryah_lock forbItems (lockedItems forbItems .beryah) rfl h_ne
              permV forbV rfl rfl h_ge h_ber rfl⟩
      else
        have h_no_ber : forbItems.any (fun x => x.isBeryah) = false := Bool.eq_false_iff.mpr h_ber
        if h_chashuv : forbItems.any (fun x => x.isDavarChashuv) = true then
          ⟨_, .davar_chashuv_lock forbItems (lockedItems forbItems .davarChashuv) rfl h_ne
                permV forbV rfl rfl h_ge h_no_ber h_chashuv rfl⟩
        else
          have h_no_chashuv : forbItems.any (fun x => x.isDavarChashuv) = false :=
            Bool.eq_false_iff.mpr h_chashuv
          if h_maamid : forbItems.any (fun x => x.isSoleMaamid) = true then
            ⟨_, .sole_maamid_lock forbItems (lockedItems forbItems .soleMaamid) rfl h_ne
                  permV forbV rfl rfl h_ge h_no_ber h_no_chashuv h_maamid rfl⟩
          else
            have h_no_maamid : forbItems.any (fun x => x.isSoleMaamid) = false :=
              Bool.eq_false_iff.mpr h_maamid
            if h_ein : (intentional || ctx == .lchatchila) = true then
              ⟨_, .ein_mevatlin_lchatchila forbItems rfl h_ne
                    permV forbV rfl rfl h_ge h_no_ber h_no_chashuv h_no_maamid h_ein⟩
            else
              have h_no_ein : (intentional || ctx == .lchatchila) = false :=
                Bool.eq_false_iff.mpr h_ein
              ⟨_, .bitul_bshishim_ok forbItems rfl h_ne
                    permV forbV rfl rfl h_ge h_no_ber h_no_chashuv h_no_maamid h_no_ein⟩
    else
      have h_lt : permV < 60 * forbV := Nat.lt_of_not_ge h_ge
      ⟨_, .below_sixty_fold forbItems rfl h_ne permV forbV rfl rfl h_lt⟩

/-- **Strong Soundness Theorem (`PotBitulDeriv`):**
`derivePotBitul` produces the EXACT same `floorRuling` as `evalPotBitul` across ALL pots,
contexts, and `intentional` flags! -/
theorem derivePotBitul_eq_eval
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) :
    (derivePotBitul pot ctx intentional).1.floorRuling =
      (evalPotBitul pot ctx intentional).floorRuling := by
  unfold derivePotBitul evalPotBitul evalCookedPotBitul
  dsimp only
  by_cases h_empty : (pot.filter (fun x => x.isForbidden && x.volume > 0)).isEmpty = true
  · simp [h_empty, ScopedVerdict.floorRuling]
  · simp only [h_empty]
    by_cases h_ge : totalPermittedVol pot ≥ 60 * totalForbiddenVol pot
    · have h60 : hasSixtyFold (totalPermittedVol pot) (totalForbiddenVol pot) = true :=
        (hasSixtyFold_iff_ge _ _).mpr h_ge
      simp only [h_ge, ↓reduceDIte, h60, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      unfold Seif100_101.detectLock
      by_cases h_ber : ((pot.filter (fun x => x.isForbidden && x.volume > 0)).any (fun x => x.isBeryah)) = true
      · simp [h_ber, Seif100_101.evalLockVerdict, ScopedVerdict.floorRuling]
      · simp only [h_ber]
        by_cases h_ch : ((pot.filter (fun x => x.isForbidden && x.volume > 0)).any (fun x => x.isDavarChashuv)) = true
        · simp [h_ch, Seif100_101.evalLockVerdict, ScopedVerdict.floorRuling]
        · simp only [h_ch]
          by_cases h_ma : ((pot.filter (fun x => x.isForbidden && x.volume > 0)).any (fun x => x.isSoleMaamid)) = true
          · simp [h_ma, Seif100_101.evalLockVerdict, ScopedVerdict.floorRuling]
          · simp only [h_ma]
            unfold Seif98_99.evalRatioAndEinMevatlin
            simp only [h60, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases h_ein : (intentional || ctx == .lchatchila) = true
            · simp [h_ein, ScopedVerdict.floorRuling]
            · simp [h_ein, ScopedVerdict.floorRuling]
    · have h60 : hasSixtyFold (totalPermittedVol pot) (totalForbiddenVol pot) = false := by
        cases h : hasSixtyFold (totalPermittedVol pot) (totalForbiddenVol pot) with
        | false => rfl
        | true => exact False.elim (h_ge ((hasSixtyFold_iff_ge _ _).mp h))
      simp [h_ge, h60, Seif98_99.evalRatioAndEinMevatlin, ScopedVerdict.floorRuling]

/-- Package a `PotBitulDeriv` into a proof-carrying `CertifiedStep`. -/
def derivePotBitulStep
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) : CertifiedStep :=
  let d := derivePotBitul pot ctx intentional
  { verdict := d.1, findings := d.2.findings, derivation := d.2.toDerivationNode }

/-! ### 3.2 Constructive *Chanan* Derivation (`ChananDeriv`) & Soundness -/

/-- Constructive `Type`-valued derivation for SA & Rema YD 92:1–4 *Chanan* drop evaluation,
carrying exact `Nat` arithmetic witnesses (`dropVol`, `pieceVol`, `restOfPotVol`, `effectiveVol`,
`60 * effectiveVol`) and recording `disputeChananOnOtherIssurim` in `disputesUsed` ONLY when
`sc.dropKind = .otherTorahIssur` and the *Chanan* trigger fires with
`sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol`. -/
inductive ChananDeriv [chananRule : ChananOnOtherIssurimRule] (sc : ChananDropScenario) :
    ScopedVerdict → Type where
  | zero_drop
      (h0 : sc.dropVol = 0) :
      ChananDeriv sc (.notApplicable sc.dropKind.issurId anchorYD92_1_zero_drop.toCitation)
  | stirred_covered_bitul_ok
      (hpos : 0 < sc.dropVol)
      (hstir : sc.stirredOrCovered = true)
      (h60 : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol) :
      ChananDeriv sc (.notApplicable sc.dropKind.issurId anchorYD92_1_2_stirred_covered_ok.toCitation)
  | stirred_covered_below_60
      (hpos : 0 < sc.dropVol)
      (hstir : sc.stirredOrCovered = true)
      (hlt : sc.pieceVol + sc.restOfPotVol < 60 * sc.dropVol) :
      ChananDeriv sc (.applies sc.dropKind.issurId .doraisa anchorYD92_1_2_stirred_covered_below60.toCitation)
  | piece_local_bitul_ok
      (hpos : 0 < sc.dropVol)
      (hunstir : sc.stirredOrCovered = false)
      (h60 : sc.pieceVol ≥ 60 * sc.dropVol) :
      ChananDeriv sc (.notApplicable sc.dropKind.issurId anchorYD92_1_hit_piece_local_60.toCitation)
  | bbc_chanan_bitul_ok
      (hpos : 0 < sc.dropVol)
      (hunstir : sc.stirredOrCovered = false)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hkind : sc.dropKind = .milkOnMeat)
      (effectiveVol : Nat) (heff : effectiveVol = sc.pieceVol + sc.dropVol)
      (h60 : sc.restOfPotVol ≥ 60 * effectiveVol) :
      ChananDeriv sc (.notApplicable .basarBeChalav anchorYD92_4_chanan_bbc_bitul_ok.toCitation)
  | bbc_chanan_doraisa
      (hpos : 0 < sc.dropVol)
      (hunstir : sc.stirredOrCovered = false)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hkind : sc.dropKind = .milkOnMeat)
      (effectiveVol : Nat) (heff : effectiveVol = sc.pieceVol + sc.dropVol)
      (hlt : sc.restOfPotVol < 60 * effectiveVol) :
      ChananDeriv sc (.applies .basarBeChalav .doraisa anchorYD92_4_chanan_bbc_doraisa.toCitation)
  | other_below_drop_60_doraisa
      (hpos : 0 < sc.dropVol)
      (hunstir : sc.stirredOrCovered = false)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hkind : sc.dropKind = .otherTorahIssur)
      (hlt_whole : sc.pieceVol + sc.restOfPotVol < 60 * sc.dropVol) :
      ChananDeriv sc (.applies .maachalosAsuros .doraisa anchorYD92_4_below_drop_60_doraisa.toCitation)
  | other_mechaber_no_chanan_ok
      (hpos : 0 < sc.dropVol)
      (hunstir : sc.stirredOrCovered = false)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hkind : sc.dropKind = .otherTorahIssur)
      (hrule : chananRule.appliesToOtherIssurim = false)
      (effectiveVol : Nat) (heff : effectiveVol = sc.dropVol)
      (h60_whole : sc.pieceVol + sc.restOfPotVol ≥ 60 * effectiveVol) :
      ChananDeriv sc (.notApplicable .maachalosAsuros anchorYD92_4_mechaber_shear_issur.toCitation)
  | other_rema_below_drop_60_doraisa
      (hpos : 0 < sc.dropVol)
      (hunstir : sc.stirredOrCovered = false)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hkind : sc.dropKind = .otherTorahIssur)
      (hrule : chananRule.appliesToOtherIssurim = true)
      (h60_whole : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol)
      (hlt_rest : sc.restOfPotVol < 60 * sc.dropVol) :
      ChananDeriv sc (.applies .maachalosAsuros .doraisa anchorYD92_4_below_drop_60_doraisa.toCitation)
  | other_rema_chanan_bitul_ok
      (hpos : 0 < sc.dropVol)
      (hunstir : sc.stirredOrCovered = false)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hkind : sc.dropKind = .otherTorahIssur)
      (hrule : chananRule.appliesToOtherIssurim = true)
      (effectiveVol : Nat) (heff : effectiveVol = sc.pieceVol + sc.dropVol)
      (h60 : sc.restOfPotVol ≥ 60 * effectiveVol) :
      ChananDeriv sc (.notApplicable .maachalosAsuros anchorYD92_4_chanan_bbc_bitul_ok.toCitation)
  | other_rema_chanan_derabanan
      (hpos : 0 < sc.dropVol)
      (hunstir : sc.stirredOrCovered = false)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hkind : sc.dropKind = .otherTorahIssur)
      (hrule : chananRule.appliesToOtherIssurim = true)
      (effectiveVol : Nat) (heff : effectiveVol = sc.pieceVol + sc.dropVol)
      (h60_drop : sc.restOfPotVol ≥ 60 * sc.dropVol)
      (hlt_eff : sc.restOfPotVol < 60 * effectiveVol)
      (hno_hm : sc.hefsedMerubah = false) :
      ChananDeriv sc (.applies .maachalosAsuros .derabanan anchorYD92_4_rema_chanan_shear_issur.toCitation)
  | other_rema_chanan_hefsed_merubah
      (hpos : 0 < sc.dropVol)
      (hunstir : sc.stirredOrCovered = false)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hkind : sc.dropKind = .otherTorahIssur)
      (hrule : chananRule.appliesToOtherIssurim = true)
      (effectiveVol : Nat) (heff : effectiveVol = sc.pieceVol + sc.dropVol)
      (h60_drop : sc.restOfPotVol ≥ 60 * sc.dropVol)
      (hlt_eff : sc.restOfPotVol < 60 * effectiveVol)
      (hhm : sc.hefsedMerubah = true) :
      ChananDeriv sc (.needsPosek .maachalosAsuros (.assur .derabanan)
        Seif92_1_4.hefsedMerubahQuestion anchorYD92_4_hefsed_merubah.toCitation)

def ChananDeriv.findings
    [ChananOnOtherIssurimRule] {sc : ChananDropScenario} {v : ScopedVerdict} :
    ChananDeriv sc v → List IssurFinding
  | .zero_drop _ => []
  | .stirred_covered_bitul_ok _ _ _ => []
  | .stirred_covered_below_60 _ _ _ =>
    let iss := sc.dropKind.issurId
    [⟨iss, issurSeverity iss .doraisa, anchorYD92_1_2_stirred_covered_below60⟩]
  | .piece_local_bitul_ok _ _ _ => []
  | .bbc_chanan_bitul_ok _ _ _ _ _ _ _ => []
  | .bbc_chanan_doraisa _ _ _ _ _ _ _ =>
    [⟨.basarBeChalav, .doraisa .lav, anchorYD92_4_chanan_bbc_doraisa⟩]
  | .other_below_drop_60_doraisa _ _ _ _ _ =>
    [⟨.maachalosAsuros, .doraisa .lav, anchorYD92_4_below_drop_60_doraisa⟩]
  | .other_mechaber_no_chanan_ok _ _ _ _ _ _ _ _ => []
  | .other_rema_below_drop_60_doraisa _ _ _ _ _ _ _ =>
    [⟨.maachalosAsuros, .doraisa .lav, anchorYD92_4_below_drop_60_doraisa⟩]
  | .other_rema_chanan_bitul_ok _ _ _ _ _ _ _ _ => []
  | .other_rema_chanan_derabanan _ _ _ _ _ _ _ _ _ _ =>
    [⟨.maachalosAsuros, .derabanan, anchorYD92_4_rema_chanan_shear_issur⟩]
  | .other_rema_chanan_hefsed_merubah _ _ _ _ _ _ _ _ _ _ =>
    [⟨.maachalosAsuros, .derabanan, anchorYD92_4_hefsed_merubah⟩]

def ChananDeriv.toDerivationNode
    [ChananOnOtherIssurimRule] {sc : ChananDropScenario} {v : ScopedVerdict} :
    ChananDeriv sc v → DerivationNode
  | .zero_drop _ =>
    .node "Taaruvos.chanan.zero_drop"
      "Zero forbidden drop volume -> Not Applicable"
      anchorYD92_1_zero_drop
      [("dropVol", "0"), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol)] [] []
  | .stirred_covered_bitul_ok _ _ _ =>
    let wholePot := sc.pieceVol + sc.restOfPotVol
    .node "Taaruvos.chanan.stirred_covered_bitul_ok"
      "Pot stirred/covered (gi'es/kis'ah) and whole pot >= 60x drop -> no Chanan, Not Applicable"
      anchorYD92_1_2_stirred_covered_ok
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString sc.dropVol),
       ("threshold_60x", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("witness", s!"{wholePot} >= {60 * sc.dropVol}")] [] []
  | .stirred_covered_below_60 _ _ _ =>
    let wholePot := sc.pieceVol + sc.restOfPotVol
    .node "Taaruvos.chanan.stirred_covered_below_60"
      "Pot stirred/covered, but whole pot < 60x drop -> ASSUR (D'Oraisa — Lav)"
      anchorYD92_1_2_stirred_covered_below60
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString sc.dropVol),
       ("threshold_60x", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("witness", s!"{wholePot} < {60 * sc.dropVol}")] [] []
  | .piece_local_bitul_ok _ _ _ =>
    .node "Taaruvos.chanan.piece_local_bitul_ok"
      "Hit piece alone >= 60x drop -> drop nullified locally, no Chanan -> Not Applicable"
      anchorYD92_1_hit_piece_local_60
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString sc.dropVol),
       ("threshold_60x", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("witness", s!"{sc.pieceVol} >= {60 * sc.dropVol}")] [] []
  | .bbc_chanan_bitul_ok _ _ _ _ effVol _ _ =>
    .node "Taaruvos.chanan.bbc_chanan_bitul_ok"
      "Basar B'Chalav Chanan fires on hit piece, but rest of pot >= 60x (piece + drop) -> Not Applicable (rest of pot)"
      anchorYD92_4_chanan_bbc_bitul_ok
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString effVol),
       ("threshold_60x", s!"60 * {effVol} = {60 * effVol}"),
       ("witness", s!"{sc.restOfPotVol} >= {60 * effVol}")] [] []
  | .bbc_chanan_doraisa _ _ _ _ effVol _ _ =>
    .node "Taaruvos.chanan.bbc_chanan_doraisa"
      "Basar B'Chalav Chanan amplifies forbidden volume to (piece + drop); rest of pot < 60x -> ASSUR (D'Oraisa — Lav)"
      anchorYD92_4_chanan_bbc_doraisa
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString effVol),
       ("threshold_60x", s!"60 * {effVol} = {60 * effVol}"),
       ("witness", s!"{sc.restOfPotVol} < {60 * effVol}")] [] []
  | .other_below_drop_60_doraisa _ _ _ _ _ =>
    let wholePot := sc.pieceVol + sc.restOfPotVol
    .node "Taaruvos.chanan.other_below_drop_60_doraisa"
      "Whole pot (piece + rest) lacks even 60x against the original Torah drop -> ASSUR (D'Oraisa — Lav) L'Kuli Alma"
      anchorYD92_4_below_drop_60_doraisa
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString sc.dropVol),
       ("threshold_60x", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("witness", s!"{wholePot} < {60 * sc.dropVol}")] [] []
  | .other_mechaber_no_chanan_ok _ _ _ _ _ effVol _ _ =>
    let wholePot := sc.pieceVol + sc.restOfPotVol
    .node "Taaruvos.chanan.other_mechaber_no_chanan_ok"
      "Mechaber (SA YD 92:4): no Chanan on She'ar Issurim; piece + rest of pot >= 60x drop -> Not Applicable"
      anchorYD92_4_mechaber_shear_issur
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString effVol),
       ("threshold_60x", s!"60 * {effVol} = {60 * effVol}"),
       ("witness", s!"{wholePot} >= {60 * effVol}")]
      [⟨disputeChananOnOtherIssurim, false⟩] []
  | .other_rema_below_drop_60_doraisa _ _ _ _ _ _ _ =>
    .node "Taaruvos.chanan.other_rema_below_drop_60_doraisa"
      "Rema (YD 92:4): hit piece became Chanan, so it cannot join rest of pot; rest of pot < 60x drop -> ASSUR (D'Oraisa — Lav)"
      anchorYD92_4_below_drop_60_doraisa
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString (sc.pieceVol + sc.dropVol)),
       ("threshold_60x_drop", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("witness", s!"{sc.restOfPotVol} < {60 * sc.dropVol}")]
      [⟨disputeChananOnOtherIssurim, true⟩] []
  | .other_rema_chanan_bitul_ok _ _ _ _ _ effVol _ _ =>
    .node "Taaruvos.chanan.other_rema_chanan_bitul_ok"
      "Rema (YD 92:4) applies Chanan to She'ar Issurim, and rest of pot >= 60x (piece + drop) -> Not Applicable"
      anchorYD92_4_chanan_bbc_bitul_ok
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString effVol),
       ("threshold_60x", s!"60 * {effVol} = {60 * effVol}"),
       ("witness", s!"{sc.restOfPotVol} >= {60 * effVol}")]
      [⟨disputeChananOnOtherIssurim, true⟩] []
  | .other_rema_chanan_derabanan _ _ _ _ _ effVol _ _ _ _ =>
    .node "Taaruvos.chanan.other_rema_chanan_derabanan"
      "Rema & Shach (YD 92:4): Chanan b'She'ar Issurim forbids pot D'Rabbanan (60x drop met, < 60x piece+drop)"
      anchorYD92_4_rema_chanan_shear_issur
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString effVol),
       ("threshold_60x_drop", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("threshold_60x_chanan", s!"60 * {effVol} = {60 * effVol}"),
       ("witness", s!"{60 * sc.dropVol} <= {sc.restOfPotVol} < {60 * effVol}")]
      [⟨disputeChananOnOtherIssurim, true⟩] []
  | .other_rema_chanan_hefsed_merubah _ _ _ _ _ effVol _ _ _ _ =>
    .node "Taaruvos.chanan.other_rema_chanan_hefsed_merubah"
      "Rema & Shach (YD 92:4): Chanan b'She'ar Issurim with Hefsed Merubah -> POSEK BOUNDARY (Floor: D'Rabbanan)"
      anchorYD92_4_hefsed_merubah
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString effVol),
       ("threshold_60x_drop", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("threshold_60x_chanan", s!"60 * {effVol} = {60 * effVol}"),
       ("witness", s!"{60 * sc.dropVol} <= {sc.restOfPotVol} < {60 * effVol}"),
       ("hefsedMerubah", "true")]
      [⟨disputeChananOnOtherIssurim, true⟩] []

/-- Exhaustive constructive deriver for SA & Rema YD 92:1–4 *Chanan* drop evaluation. -/
def deriveChananDrop
    [chananRule : ChananOnOtherIssurimRule] (sc : ChananDropScenario) :
    Σ v : ScopedVerdict, ChananDeriv sc v :=
  if h0 : sc.dropVol = 0 then
    ⟨_, .zero_drop h0⟩
  else
    have hpos : 0 < sc.dropVol := Nat.pos_of_ne_zero h0
    if hstir : sc.stirredOrCovered = true then
      if h60 : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol then
        ⟨_, .stirred_covered_bitul_ok hpos hstir h60⟩
      else
        ⟨_, .stirred_covered_below_60 hpos hstir (Nat.lt_of_not_ge h60)⟩
    else
      have hunstir : sc.stirredOrCovered = false := Bool.eq_false_iff.mpr hstir
      if hpiece : sc.pieceVol ≥ 60 * sc.dropVol then
        ⟨_, .piece_local_bitul_ok hpos hunstir hpiece⟩
      else
        have hpiece_lt : sc.pieceVol < 60 * sc.dropVol := Nat.lt_of_not_ge hpiece
        match hk : sc.dropKind with
        | .milkOnMeat =>
          let effVol := sc.pieceVol + sc.dropVol
          if h60 : sc.restOfPotVol ≥ 60 * effVol then
            ⟨_, .bbc_chanan_bitul_ok hpos hunstir hpiece_lt hk effVol rfl h60⟩
          else
            ⟨_, .bbc_chanan_doraisa hpos hunstir hpiece_lt hk effVol rfl (Nat.lt_of_not_ge h60)⟩
        | .otherTorahIssur =>
          if h60_whole : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol then
            match hrule : chananRule.appliesToOtherIssurim with
            | false =>
              ⟨_, .other_mechaber_no_chanan_ok hpos hunstir hpiece_lt hk hrule sc.dropVol rfl h60_whole⟩
            | true =>
              if h60_drop : sc.restOfPotVol ≥ 60 * sc.dropVol then
                let effVol := sc.pieceVol + sc.dropVol
                if h60_eff : sc.restOfPotVol ≥ 60 * effVol then
                  ⟨_, .other_rema_chanan_bitul_ok hpos hunstir hpiece_lt hk hrule effVol rfl h60_eff⟩
                else
                  have hlt_eff : sc.restOfPotVol < 60 * effVol := Nat.lt_of_not_ge h60_eff
                  match hhm : sc.hefsedMerubah with
                  | false =>
                    ⟨_, .other_rema_chanan_derabanan hpos hunstir hpiece_lt hk hrule effVol rfl
                          h60_drop hlt_eff hhm⟩
                  | true =>
                    ⟨_, .other_rema_chanan_hefsed_merubah hpos hunstir hpiece_lt hk hrule effVol rfl
                          h60_drop hlt_eff hhm⟩
              else
                ⟨_, .other_rema_below_drop_60_doraisa hpos hunstir hpiece_lt hk hrule h60_whole
                      (Nat.lt_of_not_ge h60_drop)⟩
          else
            ⟨_, .other_below_drop_60_doraisa hpos hunstir hpiece_lt hk (Nat.lt_of_not_ge h60_whole)⟩

/-- **Strong Soundness Theorem (`ChananDeriv`):**
`deriveChananDrop` agrees with `evalChananDrop` (`evalChananRestOfPot`) on BOTH
`floorRuling` AND `isNeedsPosek` (can NEVER silently drop the Rema *Hefsed Merubah*
`PosekBoundary`!) across ALL scenarios and *shitos*! -/
theorem deriveChanan_eq_eval
    [chananRule : ChananOnOtherIssurimRule] (sc : ChananDropScenario) :
    (deriveChananDrop sc).1.floorRuling = (evalChananDrop sc).floorRuling ∧
    isNeedsPosek (deriveChananDrop sc).1 = isNeedsPosek (evalChananDrop sc) := by
  rcases sc with ⟨dk, dv, pv, rv, stir, hm⟩
  unfold deriveChananDrop evalChananDrop evalChananRestOfPot Seif92_1_4.evalRestOfPot
  dsimp only
  by_cases h0 : dv = 0
  · simp [h0, ScopedVerdict.floorRuling, isNeedsPosek]
  · have h_ne : (dv == 0) = false := by simp [h0]
    simp only [h0, ↓reduceDIte, h_ne, Bool.false_eq_true, ↓reduceIte]
    cases stir with
    | true =>
      simp only [↓reduceDIte, ↓reduceIte]
      by_cases h60 : pv + rv ≥ 60 * dv
      · have hs60 : hasSixtyFold (pv + rv) dv = true := (hasSixtyFold_iff_ge _ _).mpr h60
        simp [h60, hs60, ScopedVerdict.floorRuling, isNeedsPosek]
      · have hs60 : hasSixtyFold (pv + rv) dv = false := by
          cases h : hasSixtyFold (pv + rv) dv with
          | false => rfl
          | true => exact False.elim (h60 ((hasSixtyFold_iff_ge _ _).mp h))
        simp [h60, hs60, ScopedVerdict.floorRuling, isNeedsPosek]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      by_cases hpiece : pv ≥ 60 * dv
      · have hp60 : hasSixtyFold pv dv = true := (hasSixtyFold_iff_ge _ _).mpr hpiece
        simp [hpiece, hp60, ScopedVerdict.floorRuling, isNeedsPosek]
      · have hp60 : hasSixtyFold pv dv = false := by
          cases h : hasSixtyFold pv dv with
          | false => rfl
          | true => exact False.elim (hpiece ((hasSixtyFold_iff_ge _ _).mp h))
        simp only [hpiece, ↓reduceDIte, hp60, Bool.false_eq_true, ↓reduceIte]
        have heff_eq : Seif92_1_4.effectiveForbiddenVol ⟨dk, dv, pv, rv, false, hm⟩ =
            if Seif92_1_4.chananAppliesForKind dk then pv + dv else dv := by
          unfold Seif92_1_4.effectiveForbiddenVol
          simp [h_ne, hp60]
        cases dk with
        | milkOnMeat =>
          simp only [Seif92_1_4.chananAppliesForKind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [heff_eq]
          simp only [Seif92_1_4.chananAppliesForKind, ↓reduceIte]
          by_cases h60 : rv ≥ 60 * (pv + dv)
          · have hr60 : hasSixtyFold rv (pv + dv) = true := (hasSixtyFold_iff_ge _ _).mpr h60
            simp [h60, hr60, ScopedVerdict.floorRuling, isNeedsPosek]
          · have hr60 : hasSixtyFold rv (pv + dv) = false := by
              cases h : hasSixtyFold rv (pv + dv) with
              | false => rfl
              | true => exact False.elim (h60 ((hasSixtyFold_iff_ge _ _).mp h))
            simp [h60, hr60, ScopedVerdict.floorRuling, isNeedsPosek]
        | otherTorahIssur =>
          simp only [Seif92_1_4.chananAppliesForKind]
          by_cases h60_whole : pv + rv ≥ 60 * dv
          · have hw60 : hasSixtyFold (pv + rv) dv = true := (hasSixtyFold_iff_ge _ _).mpr h60_whole
            simp only [h60_whole, ↓reduceDIte]
            rcases chananRule with ⟨app⟩
            cases app with
            | false =>
              simp [hw60, ScopedVerdict.floorRuling, isNeedsPosek]
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [heff_eq]
              simp only [Seif92_1_4.chananAppliesForKind, ↓reduceIte]
              by_cases h60_drop : rv ≥ 60 * dv
              · have hd60 : hasSixtyFold rv dv = true := (hasSixtyFold_iff_ge _ _).mpr h60_drop
                simp only [h60_drop, ↓reduceDIte]
                by_cases h60_eff : rv ≥ 60 * (pv + dv)
                · have he60 : hasSixtyFold rv (pv + dv) = true := (hasSixtyFold_iff_ge _ _).mpr h60_eff
                  simp [h60_eff, he60, ScopedVerdict.floorRuling, isNeedsPosek]
                · have he60 : hasSixtyFold rv (pv + dv) = false := by
                    cases h : hasSixtyFold rv (pv + dv) with
                    | false => rfl
                    | true => exact False.elim (h60_eff ((hasSixtyFold_iff_ge _ _).mp h))
                  simp only [h60_eff, ↓reduceDIte, he60, Bool.false_eq_true, ↓reduceIte, hd60,
                             Bool.true_and, beq_self_eq_true]
                  cases hm <;> simp [ScopedVerdict.floorRuling, isNeedsPosek]
              · have hd60 : hasSixtyFold rv dv = false := by
                  cases h : hasSixtyFold rv dv with
                  | false => rfl
                  | true => exact False.elim (h60_drop ((hasSixtyFold_iff_ge _ _).mp h))
                have he60 : hasSixtyFold rv (pv + dv) = false := by
                  cases h : hasSixtyFold rv (pv + dv) with
                  | false => rfl
                  | true =>
                    have hge := (hasSixtyFold_iff_ge _ _).mp h
                    exact False.elim (h60_drop (by omega))
                simp [h60_drop, hd60, he60, ScopedVerdict.floorRuling, isNeedsPosek]
          · have hw60 : hasSixtyFold (pv + rv) dv = false := by
              cases h : hasSixtyFold (pv + rv) dv with
              | false => rfl
              | true => exact False.elim (h60_whole ((hasSixtyFold_iff_ge _ _).mp h))
            have hd60 : hasSixtyFold rv dv = false := by
              cases h : hasSixtyFold rv dv with
              | false => rfl
              | true =>
                have hge := (hasSixtyFold_iff_ge _ _).mp h
                exact False.elim (h60_whole (by omega))
            have he60 : hasSixtyFold rv (pv + dv) = false := by
              cases h : hasSixtyFold rv (pv + dv) with
              | false => rfl
              | true =>
                have hge := (hasSixtyFold_iff_ge _ _).mp h
                exact False.elim (h60_whole (by omega))
            simp only [h60_whole, ↓reduceDIte]
            rcases chananRule with ⟨app⟩
            cases app with
            | false =>
              simp [hw60, ScopedVerdict.floorRuling, isNeedsPosek]
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [heff_eq]
              simp [Seif92_1_4.chananAppliesForKind, hd60, he60, ScopedVerdict.floorRuling, isNeedsPosek]

/-- Package a `ChananDeriv` into a proof-carrying `CertifiedStep`. -/
def mkChananCertifiedStep
    [ChananOnOtherIssurimRule] {sc : ChananDropScenario} {v : ScopedVerdict}
    (d : ChananDeriv sc v) : CertifiedStep :=
  { verdict := v, findings := d.findings, derivation := d.toDerivationNode }

/-- Trace-guided `DisputeTree CertifiedStep` for SA & Rema YD 92:1–4 *Chanan*.
Only queries `disputeChananOnOtherIssurim` when `dropVol > 0`, unstirred,
`pieceVol < 60 * dropVol`, `dropKind = .otherTorahIssur`, AND
`pieceVol + restOfPotVol ≥ 60 * dropVol` (since below `60 * dropVol` across the
entire pot is already *Assur D'Oraisa L'Kuli Alma*!). -/
def deriveChananStepTree (sc : ChananDropScenario) : DisputeTree CertifiedStep :=
  if sc.dropVol == 0 || sc.stirredOrCovered || hasSixtyFold sc.pieceVol sc.dropVol then
    letI : ChananOnOtherIssurimRule := ⟨false⟩
    .leaf (mkChananCertifiedStep (deriveChananDrop sc).2)
  else
    match sc.dropKind with
    | .milkOnMeat =>
      letI : ChananOnOtherIssurimRule := ⟨false⟩
      .leaf (mkChananCertifiedStep (deriveChananDrop sc).2)
    | .otherTorahIssur =>
      if !hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol then
        letI : ChananOnOtherIssurimRule := ⟨false⟩
        .leaf (mkChananCertifiedStep (deriveChananDrop sc).2)
      else do
        let applies ← DisputeTree.ask disputeChananOnOtherIssurim
        letI : ChananOnOtherIssurimRule := ⟨applies⟩
        pure (mkChananCertifiedStep (deriveChananDrop sc).2)

/-- **Certified Trace-Equivalence Theorem (`Chanan`):**
Evaluating `deriveChananStepTree sc` under ANY valuation `v` agrees with `evalChananDrop sc`
on BOTH `floorRuling` AND `isNeedsPosek`! -/
theorem deriveChananStepTree_eval_floorRuling
    (sc : ChananDropScenario) (v : String → Bool) :
    ((deriveChananStepTree sc).eval v).verdict.floorRuling =
      (letI : ChananOnOtherIssurimRule := ⟨v disputeChananOnOtherIssurim.id⟩
       (evalChananDrop sc).floorRuling) ∧
    isNeedsPosek ((deriveChananStepTree sc).eval v).verdict =
      (letI : ChananOnOtherIssurimRule := ⟨v disputeChananOnOtherIssurim.id⟩
       isNeedsPosek (evalChananDrop sc)) := by
  unfold deriveChananStepTree
  cases h0 : (sc.dropVol == 0)
  · cases hs : sc.stirredOrCovered
    · cases hp : hasSixtyFold sc.pieceVol sc.dropVol
      · cases hk : sc.dropKind
        · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_leaf,
                     mkChananCertifiedStep]
          have hfalse := @deriveChanan_eq_eval ⟨false⟩ sc
          rw [hfalse.1, hfalse.2]
          simp [evalChananDrop, evalChananRestOfPot, Seif92_1_4.evalRestOfPot,
                Seif92_1_4.effectiveForbiddenVol, Seif92_1_4.chananAppliesForKind,
                h0, hs, hp, hk]
        · cases hw : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol
          · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                       DisputeTree.eval_leaf, mkChananCertifiedStep]
            have hfalse := @deriveChanan_eq_eval ⟨false⟩ sc
            rw [hfalse.1, hfalse.2]
            have h0' : sc.dropVol ≠ 0 := by simpa using h0
            have h_lt_whole : sc.pieceVol + sc.restOfPotVol < 60 * sc.dropVol :=
              Nat.lt_of_not_ge fun hge => by
                have := (hasSixtyFold_iff_ge _ _).mpr hge
                rw [hw] at this; cases this
            have hd60 : hasSixtyFold sc.restOfPotVol sc.dropVol = false :=
              below_sixty_fold_fails_bitul sc.restOfPotVol sc.dropVol (by omega) (by omega)
            have he60 : hasSixtyFold sc.restOfPotVol (sc.pieceVol + sc.dropVol) = false :=
              below_sixty_fold_fails_bitul sc.restOfPotVol (sc.pieceVol + sc.dropVol)
                (by omega) (by omega)
            cases v disputeChananOnOtherIssurim.id <;>
              simp [evalChananDrop, evalChananRestOfPot, Seif92_1_4.evalRestOfPot,
                    Seif92_1_4.effectiveForbiddenVol, Seif92_1_4.chananAppliesForKind,
                    h0, hs, hp, hk, hw, hd60, he60, ScopedVerdict.floorRuling, isNeedsPosek]
          · simp only [Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                       Bind.bind, Pure.pure, DisputeTree.eval_bind, DisputeTree.eval_leaf,
                       mkChananCertifiedStep]
            rw [DisputeTree.eval_ask]
            exact @deriveChanan_eq_eval ⟨v disputeChananOnOtherIssurim.id⟩ sc
      · simp only [Bool.false_or, Bool.or_true, ↓reduceIte, DisputeTree.eval_leaf,
                   mkChananCertifiedStep]
        have hfalse := @deriveChanan_eq_eval ⟨false⟩ sc
        rw [hfalse.1, hfalse.2]
        simp [evalChananDrop, evalChananRestOfPot, Seif92_1_4.evalRestOfPot, h0, hs, hp]
    · simp only [Bool.false_or, Bool.true_or, ↓reduceIte, DisputeTree.eval_leaf,
                 mkChananCertifiedStep]
      have hfalse := @deriveChanan_eq_eval ⟨false⟩ sc
      rw [hfalse.1, hfalse.2]
      simp [evalChananDrop, evalChananRestOfPot, Seif92_1_4.evalRestOfPot, h0, hs]
  · simp only [Bool.true_or, ↓reduceIte, DisputeTree.eval_leaf, mkChananCertifiedStep]
    have hfalse := @deriveChanan_eq_eval ⟨false⟩ sc
    rw [hfalse.1, hfalse.2]
    simp [evalChananDrop, evalChananRestOfPot, Seif92_1_4.evalRestOfPot, h0]

/-! ### 3.3 4-Part `PsakReceipt` Entrypoints (`Taaruvos` & `Chanan`) -/

def potBitulCheckedDomains : List String :=
  [ "Ta'aruvos & Bitul b'Shishim (SA YD 98–101)" ]

def potBitulUncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)"
  , "Chanan — Chatichah Na'asis Neveilah (SA & Rema YD 92:1–4)"
  , "Utensil Bliyos & Nat bar Nat (SA YD 95–96, 103)"
  , "Tola'im / Insects & Bedikas Tola'im (SA YD 84)"
  , "Bishul Akum, Chalav Akum & Tevilas Keilim (SA YD 113–120)" ]

def potBitulAssumedMetzius : List String :=
  [ "All ingredient volumes are measured accurately in identical units."
  , "Non-nullifiable flags (Beryah, Davar Chashuv, Sole Ma'amid) reflect verified physical metzius."
  , "No unlisted forbidden ingredients or utensil bliyos are present." ]

/-- **4-Part `PsakReceipt` Entrypoint (Multi-Ingredient Pot *Bitul b'Shishim*, SA YD 98–101).** -/
def evalPotBitulReceipt
    (title : String) (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) :
    PsakReceipt :=
  composeCompoundReceipt
    title
    (potToScenarioFacts pot ctx intentional)
    [.leaf (derivePotBitulStep pot ctx intentional)]
    potBitulCheckedDomains
    potBitulUncheckedDomains
    potBitulAssumedMetzius

/-- **H1 Regression 1 (Pork before Blood Preserves *Kares* & All Active *Shemos Issur*):**
In `[broth 50, pork 1, blood 1]` (`50 < 120`), list order NEVER drops *Dam* (*Kares*):
the receipt emits `.assurFloor (.doraisa .kares)` AND preserves findings for BOTH
`.maachalosAsuros` and `.dam`! -/
theorem pot_bitul_pork_before_blood_preserves_kares :
    let pot : List PotIngredient :=
      [ ⟨"broth", .permitted, 50, false, false, false⟩,
        ⟨"pork",  .forbidden .maachalosAsuros .doraisa, 1, false, false, false⟩,
        ⟨"blood", .forbidden .dam .doraisa, 1, false, false, false⟩ ]
    let r := evalPotBitulReceipt "H1a: Pork + Blood (<60x)" pot .bdieved false
    let issurs := r.positions.flatMap (fun p => p.activeFindings.map (fun f => f.issur))
    (r.positions.map (·.status)) = [.assurFloor (.doraisa .kares)] ∧
    .dam ∈ issurs ∧
    .maachalosAsuros ∈ issurs := by
  decide

/-- **H1 Regression 2 (Rabbinic *Beryah* Does NOT Escalate Nullified Blood):**
In `[broth 1000, blood 1, rabbinic_beryah 1]` (`1000 ≥ 120`), blood is nullified in 60×
while only the Rabbinic *Beryah* remains locked: the receipt emits `.assurFloor .derabanan`
(NOT `D'Oraisa — Kares`) with finding strictly for `.maachalosAsuros` (NOT `.dam`)! -/
theorem pot_bitul_rabbinic_beryah_does_not_escalate_nullified_blood :
    let pot : List PotIngredient :=
      [ ⟨"broth", .permitted, 1000, false, false, false⟩,
        ⟨"blood", .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"rabbinic_beryah", .forbidden .maachalosAsuros .derabanan, 1, true, false, false⟩ ]
    let r := evalPotBitulReceipt "H1b: Nullified Blood + Rabbinic Beryah (>=60x)" pot .bdieved false
    let issurs := r.positions.flatMap (fun p => p.activeFindings.map (fun f => f.issur))
    (r.positions.map (·.status)) = [.assurFloor .derabanan] ∧
    issurs = [.maachalosAsuros] := by
  decide

def chananCheckedDomains : List String :=
  [ "Chanan — Chatichah Na'asis Neveilah (SA & Rema YD 92:1–4)" ]

def chananUncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)"
  , "Ta'aruvos & Bitul b'Shishim in Multi-Ingredient Pots (SA YD 98–101)"
  , "Utensil Bliyos & Nat bar Nat (SA YD 95–96, 103)"
  , "Bishul Akum, Chalav Akum & Tevilas Keilim (SA YD 113–120)" ]

def chananAssumedMetzius : List String :=
  [ "Drop, hit piece, and rest-of-pot volumes are measured accurately in identical units."
  , "Stirring/covering (gi'es/kis'ah) timing and Hefsed Merubah flags reflect verified metzius."
  , "Note: when unstirred and pieceVol < 60 * dropVol, the hit piece itself is Assur D'Oraisa (SA YD 92:1) and must be removed; this receipt evaluates the rest of the pot." ]

/-- **4-Part `PsakReceipt` Entrypoint (*Chanan* Drop Scenario, SA & Rema YD 92:1–4).** -/
def evalChananReceipt (title : String) (sc : ChananDropScenario) : PsakReceipt :=
  composeCompoundReceipt
    title
    sc.toScenarioFacts
    [deriveChananStepTree sc]
    chananCheckedDomains
    chananUncheckedDomains
    chananAssumedMetzius

end HalachaLib.YorehDeah.Taaruvos
