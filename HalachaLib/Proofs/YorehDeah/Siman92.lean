import HalachaLib.Spec.YorehDeah.Siman92
import HalachaLib.Text.YorehDeah.Siman92

/-!
# `HalachaLib.Proofs.YorehDeah.Siman92` — Derivations, Soundness Proofs & Receipts (YD 92:2–4)

All proof machinery for SA & Rema YD 92:2–4 (*Chatichah Na'asis Neveilah / Chanan*):
- Trace-equivalence theorems for BOTH rest-of-pot (`evalChananRestOfPotTree_eval`) and
  hit-piece (`evalChananHitPieceTree_eval`)
- Zero-empty-citation guarantee (`evalChananResolution_nonempty_receipts`)
- *L'Kuli Alma* universality proofs (`evalChananResolution_kuliAlma_universal_outcome`,
  `milk_drop_chanan_zero_branches`, `milk_drop_chanan_is_kuli_alma`)
- 3-state *Chanan* & Rema YD 92:2/92:4 invariants (`chanan_amplifies_required_volume`,
  `chanan_divergence_window`, `rema_92_2_never_stirred_permits_rest_of_pot`,
  `rema_92_4_non_davuk_in_gravy_no_chanan_on_rest`,
  `chanan_shear_issur_with_60x_against_drop_never_doraisa`, `stirring_saves_pot_from_chanan`)
- Constructive `Type`-valued derivations (`ChananDeriv` & `ChananHitPieceDeriv`), strong soundness
  (`deriveChanan_eq_eval`, `deriveChananStepTree_eval_floorRuling`, `deriveChananHitPiece_eq_eval`,
  `deriveChananHitPieceStepTree_eval_floorRuling`), and 4-part `PsakReceipt` entrypoints
  (`evalChananReceipt`, `evalChananHitPieceReceipt`).

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman92` and `HalachaLib.Text.YorehDeah.Siman92`
via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman92

open HalachaLib

/-! ## 1. Trace Equivalence, Zero-Empty-Citation & *L'Kuli Alma* Theorems (SA & Rema YD 92:2–4) -/

/-- **Exact Trace Equivalence Theorem (`Siman92` — Rest of Pot):**
Evaluating `evalChananRestOfPotTree sc` under ANY valuation `v` agrees with `evalChananRestOfPot sc`
on `floorRuling` (and `posekBoundaries`, i.e. `isNeedsPosek`)! -/
theorem evalChananRestOfPotTree_eval (sc : ChananDropScenario) (v : String → Bool) :
    ((evalChananRestOfPotTree sc).eval v).floorRuling =
      (letI : ChananOnOtherIssurimRule := ⟨v disputeChananOnOtherIssurim.id⟩
       (evalChananRestOfPot sc).floorRuling) := by
  unfold evalChananRestOfPotTree
  cases h0 : (sc.dropVol == 0)
  · cases hp : hasSixtyFold sc.pieceVol sc.dropVol
    · cases hs : sc.stirring
      · cases htot : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol <;>
          simp [evalChananRestOfPot, evalChananRestOfPotOutcome, renderChananOutcome,
                Seif02.seif_92_2_restOfPotPreChanan, h0, hp, hs, htot]
      · cases hk : sc.dropKind
        · simp [evalChananRestOfPot, evalChananRestOfPotOutcome, renderChananOutcome,
                Seif02.seif_92_2_restOfPotPreChanan, Seif04.seif_92_4_restOfPotStirredLater,
                Seif04.seif_92_4_chananApplies, h0, hp, hs, hk]
        · cases hd : sc.isDavukOrFullyOutOfGravy
          · cases htot : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol <;>
              cases v disputeChananOnOtherIssurim.id <;>
                simp [evalChananRestOfPot, evalChananRestOfPotOutcome, renderChananOutcome,
                      Seif02.seif_92_2_restOfPotPreChanan, Seif04.seif_92_4_restOfPotStirredLater,
                      Seif04.seif_92_4_chananApplies, h0, hp, hs, hk, hd, htot,
                      ScopedVerdict.floorRuling]
          · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure,
                       DisputeTree.eval_bind, DisputeTree.eval_leaf]
            rw [DisputeTree.eval_ask]
      · cases hrest : hasSixtyFold sc.restOfPotVol sc.dropVol <;>
          simp [evalChananRestOfPot, evalChananRestOfPotOutcome, renderChananOutcome,
                Seif02.seif_92_2_restOfPotPreChanan, h0, hp, hs, hrest]
    · simp [evalChananRestOfPot, evalChananRestOfPotOutcome, renderChananOutcome,
            Seif02.seif_92_2_restOfPotPreChanan, h0, hp]
  · simp [evalChananRestOfPot, evalChananRestOfPotOutcome, renderChananOutcome,
          Seif02.seif_92_2_restOfPotPreChanan, h0]

/-- **Exact Trace Equivalence Theorem (`Siman92` — Hit Piece):**
Evaluating `evalChananHitPieceTree sc` under ANY valuation `v` yields the EXACT same
`ScopedVerdict` as `evalChananHitPiece sc` under `ChananOnOtherIssurimRule`! -/
theorem evalChananHitPieceTree_eval (sc : ChananDropScenario) (v : String → Bool) :
    (evalChananHitPieceTree sc).eval v =
      (letI : ChananOnOtherIssurimRule := ⟨v disputeChananOnOtherIssurim.id⟩
       evalChananHitPiece sc) := by
  unfold evalChananHitPieceTree
  cases h0 : (sc.dropVol == 0)
  · cases hp : hasSixtyFold sc.pieceVol sc.dropVol
    · cases hs : sc.stirring
      · cases htot : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol <;>
          simp [evalChananHitPiece, evalChananHitPieceOutcome, renderChananOutcome,
                Seif02.seif_92_2_hitPiecePreChanan, h0, hp, hs, htot]
      · cases hk : sc.dropKind
        · simp [evalChananHitPiece, evalChananHitPieceOutcome, renderChananOutcome,
                Seif02.seif_92_2_hitPiecePreChanan, Seif04.seif_92_4_hitPieceStirredLater,
                h0, hp, hs, hk]
        · cases htot : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol
          · simp [evalChananHitPiece, evalChananHitPieceOutcome, renderChananOutcome,
                  Seif02.seif_92_2_hitPiecePreChanan, Seif04.seif_92_4_hitPieceStirredLater,
                  h0, hp, hs, hk, htot]
          · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure,
                       DisputeTree.eval_bind, DisputeTree.eval_leaf]
            rw [DisputeTree.eval_ask]
      · simp [evalChananHitPiece, evalChananHitPieceOutcome, renderChananOutcome,
              Seif02.seif_92_2_hitPiecePreChanan, h0, hp, hs]
    · simp [evalChananHitPiece, evalChananHitPieceOutcome, renderChananOutcome,
            Seif02.seif_92_2_hitPiecePreChanan, h0, hp]
  · simp [evalChananHitPiece, evalChananHitPieceOutcome, renderChananOutcome,
          Seif02.seif_92_2_hitPiecePreChanan, h0]

/-- **Zero-Empty-Citation Guarantee (`Siman92` — PR #5 Audit #9):**
Every position in BOTH `evalChananResolution` AND `evalChananHitPieceResolution` is
mathematically guaranteed to carry at least one citation receipt (`p.result.receipts ≠ []`)! -/
theorem evalChananResolution_nonempty_receipts (sc : ChananDropScenario) :
    (∀ p ∈ (evalChananResolution sc).positions, p.result.receipts ≠ []) ∧
    (∀ p ∈ (evalChananHitPieceResolution sc).positions, p.result.receipts ≠ []) := by
  constructor
  · exact combineVerdictTrees_nonempty_receipts [evalChananRestOfPotTree sc] (by simp)
  · exact combineVerdictTrees_nonempty_receipts [evalChananHitPieceTree sc] (by simp)

/-- **Universal *L'Kuli Alma* Outcome Theorem (`Chanan` — Rest of Pot):**
Whenever `evalChananResolution sc` is *L'Kuli Alma*, `ruling` is guaranteed identical for
Mechaber (`false`) and Rema (`true`). -/
theorem evalChananResolution_kuliAlma_universal_outcome
    (sc : ChananDropScenario)
    (h_kuli : (evalChananResolution sc).isKuliAlma = true)
    (b1 b2 : Bool) :
    (letI : ChananOnOtherIssurimRule := ⟨b1⟩; (evalChananRestOfPot sc).floorRuling) =
    (letI : ChananOnOtherIssurimRule := ⟨b2⟩; (evalChananRestOfPot sc).floorRuling) := by
  let v1 : String → Bool := fun _ => b1
  let v2 : String → Bool := fun _ => b2
  have h1 := congrArg Prod.fst (combineVerdictTrees_eval_outcomeKey v1 [evalChananRestOfPotTree sc])
  have h2 := congrArg Prod.fst (combineVerdictTrees_eval_outcomeKey v2 [evalChananRestOfPotTree sc])
  have hu := congrArg Prod.fst (DisputeTree.toResolution_kuliAlma_universal_outcome
    (combineVerdictTrees [evalChananRestOfPotTree sc]) h_kuli v1 v2)
  simp only [PsakResult.outcomeKey, List.map_cons, List.map_nil,
             combineVerdicts, List.foldl_cons, List.foldl_nil, combineStep,
             Ruling.combine_mutar_left, evalChananRestOfPotTree_eval] at h1 h2
  rw [← h1, ← h2]
  exact hu

/-! ## 2. Arithmetic, 3-State Stirring, Tier-Ceiling & Divergence Theorems (SA & Rema YD 92:2–4) -/

/-- **Theorem 1 (*Chanan* Volume Amplification — SA & Rema YD 92:2–4):**
Whenever a non-zero drop lands on a piece that lacks 60× locally (`pieceVol < 60 * dropVol`),
the pot is stirred only later (`stirredLaterOnly`), and *Chanan* applies (either *Basar B'Chalav*
or Rema's `appliesToOtherIssurim = true ∧ isDavukOrFullyOutOfGravy = true`), the forbidden volume
strictly amplifies from `dropVol` to `pieceVol + dropVol`. -/
theorem chanan_amplifies_required_volume
    [chananRule : ChananOnOtherIssurimRule]
    (sc : ChananDropScenario)
    (h_drop_pos : 0 < sc.dropVol)
    (h_piece_pos : 0 < sc.pieceVol)
    (h_later : sc.stirring = .stirredLaterOnly)
    (h_piece_lt : sc.pieceVol < 60 * sc.dropVol)
    (h_chanan_on : sc.dropKind = .milkOnMeat ∨
      (chananRule.appliesToOtherIssurim = true ∧ sc.isDavukOrFullyOutOfGravy = true)) :
    effectiveForbiddenVolForPot sc = sc.pieceVol + sc.dropVol ∧
    60 * sc.dropVol < 60 * effectiveForbiddenVolForPot sc := by
  have h_ne : (sc.dropVol == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have h_no60 : hasSixtyFold sc.pieceVol sc.dropVol = false :=
    below_sixty_fold_fails_bitul sc.pieceVol sc.dropVol h_drop_pos h_piece_lt
  have h_eff : effectiveForbiddenVolForPot sc = sc.pieceVol + sc.dropVol := by
    unfold effectiveForbiddenVolForPot Seif04.seif_92_4_chananApplies
    cases h_chanan_on with
    | inl h_milk =>
      simp [h_ne, h_later, h_no60, h_milk]
    | inr h_rem =>
      rcases h_rem with ⟨hr, hd⟩
      cases hk : sc.dropKind <;> simp [h_ne, h_later, h_no60, hr, hd]
  exact ⟨h_eff, by omega⟩

/-- **Theorem 2 (Exact Mechaber vs. Rema *Chanan* Divergence Window — SA & Rema YD 92:4):**
Inside `60 * dropVol ≤ restOfPotVol < 60 * (pieceVol + dropVol)` (stirred later,
*davuk*/out of gravy, no *Hefsed Merubah*):
- **Mechaber (`false`)**: BOTH rest of pot AND hit piece are **`MUTAR`**
  (*"אפילו חתיכה עצמה חוזרת להיות מותרת"*),
- **Rema (`true`)**: BOTH rest of pot AND hit piece are **`ASSUR (D'Rabbanan)`** (Shach YD 92:4)! -/
theorem chanan_divergence_window
    (sc : ChananDropScenario)
    (h_other : sc.dropKind = .otherTorahIssur)
    (h_drop_pos : 0 < sc.dropVol)
    (h_later : sc.stirring = .stirredLaterOnly)
    (h_davuk : sc.isDavukOrFullyOutOfGravy = true)
    (h_no_hm : sc.hefsedMerubah = false)
    (h_piece_lt : sc.pieceVol < 60 * sc.dropVol)
    (h_ge_drop : sc.restOfPotVol ≥ 60 * sc.dropVol)
    (h_lt_chanan : sc.restOfPotVol < 60 * (sc.pieceVol + sc.dropVol)) :
    (letI : ChananOnOtherIssurimRule := ⟨false⟩;
      (evalChananRestOfPot sc).floorRuling = .mutar ∧
      (evalChananHitPiece sc).floorRuling = .mutar) ∧
    (letI : ChananOnOtherIssurimRule := ⟨true⟩;
      (evalChananRestOfPot sc).floorRuling = .assur .derabanan ∧
      (evalChananHitPiece sc).floorRuling = .assur .derabanan) := by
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
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [evalChananRestOfPot, evalChananRestOfPotOutcome, renderChananOutcome,
          Seif02.seif_92_2_restOfPotPreChanan, Seif04.seif_92_4_restOfPotStirredLater,
          Seif04.seif_92_4_chananApplies, h_other, h_ne, h_later, h_no60_piece, h_60_whole,
          ScopedVerdict.floorRuling]
  · simp [evalChananHitPiece, evalChananHitPieceOutcome, renderChananOutcome,
          Seif02.seif_92_2_hitPiecePreChanan, Seif04.seif_92_4_hitPieceStirredLater,
          h_other, h_ne, h_later, h_no60_piece, h_60_whole, ScopedVerdict.floorRuling]
  · simp [evalChananRestOfPot, evalChananRestOfPotOutcome, renderChananOutcome,
          Seif02.seif_92_2_restOfPotPreChanan, Seif04.seif_92_4_restOfPotStirredLater,
          Seif04.seif_92_4_chananApplies, h_other, h_ne, h_later, h_davuk, h_no_hm,
          h_no60_piece, h_60_whole, h_no60_chanan, ScopedVerdict.floorRuling]
  · simp [evalChananHitPiece, evalChananHitPieceOutcome, renderChananOutcome,
          Seif02.seif_92_2_hitPiecePreChanan, Seif04.seif_92_4_hitPieceStirredLater,
          h_other, h_ne, h_later, h_davuk, h_no60_piece, h_60_whole, ScopedVerdict.floorRuling]

/-- **Rema YD 92:2 Never-Stirred Theorem (PR #5 Audit #2 Bullet 1):**
1mL milk on a 30mL piece in a 1000mL pot that was **never stirred or covered at all**:
- Hit piece = **`ASSUR (D'Oraisa)`**,
- Rest of pot = **`MUTAR`** *L'Kuli Alma* (since `1000 ≥ 60 * 1`)! -/
theorem rema_92_2_never_stirred_permits_rest_of_pot :
    let sc : ChananDropScenario :=
      { dropKind := .milkOnMeat, dropVol := 1, pieceVol := 30, restOfPotVol := 1000,
        stirring := .neverStirredOrCovered }
    (letI : ChananOnOtherIssurimRule := ⟨true⟩; (evalChananHitPiece sc).floorRuling = .assur .doraisa) ∧
    (letI : ChananOnOtherIssurimRule := ⟨true⟩; (evalChananRestOfPot sc).floorRuling = .mutar) ∧
    (evalChananResolution sc).isKuliAlma = true := by
  decide

/-- **Rema YD 92:4 Partly-In-Gravy / Non-Davuk Theorem (PR #5 Audit #2 Bullet 3):**
When a non-*davuk* *she'ar issur* drop lands on a piece partly in gravy
(`isDavukOrFullyOutOfGravy = false`) with 60× in the pot against the drop:
- Rest of pot is **`MUTAR`** *L'Kuli Alma* (both Mechaber AND Rema agree, 0 branches!),
- Hit piece is **`MUTAR`** per Mechaber and **`ASSUR (D'Rabbanan)`** per Rema
  (*יש להחמיר לאסור אותה חתיכה*, 1 dispute branch)! -/
theorem rema_92_4_non_davuk_in_gravy_no_chanan_on_rest :
    let sc : ChananDropScenario :=
      { dropKind := .otherTorahIssur, dropVol := 2, pieceVol := 50, restOfPotVol := 1000,
        stirring := .stirredLaterOnly, isDavukOrFullyOutOfGravy := false }
    (letI : ChananOnOtherIssurimRule := ⟨true⟩; (evalChananRestOfPot sc).floorRuling = .mutar) ∧
    (evalChananRestOfPotTree sc).branchCount = 0 ∧
    (letI : ChananOnOtherIssurimRule := ⟨false⟩; (evalChananHitPiece sc).floorRuling = .mutar) ∧
    (letI : ChananOnOtherIssurimRule := ⟨true⟩; (evalChananHitPiece sc).floorRuling = .assur .derabanan) ∧
    (evalChananHitPieceResolution sc).isKuliAlma = false := by
  decide

/-- **M1 & Round-2 Regression (SA & Rema/Shach YD 92:4 *Chanan b'She'ar Issurim*):**
For `dropVol = 2`, `pieceVol = 50`, `restOfPotVol = 100`, `stirredLaterOnly`, `.otherTorahIssur`:
- **Mechaber (`false`)**: the hit piece does NOT become *neveilah*, so its permitted `pieceVol`
  joins `restOfPotVol` (`50 + 100 = 150 ≥ 120`) → BOTH hit piece & rest of pot are **`MUTAR`**.
- **Rema & Shach (`true`)**: *Chanan b'She'ar Issurim* is *D'Rabbanan* (Shach YD 92 s.k. 13)
  precisely because *min haTorah* `50 + 100 = 150 ≥ 120` nullifies the 2mL drop → BOTH hit piece
  AND rest of pot are **`ASSUR (D'Rabbanan)`** (rest of pot is NEVER stricter than the hit piece!). -/
theorem chanan_mechaber_piece_joins_rest_of_pot :
    let sc : ChananDropScenario :=
      { dropKind := .otherTorahIssur, dropVol := 2, pieceVol := 50,
        restOfPotVol := 100, stirring := .stirredLaterOnly,
        isDavukOrFullyOutOfGravy := true, hefsedMerubah := false }
    (letI : ChananOnOtherIssurimRule := ⟨false⟩; (evalChananRestOfPot sc).floorRuling = .mutar) ∧
    (letI : ChananOnOtherIssurimRule := ⟨true⟩;  (evalChananRestOfPot sc).floorRuling = .assur .derabanan) ∧
    (letI : ChananOnOtherIssurimRule := ⟨true⟩;  (evalChananHitPiece sc).floorRuling = .assur .derabanan) := by
  decide

/-- **Universal Hit-Piece Dominance Invariant (Round-2 Audit):**
For EVERY `ChananDropScenario` and BOTH Mechaber and Rema, the rest of the pot
can NEVER receive a stricter ruling than the hit piece itself! -/
theorem chanan_rest_never_stricter_than_hit_piece
    [chananRule : ChananOnOtherIssurimRule]
    (sc : ChananDropScenario) :
    (evalChananRestOfPot sc).floorRuling.severity ≤
    (evalChananHitPiece sc).floorRuling.severity := by
  rcases chananRule with ⟨ap⟩
  rcases sc with ⟨dk, dVol, pVol, rVol, st, davuk, hm⟩
  have h_le2 : ∀ r : Ruling, r.severity ≤ 2 := by
    intro r; cases r with
    | mutar => decide
    | assur t => cases t <;> decide
  unfold evalChananRestOfPot evalChananRestOfPotOutcome evalChananHitPiece evalChananHitPieceOutcome
    Seif02.seif_92_2_restOfPotPreChanan Seif02.seif_92_2_hitPiecePreChanan
    Seif04.seif_92_4_restOfPotStirredLater Seif04.seif_92_4_hitPieceStirredLater
  cases h0 : (dVol == 0)
  · cases hp : hasSixtyFold pVol dVol
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st with
      | stirredOrCoveredInitially =>
        cases hasSixtyFold (pVol + rVol) dVol <;>
          simp [renderChananOutcome, ScopedVerdict.floorRuling, Ruling.severity]
      | neverStirredOrCovered =>
        cases hasSixtyFold rVol dVol <;>
          simp [renderChananOutcome, ScopedVerdict.floorRuling, Ruling.severity]
      | stirredLaterOnly =>
        cases dk with
        | milkOnMeat =>
          cases hasSixtyFold rVol (pVol + dVol) <;>
            simp [Seif04.seif_92_4_chananApplies, renderChananOutcome,
                  ScopedVerdict.floorRuling, Ruling.severity]
        | otherTorahIssur =>
          cases hasSixtyFold (pVol + rVol) dVol
          · simp only [Seif04.seif_92_4_chananApplies, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
                       renderChananOutcome, ScopedVerdict.floorRuling, Ruling.severity]
            exact h_le2 _
          · cases ap
            · simp [Seif04.seif_92_4_chananApplies, renderChananOutcome,
                    ScopedVerdict.floorRuling, Ruling.severity]
            · cases davuk
              · simp [Seif04.seif_92_4_chananApplies, renderChananOutcome,
                      ScopedVerdict.floorRuling, Ruling.severity]
              · cases hasSixtyFold rVol (pVol + dVol)
                · cases hm <;>
                    simp [Seif04.seif_92_4_chananApplies, renderChananOutcome,
                          ScopedVerdict.floorRuling, Ruling.severity]
                · simp [Seif04.seif_92_4_chananApplies, renderChananOutcome,
                        ScopedVerdict.floorRuling, Ruling.severity]
    · simp [renderChananOutcome, ScopedVerdict.floorRuling, Ruling.severity]
  · simp [renderChananOutcome, ScopedVerdict.floorRuling, Ruling.severity]

/-- **Tier-Ceiling Invariant (Shach YD 92:4):**
When a *She'ar Issur* drop has 60× in `restOfPotVol` against the original drop
(`restOfPotVol ≥ 60 * dropVol`), `evalChananRestOfPot` NEVER rules `.assur .doraisa`
(under any `ChananOnOtherIssurimRule`, `stirring`, `isDavukOrFullyOutOfGravy`, or `hefsedMerubah`). -/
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
  unfold evalChananRestOfPot evalChananRestOfPotOutcome Seif02.seif_92_2_restOfPotPreChanan
    Seif04.seif_92_4_restOfPotStirredLater
  by_cases h0 : sc.dropVol = 0
  · simp [h0, renderChananOutcome, ScopedVerdict.floorRuling]
  · have h_ne : (sc.dropVol == 0) = false := by simp [h0]
    cases hp : hasSixtyFold sc.pieceVol sc.dropVol
    · cases hs : sc.stirring
      · simp [h_ne, h_60_whole, renderChananOutcome, ScopedVerdict.floorRuling]
      · cases hr : chananRule.appliesToOtherIssurim <;> cases hd : sc.isDavukOrFullyOutOfGravy
        · simp [Seif04.seif_92_4_chananApplies, h_other, h_ne, hr, hd, h_60_whole,
                renderChananOutcome, ScopedVerdict.floorRuling]
        · simp [Seif04.seif_92_4_chananApplies, h_other, h_ne, hr, hd, h_60_whole,
                renderChananOutcome, ScopedVerdict.floorRuling]
        · simp [Seif04.seif_92_4_chananApplies, h_other, h_ne, hr, hd, h_60_whole,
                renderChananOutcome, ScopedVerdict.floorRuling]
        · cases hc : hasSixtyFold sc.restOfPotVol (sc.pieceVol + sc.dropVol)
          · cases sc.hefsedMerubah <;>
              simp [Seif04.seif_92_4_chananApplies, h_other, h_ne, hr, hd, h_60_whole, hc,
                    renderChananOutcome, ScopedVerdict.floorRuling]
          · simp [Seif04.seif_92_4_chananApplies, h_other, h_ne, hr, hd, hc,
                  renderChananOutcome, ScopedVerdict.floorRuling]
      · simp [h_ne, h_60_rest, renderChananOutcome, ScopedVerdict.floorRuling]
    · simp [h_ne, renderChananOutcome, ScopedVerdict.floorRuling]

/-- **Theorem 3 (Initial Stirring / Covering Prevents *Chanan* — SA & Rema YD 92:2):**
If the pot is stirred or covered initially (`stirring = .stirredOrCoveredInitially`) and
`pieceVol + restOfPotVol ≥ 60 * dropVol`, BOTH rest of pot AND hit piece are **`MUTAR` *L'Kuli Alma***! -/
theorem stirring_saves_pot_from_chanan
    [ChananOnOtherIssurimRule]
    (sc : ChananDropScenario)
    (h_stir : sc.stirring = .stirredOrCoveredInitially)
    (h_60_whole : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol) :
    (evalChananRestOfPot sc).floorRuling = .mutar ∧
    (evalChananHitPiece sc).floorRuling = .mutar := by
  have h_60 : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol = true := by
    unfold hasSixtyFold; simp [h_60_whole]
  constructor
  · unfold evalChananRestOfPot evalChananRestOfPotOutcome Seif02.seif_92_2_restOfPotPreChanan
    by_cases h0 : sc.dropVol = 0
    · simp [h0, renderChananOutcome, ScopedVerdict.floorRuling]
    · have h_ne : (sc.dropVol == 0) = false := by simp [h0]
      cases hp : hasSixtyFold sc.pieceVol sc.dropVol <;>
        simp [h_ne, h_stir, h_60, renderChananOutcome, ScopedVerdict.floorRuling]
  · unfold evalChananHitPiece evalChananHitPieceOutcome Seif02.seif_92_2_hitPiecePreChanan
    by_cases h0 : sc.dropVol = 0
    · simp [h0, renderChananOutcome, ScopedVerdict.floorRuling]
    · have h_ne : (sc.dropVol == 0) = false := by simp [h0]
      cases hp : hasSixtyFold sc.pieceVol sc.dropVol <;>
        simp [h_ne, h_stir, h_60, renderChananOutcome, ScopedVerdict.floorRuling]

/-- **Theorem 4 (*Basar B'Chalav Chanan* is *L'Kuli Alma* with Zero Branching):**
When `dropKind = .milkOnMeat`, `disputeChananOnOtherIssurim` is never queried (`branchCount = 0`)
and `evalChananResolution` is ALWAYS *L'Kuli Alma*! -/
theorem milk_drop_chanan_zero_branches
    (sc : ChananDropScenario)
    (h_milk : sc.dropKind = .milkOnMeat) :
    (evalChananRestOfPotTree sc).branchCount = 0 ∧
    (evalChananHitPieceTree sc).branchCount = 0 := by
  constructor
  · unfold evalChananRestOfPotTree
    by_cases h : (sc.dropVol == 0 || hasSixtyFold sc.pieceVol sc.dropVol) = true
    · simp [h, DisputeTree.branchCount]
    · cases sc.stirring <;> simp [h, h_milk, DisputeTree.branchCount]
  · unfold evalChananHitPieceTree
    by_cases h : (sc.dropVol == 0 || hasSixtyFold sc.pieceVol sc.dropVol) = true
    · simp [h, DisputeTree.branchCount]
    · cases sc.stirring <;> simp [h, h_milk, DisputeTree.branchCount]

theorem milk_drop_chanan_is_kuli_alma
    (sc : ChananDropScenario)
    (h_milk : sc.dropKind = .milkOnMeat) :
    (evalChananResolution sc).isKuliAlma = true := by
  have h_leaf : evalChananRestOfPotTree sc =
      .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananRestOfPot sc) := by
    unfold evalChananRestOfPotTree
    by_cases h : (sc.dropVol == 0 || hasSixtyFold sc.pieceVol sc.dropVol) = true
    · simp [h]
    · cases sc.stirring <;> simp [h, h_milk]
  simp [evalChananResolution, combineVerdictTrees, h_leaf, DisputeTree.bind, DisputeTree.map,
        DisputeTree.simplify, DisputeTree.pruneWith, DisputeTree.reduce,
        DisputeTree.toResolution, DisputeTree.toPositions, HalachicResolution.isKuliAlma]

/-! ## 3. Constructive `Type`-Valued Derivations (`ChananDeriv` & `ChananHitPieceDeriv`), Soundness & 4-Part Receipts -/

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

/-! ### 3A. Rest-of-Pot Constructive Derivation (`ChananDeriv`) & `evalChananReceipt` -/

/-- Constructive `Type`-valued derivation for SA & Rema YD 92:2–4 **rest-of-pot** *Chanan* evaluation,
carrying exact `Nat` arithmetic witnesses across all 3 stirring states and *davuk*/gravy conditions. -/
inductive ChananDeriv [chananRule : ChananOnOtherIssurimRule] (sc : ChananDropScenario) :
    ScopedVerdict → Type where
  | zero_drop
      (h0 : sc.dropVol = 0) :
      ChananDeriv sc (.notApplicable sc.dropKind.issurId anchorYD92_1_zero_drop.toCitation)
  | piece_local_bitul_ok
      (hpos : 0 < sc.dropVol)
      (h60 : sc.pieceVol ≥ 60 * sc.dropVol) :
      ChananDeriv sc (.notApplicable sc.dropKind.issurId anchorYD92_1_hit_piece_local_60.toCitation)
  | stirred_initially_bitul_ok
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hstir : sc.stirring = .stirredOrCoveredInitially)
      (h60 : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol) :
      ChananDeriv sc (.notApplicable sc.dropKind.issurId anchorYD92_1_2_stirred_covered_ok.toCitation)
  | stirred_initially_below_60
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hstir : sc.stirring = .stirredOrCoveredInitially)
      (hlt : sc.pieceVol + sc.restOfPotVol < 60 * sc.dropVol) :
      ChananDeriv sc (.applies sc.dropKind.issurId .doraisa anchorYD92_1_2_stirred_covered_below60.toCitation)
  | never_stirred_rest_ok
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hnever : sc.stirring = .neverStirredOrCovered)
      (h60 : sc.restOfPotVol ≥ 60 * sc.dropVol) :
      ChananDeriv sc (.notApplicable sc.dropKind.issurId anchorYD92_2_never_stirred_rest_ok.toCitation)
  | never_stirred_rest_below_60
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hnever : sc.stirring = .neverStirredOrCovered)
      (hlt : sc.restOfPotVol < 60 * sc.dropVol) :
      ChananDeriv sc (.applies sc.dropKind.issurId .doraisa anchorYD92_2_never_stirred_rest_below60.toCitation)
  | bbc_chanan_bitul_ok
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hlater : sc.stirring = .stirredLaterOnly)
      (hkind : sc.dropKind = .milkOnMeat)
      (effectiveVol : Nat) (heff : effectiveVol = sc.pieceVol + sc.dropVol)
      (h60 : sc.restOfPotVol ≥ 60 * effectiveVol) :
      ChananDeriv sc (.notApplicable .basarBeChalav anchorYD92_4_chanan_bbc_bitul_ok.toCitation)
  | bbc_chanan_doraisa
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hlater : sc.stirring = .stirredLaterOnly)
      (hkind : sc.dropKind = .milkOnMeat)
      (effectiveVol : Nat) (heff : effectiveVol = sc.pieceVol + sc.dropVol)
      (hlt : sc.restOfPotVol < 60 * effectiveVol) :
      ChananDeriv sc (.applies .basarBeChalav .doraisa anchorYD92_4_chanan_bbc_doraisa.toCitation)
  | other_below_drop_60_doraisa
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hlater : sc.stirring = .stirredLaterOnly)
      (hkind : sc.dropKind = .otherTorahIssur)
      (hlt_whole : sc.pieceVol + sc.restOfPotVol < 60 * sc.dropVol) :
      ChananDeriv sc (.applies .maachalosAsuros .doraisa anchorYD92_4_below_drop_60_doraisa.toCitation)
  | other_non_davuk_rest_ok
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hlater : sc.stirring = .stirredLaterOnly)
      (hkind : sc.dropKind = .otherTorahIssur)
      (hnon_davuk : sc.isDavukOrFullyOutOfGravy = false)
      (effectiveVol : Nat) (heff : effectiveVol = sc.dropVol)
      (h60_whole : sc.pieceVol + sc.restOfPotVol ≥ 60 * effectiveVol) :
      ChananDeriv sc (.notApplicable .maachalosAsuros anchorYD92_4_rema_non_davuk_rest_ok.toCitation)
  | other_mechaber_no_chanan_ok
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hlater : sc.stirring = .stirredLaterOnly)
      (hkind : sc.dropKind = .otherTorahIssur)
      (hdavuk : sc.isDavukOrFullyOutOfGravy = true)
      (hrule : chananRule.appliesToOtherIssurim = false)
      (effectiveVol : Nat) (heff : effectiveVol = sc.dropVol)
      (h60_whole : sc.pieceVol + sc.restOfPotVol ≥ 60 * effectiveVol) :
      ChananDeriv sc (.notApplicable .maachalosAsuros anchorYD92_4_mechaber_shear_issur.toCitation)
  | other_rema_below_drop_60_doraisa
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hlater : sc.stirring = .stirredLaterOnly)
      (hkind : sc.dropKind = .otherTorahIssur)
      (hdavuk : sc.isDavukOrFullyOutOfGravy = true)
      (hrule : chananRule.appliesToOtherIssurim = true)
      (h60_whole : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol)
      (hlt_rest : sc.restOfPotVol < 60 * sc.dropVol) :
      ChananDeriv sc (.applies .maachalosAsuros .doraisa anchorYD92_4_below_drop_60_doraisa.toCitation)
  | other_rema_chanan_bitul_ok
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hlater : sc.stirring = .stirredLaterOnly)
      (hkind : sc.dropKind = .otherTorahIssur)
      (hdavuk : sc.isDavukOrFullyOutOfGravy = true)
      (hrule : chananRule.appliesToOtherIssurim = true)
      (effectiveVol : Nat) (heff : effectiveVol = sc.pieceVol + sc.dropVol)
      (h60 : sc.restOfPotVol ≥ 60 * effectiveVol) :
      ChananDeriv sc (.notApplicable .maachalosAsuros anchorYD92_4_chanan_bbc_bitul_ok.toCitation)
  | other_rema_chanan_derabanan
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hlater : sc.stirring = .stirredLaterOnly)
      (hkind : sc.dropKind = .otherTorahIssur)
      (hdavuk : sc.isDavukOrFullyOutOfGravy = true)
      (hrule : chananRule.appliesToOtherIssurim = true)
      (effectiveVol : Nat) (heff : effectiveVol = sc.pieceVol + sc.dropVol)
      (h60_whole : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol)
      (hlt_eff : sc.restOfPotVol < 60 * effectiveVol)
      (hno_hm : sc.hefsedMerubah = false) :
      ChananDeriv sc (.applies .maachalosAsuros .derabanan anchorYD92_4_rema_chanan_shear_issur.toCitation)
  | other_rema_chanan_hefsed_merubah
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hlater : sc.stirring = .stirredLaterOnly)
      (hkind : sc.dropKind = .otherTorahIssur)
      (hdavuk : sc.isDavukOrFullyOutOfGravy = true)
      (hrule : chananRule.appliesToOtherIssurim = true)
      (effectiveVol : Nat) (heff : effectiveVol = sc.pieceVol + sc.dropVol)
      (h60_whole : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol)
      (hlt_eff : sc.restOfPotVol < 60 * effectiveVol)
      (hhm : sc.hefsedMerubah = true) :
      ChananDeriv sc (.needsPosek .maachalosAsuros (.assur .derabanan)
        Seif04.hefsedMerubahQuestion anchorYD92_4_hefsed_merubah.toCitation)

def ChananDeriv.findings
    [ChananOnOtherIssurimRule] {sc : ChananDropScenario} {v : ScopedVerdict} :
    ChananDeriv sc v → List IssurFinding
  | .zero_drop _ => []
  | .piece_local_bitul_ok _ _ => []
  | .stirred_initially_bitul_ok _ _ _ _ => []
  | .stirred_initially_below_60 _ _ _ _ =>
    let iss := sc.dropKind.issurId
    [⟨iss, issurSeverityForPot iss .doraisa, anchorYD92_1_2_stirred_covered_below60⟩]
  | .never_stirred_rest_ok _ _ _ _ => []
  | .never_stirred_rest_below_60 _ _ _ _ =>
    let iss := sc.dropKind.issurId
    [⟨iss, issurSeverityForPot iss .doraisa, anchorYD92_2_never_stirred_rest_below60⟩]
  | .bbc_chanan_bitul_ok _ _ _ _ _ _ _ => []
  | .bbc_chanan_doraisa _ _ _ _ _ _ _ =>
    [⟨.basarBeChalav, .doraisa .lav, anchorYD92_4_chanan_bbc_doraisa⟩]
  | .other_below_drop_60_doraisa _ _ _ _ _ =>
    [⟨.maachalosAsuros, .doraisa .lav, anchorYD92_4_below_drop_60_doraisa⟩]
  | .other_non_davuk_rest_ok _ _ _ _ _ _ _ _ => []
  | .other_mechaber_no_chanan_ok _ _ _ _ _ _ _ _ _ => []
  | .other_rema_below_drop_60_doraisa _ _ _ _ _ _ _ _ =>
    [⟨.maachalosAsuros, .doraisa .lav, anchorYD92_4_below_drop_60_doraisa⟩]
  | .other_rema_chanan_bitul_ok _ _ _ _ _ _ _ _ _ => []
  | .other_rema_chanan_derabanan _ _ _ _ _ _ _ _ _ _ _ =>
    [⟨.maachalosAsuros, .derabanan, anchorYD92_4_rema_chanan_shear_issur⟩]
  | .other_rema_chanan_hefsed_merubah _ _ _ _ _ _ _ _ _ _ _ =>
    [⟨.maachalosAsuros, .derabanan, anchorYD92_4_hefsed_merubah⟩]

def ChananDeriv.toDerivationNode
    [ChananOnOtherIssurimRule] {sc : ChananDropScenario} {v : ScopedVerdict} :
    ChananDeriv sc v → DerivationNode
  | .zero_drop _ =>
    .node "Siman92.chanan.zero_drop"
      "Zero forbidden drop volume -> Not Applicable"
      anchorYD92_1_zero_drop
      [("dropVol", "0"), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol)] [] []
  | .piece_local_bitul_ok _ _ =>
    .node "Siman92.chanan.piece_local_bitul_ok"
      "Hit piece alone >= 60x drop -> drop nullified locally, no Chanan -> Not Applicable"
      anchorYD92_1_hit_piece_local_60
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString sc.dropVol),
       ("threshold_60x", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("witness", s!"{sc.pieceVol} >= {60 * sc.dropVol}")] [] []
  | .stirred_initially_bitul_ok _ _ _ _ =>
    let wholePot := sc.pieceVol + sc.restOfPotVol
    .node "Siman92.chanan.stirred_initially_bitul_ok"
      "Pot stirred/covered initially (ni'er v'chisah m'techilah) and whole pot >= 60x drop -> no Chanan, Not Applicable"
      anchorYD92_1_2_stirred_covered_ok
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString sc.dropVol),
       ("threshold_60x", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("witness", s!"{wholePot} >= {60 * sc.dropVol}")] [] []
  | .stirred_initially_below_60 _ _ _ _ =>
    let wholePot := sc.pieceVol + sc.restOfPotVol
    .node "Siman92.chanan.stirred_initially_below_60"
      "Pot stirred/covered initially, but whole pot < 60x drop -> ASSUR (D'Oraisa — Lav)"
      anchorYD92_1_2_stirred_covered_below60
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString sc.dropVol),
       ("threshold_60x", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("witness", s!"{wholePot} < {60 * sc.dropVol}")] [] []
  | .never_stirred_rest_ok _ _ _ _ =>
    .node "Siman92.chanan.never_stirred_rest_ok"
      "Rema YD 92:2: Pot never stirred/covered; only hit piece forbidden, rest of pot >= 60x drop -> Not Applicable"
      anchorYD92_2_never_stirred_rest_ok
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString sc.dropVol),
       ("threshold_60x", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("witness", s!"{sc.restOfPotVol} >= {60 * sc.dropVol}")] [] []
  | .never_stirred_rest_below_60 _ _ _ _ =>
    .node "Siman92.chanan.never_stirred_rest_below_60"
      "Rema YD 92:2: Pot never stirred/covered and rest of pot < 60x drop -> ASSUR (D'Oraisa — Lav)"
      anchorYD92_2_never_stirred_rest_below60
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString sc.dropVol),
       ("threshold_60x", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("witness", s!"{sc.restOfPotVol} < {60 * sc.dropVol}")] [] []
  | .bbc_chanan_bitul_ok _ _ _ _ effVol _ _ =>
    .node "Siman92.chanan.bbc_chanan_bitul_ok"
      "Basar B'Chalav Chanan fires on hit piece, but rest of pot >= 60x (piece + drop) -> Not Applicable (rest of pot)"
      anchorYD92_4_chanan_bbc_bitul_ok
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString effVol),
       ("threshold_60x", s!"60 * {effVol} = {60 * effVol}"),
       ("witness", s!"{sc.restOfPotVol} >= {60 * effVol}")] [] []
  | .bbc_chanan_doraisa _ _ _ _ effVol _ _ =>
    .node "Siman92.chanan.bbc_chanan_doraisa"
      "Basar B'Chalav Chanan amplifies forbidden volume to (piece + drop); rest of pot < 60x -> ASSUR (D'Oraisa — Lav)"
      anchorYD92_4_chanan_bbc_doraisa
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString effVol),
       ("threshold_60x", s!"60 * {effVol} = {60 * effVol}"),
       ("witness", s!"{sc.restOfPotVol} < {60 * effVol}")] [] []
  | .other_below_drop_60_doraisa _ _ _ _ _ =>
    let wholePot := sc.pieceVol + sc.restOfPotVol
    .node "Siman92.chanan.other_below_drop_60_doraisa"
      "Whole pot (piece + rest) lacks even 60x against the original Torah drop -> ASSUR (D'Oraisa — Lav) L'Kuli Alma"
      anchorYD92_4_below_drop_60_doraisa
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString sc.dropVol),
       ("threshold_60x", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("witness", s!"{wholePot} < {60 * sc.dropVol}")] [] []
  | .other_non_davuk_rest_ok _ _ _ _ _ effVol _ _ =>
    let wholePot := sc.pieceVol + sc.restOfPotVol
    .node "Siman92.chanan.other_non_davuk_rest_ok"
      "She'ar Issur not davuk and partly in gravy: no Chanan on rest of pot L'Kuli Alma; whole pot >= 60x drop -> Not Applicable"
      anchorYD92_4_rema_non_davuk_rest_ok
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString effVol),
       ("threshold_60x", s!"60 * {effVol} = {60 * effVol}"),
       ("witness", s!"{wholePot} >= {60 * effVol}")] [] []
  | .other_mechaber_no_chanan_ok _ _ _ _ _ _ effVol _ _ =>
    let wholePot := sc.pieceVol + sc.restOfPotVol
    .node "Siman92.chanan.other_mechaber_no_chanan_ok"
      "Mechaber (SA YD 92:4): no Chanan on She'ar Issurim; piece + rest of pot >= 60x drop -> Not Applicable"
      anchorYD92_4_mechaber_shear_issur
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString effVol),
       ("threshold_60x", s!"60 * {effVol} = {60 * effVol}"),
       ("witness", s!"{wholePot} >= {60 * effVol}")]
      [⟨disputeChananOnOtherIssurim, false⟩] []
  | .other_rema_below_drop_60_doraisa _ _ _ _ _ _ _ _ =>
    .node "Siman92.chanan.other_rema_below_drop_60_doraisa"
      "Rema (YD 92:4): hit piece became Chanan, so it cannot join rest of pot; rest of pot < 60x drop -> ASSUR (D'Oraisa — Lav)"
      anchorYD92_4_below_drop_60_doraisa
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString (sc.pieceVol + sc.dropVol)),
       ("threshold_60x_drop", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("witness", s!"{sc.restOfPotVol} < {60 * sc.dropVol}")]
      [⟨disputeChananOnOtherIssurim, true⟩] []
  | .other_rema_chanan_bitul_ok _ _ _ _ _ _ effVol _ _ =>
    .node "Siman92.chanan.other_rema_chanan_bitul_ok"
      "Rema (YD 92:4) applies Chanan to She'ar Issurim, and rest of pot >= 60x (piece + drop) -> Not Applicable"
      anchorYD92_4_chanan_bbc_bitul_ok
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString effVol),
       ("threshold_60x", s!"60 * {effVol} = {60 * effVol}"),
       ("witness", s!"{sc.restOfPotVol} >= {60 * effVol}")]
      [⟨disputeChananOnOtherIssurim, true⟩] []
  | .other_rema_chanan_derabanan _ _ _ _ _ _ effVol _ _ _ _ =>
    .node "Siman92.chanan.other_rema_chanan_derabanan"
      "Rema & Shach (YD 92:4): Chanan b'She'ar Issurim forbids pot D'Rabbanan (60x drop met, < 60x piece+drop)"
      anchorYD92_4_rema_chanan_shear_issur
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString effVol),
       ("threshold_60x_drop", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("threshold_60x_chanan", s!"60 * {effVol} = {60 * effVol}"),
       ("witness", s!"{60 * sc.dropVol} <= {sc.restOfPotVol} < {60 * effVol}")]
      [⟨disputeChananOnOtherIssurim, true⟩] []
  | .other_rema_chanan_hefsed_merubah _ _ _ _ _ _ effVol _ _ _ _ =>
    .node "Siman92.chanan.other_rema_chanan_hefsed_merubah"
      "Rema & Shach (YD 92:4): Chanan b'She'ar Issurim with Hefsed Merubah -> POSEK BOUNDARY (Floor: D'Rabbanan)"
      anchorYD92_4_hefsed_merubah
      [("dropVol", toString sc.dropVol), ("pieceVol", toString sc.pieceVol),
       ("restOfPotVol", toString sc.restOfPotVol), ("effectiveVol", toString effVol),
       ("threshold_60x_drop", s!"60 * {sc.dropVol} = {60 * sc.dropVol}"),
       ("threshold_60x_chanan", s!"60 * {effVol} = {60 * effVol}"),
       ("witness", s!"{60 * sc.dropVol} <= {sc.restOfPotVol} < {60 * effVol}"),
       ("hefsedMerubah", "true")]
      [⟨disputeChananOnOtherIssurim, true⟩] []

/-- Exhaustive constructive deriver for SA & Rema YD 92:2–4 **rest-of-pot** *Chanan* evaluation. -/
def deriveChananDrop
    [chananRule : ChananOnOtherIssurimRule] (sc : ChananDropScenario) :
    Σ v : ScopedVerdict, ChananDeriv sc v :=
  if h0 : sc.dropVol = 0 then
    ⟨_, .zero_drop h0⟩
  else
    have hpos : 0 < sc.dropVol := Nat.pos_of_ne_zero h0
    if hpiece : sc.pieceVol ≥ 60 * sc.dropVol then
      ⟨_, .piece_local_bitul_ok hpos hpiece⟩
    else
      have hpiece_lt : sc.pieceVol < 60 * sc.dropVol := Nat.lt_of_not_ge hpiece
      match hst : sc.stirring with
      | .stirredOrCoveredInitially =>
        if h60 : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol then
          ⟨_, .stirred_initially_bitul_ok hpos hpiece_lt hst h60⟩
        else
          ⟨_, .stirred_initially_below_60 hpos hpiece_lt hst (Nat.lt_of_not_ge h60)⟩
      | .neverStirredOrCovered =>
        if h60 : sc.restOfPotVol ≥ 60 * sc.dropVol then
          ⟨_, .never_stirred_rest_ok hpos hpiece_lt hst h60⟩
        else
          ⟨_, .never_stirred_rest_below_60 hpos hpiece_lt hst (Nat.lt_of_not_ge h60)⟩
      | .stirredLaterOnly =>
        match hk : sc.dropKind with
        | .milkOnMeat =>
          let effVol := sc.pieceVol + sc.dropVol
          if h60 : sc.restOfPotVol ≥ 60 * effVol then
            ⟨_, .bbc_chanan_bitul_ok hpos hpiece_lt hst hk effVol rfl h60⟩
          else
            ⟨_, .bbc_chanan_doraisa hpos hpiece_lt hst hk effVol rfl (Nat.lt_of_not_ge h60)⟩
        | .otherTorahIssur =>
          if h60_whole : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol then
            match hd : sc.isDavukOrFullyOutOfGravy with
            | false =>
              ⟨_, .other_non_davuk_rest_ok hpos hpiece_lt hst hk hd sc.dropVol rfl h60_whole⟩
            | true =>
              match hrule : chananRule.appliesToOtherIssurim with
              | false =>
                ⟨_, .other_mechaber_no_chanan_ok hpos hpiece_lt hst hk hd hrule sc.dropVol rfl h60_whole⟩
              | true =>
                let effVol := sc.pieceVol + sc.dropVol
                if h60_eff : sc.restOfPotVol ≥ 60 * effVol then
                  ⟨_, .other_rema_chanan_bitul_ok hpos hpiece_lt hst hk hd hrule effVol rfl h60_eff⟩
                else
                  have hlt_eff : sc.restOfPotVol < 60 * effVol := Nat.lt_of_not_ge h60_eff
                  match hhm : sc.hefsedMerubah with
                  | false =>
                    ⟨_, .other_rema_chanan_derabanan hpos hpiece_lt hst hk hd hrule effVol rfl
                          h60_whole hlt_eff hhm⟩
                  | true =>
                    ⟨_, .other_rema_chanan_hefsed_merubah hpos hpiece_lt hst hk hd hrule effVol rfl
                          h60_whole hlt_eff hhm⟩
          else
            ⟨_, .other_below_drop_60_doraisa hpos hpiece_lt hst hk (Nat.lt_of_not_ge h60_whole)⟩

/-- **Strong Soundness Theorem (`ChananDeriv` — Rest of Pot):**
`deriveChananDrop` agrees with `evalChananDrop` (`evalChananRestOfPot`) on BOTH
`floorRuling` AND `isNeedsPosek` across ALL scenarios and *shitos*! -/
theorem deriveChanan_eq_eval
    [chananRule : ChananOnOtherIssurimRule] (sc : ChananDropScenario) :
    (deriveChananDrop sc).1.floorRuling = (evalChananDrop sc).floorRuling ∧
    isNeedsPosek (deriveChananDrop sc).1 = isNeedsPosek (evalChananDrop sc) := by
  rcases sc with ⟨dk, dv, pv, rv, stir, dav, hm⟩
  unfold deriveChananDrop evalChananDrop evalChananRestOfPot evalChananRestOfPotOutcome
    Seif02.seif_92_2_restOfPotPreChanan Seif04.seif_92_4_restOfPotStirredLater
  dsimp only
  by_cases h0 : dv = 0
  · simp [h0, renderChananOutcome, ScopedVerdict.floorRuling, isNeedsPosek]
  · have h_ne : (dv == 0) = false := by simp [h0]
    simp only [h0, ↓reduceDIte, h_ne, Bool.false_eq_true, ↓reduceIte]
    by_cases hpiece : pv ≥ 60 * dv
    · have hp60 : hasSixtyFold pv dv = true := (hasSixtyFold_iff_ge _ _).mpr hpiece
      simp [hpiece, hp60, renderChananOutcome, ScopedVerdict.floorRuling, isNeedsPosek]
    · have hp60 : hasSixtyFold pv dv = false := by
        cases h : hasSixtyFold pv dv with
        | false => rfl
        | true => exact False.elim (hpiece ((hasSixtyFold_iff_ge _ _).mp h))
      simp only [hpiece, ↓reduceDIte, hp60, Bool.false_eq_true, ↓reduceIte]
      cases stir with
      | stirredOrCoveredInitially =>
        by_cases h60 : pv + rv ≥ 60 * dv
        · have hs60 : hasSixtyFold (pv + rv) dv = true := (hasSixtyFold_iff_ge _ _).mpr h60
          simp [h60, hs60, renderChananOutcome, ScopedVerdict.floorRuling, isNeedsPosek]
        · have hs60 : hasSixtyFold (pv + rv) dv = false := by
            cases h : hasSixtyFold (pv + rv) dv with
            | false => rfl
            | true => exact False.elim (h60 ((hasSixtyFold_iff_ge _ _).mp h))
          simp [h60, hs60, renderChananOutcome, ScopedVerdict.floorRuling, isNeedsPosek]
      | neverStirredOrCovered =>
        by_cases h60 : rv ≥ 60 * dv
        · have hs60 : hasSixtyFold rv dv = true := (hasSixtyFold_iff_ge _ _).mpr h60
          simp [h60, hs60, renderChananOutcome, ScopedVerdict.floorRuling, isNeedsPosek]
        · have hs60 : hasSixtyFold rv dv = false := by
            cases h : hasSixtyFold rv dv with
            | false => rfl
            | true => exact False.elim (h60 ((hasSixtyFold_iff_ge _ _).mp h))
          simp [h60, hs60, renderChananOutcome, ScopedVerdict.floorRuling, isNeedsPosek]
      | stirredLaterOnly =>
        cases dk with
        | milkOnMeat =>
          simp only [Seif04.seif_92_4_chananApplies, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases h60 : rv ≥ 60 * (pv + dv)
          · have hr60 : hasSixtyFold rv (pv + dv) = true := (hasSixtyFold_iff_ge _ _).mpr h60
            simp [h60, hr60, renderChananOutcome, ScopedVerdict.floorRuling, isNeedsPosek]
          · have hr60 : hasSixtyFold rv (pv + dv) = false := by
              cases h : hasSixtyFold rv (pv + dv) with
              | false => rfl
              | true => exact False.elim (h60 ((hasSixtyFold_iff_ge _ _).mp h))
            simp [h60, hr60, renderChananOutcome, ScopedVerdict.floorRuling, isNeedsPosek]
        | otherTorahIssur =>
          simp only [Seif04.seif_92_4_chananApplies]
          by_cases h60_whole : pv + rv ≥ 60 * dv
          · have hw60 : hasSixtyFold (pv + rv) dv = true := (hasSixtyFold_iff_ge _ _).mpr h60_whole
            simp only [h60_whole, ↓reduceDIte]
            cases dav with
            | false =>
              rcases chananRule with ⟨app⟩
              cases app <;> simp [hw60, renderChananOutcome, ScopedVerdict.floorRuling, isNeedsPosek]
            | true =>
              rcases chananRule with ⟨app⟩
              cases app with
              | false =>
                simp [hw60, renderChananOutcome, ScopedVerdict.floorRuling, isNeedsPosek]
              | true =>
                simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                by_cases h60_eff : rv ≥ 60 * (pv + dv)
                · have he60 : hasSixtyFold rv (pv + dv) = true := (hasSixtyFold_iff_ge _ _).mpr h60_eff
                  simp [h60_eff, he60, renderChananOutcome, ScopedVerdict.floorRuling, isNeedsPosek]
                · have he60 : hasSixtyFold rv (pv + dv) = false := by
                    cases h : hasSixtyFold rv (pv + dv) with
                    | false => rfl
                    | true => exact False.elim (h60_eff ((hasSixtyFold_iff_ge _ _).mp h))
                  simp only [h60_eff, ↓reduceDIte, he60, Bool.false_eq_true, ↓reduceIte, hw60]
                  cases hm <;> simp [renderChananOutcome, ScopedVerdict.floorRuling, isNeedsPosek]
          · have hw60 : hasSixtyFold (pv + rv) dv = false := by
              cases h : hasSixtyFold (pv + rv) dv with
              | false => rfl
              | true => exact False.elim (h60_whole ((hasSixtyFold_iff_ge _ _).mp h))
            have he60 : hasSixtyFold rv (pv + dv) = false := by
              cases h : hasSixtyFold rv (pv + dv) with
              | false => rfl
              | true =>
                have hge := (hasSixtyFold_iff_ge _ _).mp h
                exact False.elim (h60_whole (by omega))
            simp only [h60_whole, ↓reduceDIte]
            rcases chananRule with ⟨app⟩
            cases app <;> cases dav <;>
              simp [hw60, he60, renderChananOutcome, ScopedVerdict.floorRuling, isNeedsPosek]

/-- Package a `ChananDeriv` into a proof-carrying `CertifiedStep`. -/
def mkChananCertifiedStep
    [ChananOnOtherIssurimRule] {sc : ChananDropScenario} {v : ScopedVerdict}
    (d : ChananDeriv sc v) : CertifiedStep :=
  { verdict := v, findings := d.findings, derivation := d.toDerivationNode }

/-- Trace-guided `DisputeTree CertifiedStep` for SA & Rema YD 92:2–4 **rest-of-pot** *Chanan*.
Only queries `disputeChananOnOtherIssurim` when `dropVol > 0`, `pieceVol < 60 * dropVol`,
`stirring = .stirredLaterOnly`, `dropKind = .otherTorahIssur`, `isDavukOrFullyOutOfGravy = true`,
AND `pieceVol + restOfPotVol ≥ 60 * dropVol`. -/
def deriveChananStepTree (sc : ChananDropScenario) : DisputeTree CertifiedStep :=
  if sc.dropVol == 0 || hasSixtyFold sc.pieceVol sc.dropVol then
    letI : ChananOnOtherIssurimRule := ⟨false⟩
    .leaf (mkChananCertifiedStep (deriveChananDrop sc).2)
  else
    match sc.stirring with
    | .stirredOrCoveredInitially | .neverStirredOrCovered =>
      letI : ChananOnOtherIssurimRule := ⟨false⟩
      .leaf (mkChananCertifiedStep (deriveChananDrop sc).2)
    | .stirredLaterOnly =>
      match sc.dropKind with
      | .milkOnMeat =>
        letI : ChananOnOtherIssurimRule := ⟨false⟩
        .leaf (mkChananCertifiedStep (deriveChananDrop sc).2)
      | .otherTorahIssur =>
        if !sc.isDavukOrFullyOutOfGravy || !hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol then
          letI : ChananOnOtherIssurimRule := ⟨false⟩
          .leaf (mkChananCertifiedStep (deriveChananDrop sc).2)
        else do
          let applies ← DisputeTree.ask disputeChananOnOtherIssurim
          letI : ChananOnOtherIssurimRule := ⟨applies⟩
          pure (mkChananCertifiedStep (deriveChananDrop sc).2)

/-- **Certified Trace-Equivalence Theorem (`Chanan` — Rest of Pot):**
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
  · cases hp : hasSixtyFold sc.pieceVol sc.dropVol
    · cases hs : sc.stirring
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_leaf,
                   mkChananCertifiedStep]
        have hfalse := @deriveChanan_eq_eval ⟨false⟩ sc
        rw [hfalse.1, hfalse.2]
        cases htot : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol <;>
          simp [evalChananDrop, evalChananRestOfPot, evalChananRestOfPotOutcome,
                Seif02.seif_92_2_restOfPotPreChanan, renderChananOutcome, h0, hp, hs, htot]
      · cases hk : sc.dropKind
        · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_leaf,
                     mkChananCertifiedStep]
          have hfalse := @deriveChanan_eq_eval ⟨false⟩ sc
          rw [hfalse.1, hfalse.2]
          simp [evalChananDrop, evalChananRestOfPot, evalChananRestOfPotOutcome,
                Seif02.seif_92_2_restOfPotPreChanan, Seif04.seif_92_4_restOfPotStirredLater,
                Seif04.seif_92_4_chananApplies, renderChananOutcome, h0, hp, hs, hk]
        · cases hd : sc.isDavukOrFullyOutOfGravy
          · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or,
                       DisputeTree.eval_leaf, mkChananCertifiedStep]
            have hfalse := @deriveChanan_eq_eval ⟨false⟩ sc
            rw [hfalse.1, hfalse.2]
            cases htot : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol <;>
              cases v disputeChananOnOtherIssurim.id <;>
                simp [evalChananDrop, evalChananRestOfPot, evalChananRestOfPotOutcome,
                      Seif02.seif_92_2_restOfPotPreChanan, Seif04.seif_92_4_restOfPotStirredLater,
                      Seif04.seif_92_4_chananApplies, renderChananOutcome,
                      h0, hp, hs, hk, hd, htot, ScopedVerdict.floorRuling, isNeedsPosek]
          · cases hw : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol
            · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
                         DisputeTree.eval_leaf, mkChananCertifiedStep]
              have hfalse := @deriveChanan_eq_eval ⟨false⟩ sc
              rw [hfalse.1, hfalse.2]
              have h0' : sc.dropVol ≠ 0 := by simpa using h0
              have h_lt_whole : sc.pieceVol + sc.restOfPotVol < 60 * sc.dropVol :=
                Nat.lt_of_not_ge fun hge => by
                  have := (hasSixtyFold_iff_ge _ _).mpr hge
                  rw [hw] at this; cases this
              have he60 : hasSixtyFold sc.restOfPotVol (sc.pieceVol + sc.dropVol) = false :=
                below_sixty_fold_fails_bitul sc.restOfPotVol (sc.pieceVol + sc.dropVol)
                  (by omega) (by omega)
              cases v disputeChananOnOtherIssurim.id <;>
                simp [evalChananDrop, evalChananRestOfPot, evalChananRestOfPotOutcome,
                      Seif02.seif_92_2_restOfPotPreChanan, Seif04.seif_92_4_restOfPotStirredLater,
                      Seif04.seif_92_4_chananApplies, renderChananOutcome,
                      h0, hp, hs, hk, hd, hw, he60, ScopedVerdict.floorRuling, isNeedsPosek]
            · simp only [Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                         Bind.bind, Pure.pure, DisputeTree.eval_bind, DisputeTree.eval_leaf,
                         mkChananCertifiedStep]
              rw [DisputeTree.eval_ask]
              exact @deriveChanan_eq_eval ⟨v disputeChananOnOtherIssurim.id⟩ sc
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_leaf,
                   mkChananCertifiedStep]
        have hfalse := @deriveChanan_eq_eval ⟨false⟩ sc
        rw [hfalse.1, hfalse.2]
        cases hrest : hasSixtyFold sc.restOfPotVol sc.dropVol <;>
          simp [evalChananDrop, evalChananRestOfPot, evalChananRestOfPotOutcome,
                Seif02.seif_92_2_restOfPotPreChanan, renderChananOutcome, h0, hp, hs, hrest]
    · simp only [Bool.false_or, ↓reduceIte, DisputeTree.eval_leaf, mkChananCertifiedStep]
      have hfalse := @deriveChanan_eq_eval ⟨false⟩ sc
      rw [hfalse.1, hfalse.2]
      simp [evalChananDrop, evalChananRestOfPot, evalChananRestOfPotOutcome,
            Seif02.seif_92_2_restOfPotPreChanan, renderChananOutcome, h0, hp]
  · simp only [Bool.true_or, ↓reduceIte, DisputeTree.eval_leaf, mkChananCertifiedStep]
    have hfalse := @deriveChanan_eq_eval ⟨false⟩ sc
    rw [hfalse.1, hfalse.2]
    simp [evalChananDrop, evalChananRestOfPot, evalChananRestOfPotOutcome,
          Seif02.seif_92_2_restOfPotPreChanan, renderChananOutcome, h0]

/-- **4-Part `PsakReceipt` Entrypoint (*Chanan* Rest-of-Pot Evaluation, SA & Rema YD 92:2–4).** -/
def evalChananReceipt (title : String) (sc : ChananDropScenario) : PsakReceipt :=
  composeCompoundReceipt
    title
    sc.toScenarioFacts
    [deriveChananStepTree sc]
    chananCheckedDomains
    chananUncheckedDomains
    chananAssumedMetzius

/-! ### 3B. Hit-Piece Constructive Derivation (`ChananHitPieceDeriv`) & `evalChananHitPieceReceipt` -/

/-- Constructive `Type`-valued derivation for SA & Rema YD 92:2–4 **hit-piece** evaluation,
recording `disputeChananOnOtherIssurim` whenever `stirredLaterOnly`, `.otherTorahIssur`, and
`pieceVol + restOfPotVol ≥ 60 * dropVol` (EVEN when `isDavukOrFullyOutOfGravy = false`!). -/
inductive ChananHitPieceDeriv [chananRule : ChananOnOtherIssurimRule] (sc : ChananDropScenario) :
    ScopedVerdict → Type where
  | zero_drop
      (h0 : sc.dropVol = 0) :
      ChananHitPieceDeriv sc (.notApplicable sc.dropKind.issurId anchorYD92_1_zero_drop.toCitation)
  | piece_local_bitul_ok
      (hpos : 0 < sc.dropVol)
      (h60 : sc.pieceVol ≥ 60 * sc.dropVol) :
      ChananHitPieceDeriv sc (.notApplicable sc.dropKind.issurId anchorYD92_1_hit_piece_local_60.toCitation)
  | stirred_initially_bitul_ok
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hstir : sc.stirring = .stirredOrCoveredInitially)
      (h60 : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol) :
      ChananHitPieceDeriv sc (.notApplicable sc.dropKind.issurId anchorYD92_1_2_stirred_covered_ok.toCitation)
  | stirred_initially_below_60
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hstir : sc.stirring = .stirredOrCoveredInitially)
      (hlt : sc.pieceVol + sc.restOfPotVol < 60 * sc.dropVol) :
      ChananHitPieceDeriv sc (.applies sc.dropKind.issurId .doraisa anchorYD92_1_2_stirred_covered_below60.toCitation)
  | never_stirred_hit_piece_doraisa
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hnever : sc.stirring = .neverStirredOrCovered) :
      ChananHitPieceDeriv sc (.applies sc.dropKind.issurId .doraisa anchorYD92_1_hit_piece_assur.toCitation)
  | bbc_stirred_later_hit_piece_doraisa
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hlater : sc.stirring = .stirredLaterOnly)
      (hkind : sc.dropKind = .milkOnMeat) :
      ChananHitPieceDeriv sc (.applies .basarBeChalav .doraisa anchorYD92_1_hit_piece_assur.toCitation)
  | other_below_drop_60_doraisa
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hlater : sc.stirring = .stirredLaterOnly)
      (hkind : sc.dropKind = .otherTorahIssur)
      (hlt_whole : sc.pieceVol + sc.restOfPotVol < 60 * sc.dropVol) :
      ChananHitPieceDeriv sc (.applies .maachalosAsuros .doraisa anchorYD92_4_below_drop_60_doraisa.toCitation)
  | other_mechaber_hit_piece_ok
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hlater : sc.stirring = .stirredLaterOnly)
      (hkind : sc.dropKind = .otherTorahIssur)
      (h60_whole : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol)
      (hrule : chananRule.appliesToOtherIssurim = false) :
      ChananHitPieceDeriv sc (.notApplicable .maachalosAsuros anchorYD92_4_mechaber_shear_issur.toCitation)
  | other_rema_davuk_hit_piece_derabanan
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hlater : sc.stirring = .stirredLaterOnly)
      (hkind : sc.dropKind = .otherTorahIssur)
      (h60_whole : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol)
      (hrule : chananRule.appliesToOtherIssurim = true)
      (hdavuk : sc.isDavukOrFullyOutOfGravy = true) :
      ChananHitPieceDeriv sc (.applies .maachalosAsuros .derabanan anchorYD92_4_rema_chanan_shear_issur.toCitation)
  | other_rema_non_davuk_hit_piece_derabanan
      (hpos : 0 < sc.dropVol)
      (hpiece_lt : sc.pieceVol < 60 * sc.dropVol)
      (hlater : sc.stirring = .stirredLaterOnly)
      (hkind : sc.dropKind = .otherTorahIssur)
      (h60_whole : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol)
      (hrule : chananRule.appliesToOtherIssurim = true)
      (hnon_davuk : sc.isDavukOrFullyOutOfGravy = false) :
      ChananHitPieceDeriv sc (.applies .maachalosAsuros .derabanan anchorYD92_4_rema_non_davuk_hit_piece.toCitation)

def ChananHitPieceDeriv.findings
    [ChananOnOtherIssurimRule] {sc : ChananDropScenario} {v : ScopedVerdict} :
    ChananHitPieceDeriv sc v → List IssurFinding
  | .zero_drop _ => []
  | .piece_local_bitul_ok _ _ => []
  | .stirred_initially_bitul_ok _ _ _ _ => []
  | .stirred_initially_below_60 _ _ _ _ =>
    let iss := sc.dropKind.issurId
    [⟨iss, issurSeverityForPot iss .doraisa, anchorYD92_1_2_stirred_covered_below60⟩]
  | .never_stirred_hit_piece_doraisa _ _ _ =>
    let iss := sc.dropKind.issurId
    [⟨iss, issurSeverityForPot iss .doraisa, anchorYD92_1_hit_piece_assur⟩]
  | .bbc_stirred_later_hit_piece_doraisa _ _ _ _ =>
    [⟨.basarBeChalav, .doraisa .lav, anchorYD92_1_hit_piece_assur⟩]
  | .other_below_drop_60_doraisa _ _ _ _ _ =>
    [⟨.maachalosAsuros, .doraisa .lav, anchorYD92_4_below_drop_60_doraisa⟩]
  | .other_mechaber_hit_piece_ok _ _ _ _ _ _ => []
  | .other_rema_davuk_hit_piece_derabanan _ _ _ _ _ _ _ =>
    [⟨.maachalosAsuros, .derabanan, anchorYD92_4_rema_chanan_shear_issur⟩]
  | .other_rema_non_davuk_hit_piece_derabanan _ _ _ _ _ _ _ =>
    [⟨.maachalosAsuros, .derabanan, anchorYD92_4_rema_non_davuk_hit_piece⟩]

def ChananHitPieceDeriv.toDerivationNode
    [ChananOnOtherIssurimRule] {sc : ChananDropScenario} {v : ScopedVerdict} :
    ChananHitPieceDeriv sc v → DerivationNode
  | .zero_drop _ =>
    .node "Siman92.hitPiece.zero_drop"
      "Zero forbidden drop volume -> hit piece Not Applicable"
      anchorYD92_1_zero_drop [("dropVol", "0")] [] []
  | .piece_local_bitul_ok _ _ =>
    .node "Siman92.hitPiece.piece_local_bitul_ok"
      "Hit piece alone >= 60x drop -> drop nullified locally -> hit piece Not Applicable"
      anchorYD92_1_hit_piece_local_60
      [("pieceVol", toString sc.pieceVol), ("dropVol", toString sc.dropVol),
       ("witness", s!"{sc.pieceVol} >= {60 * sc.dropVol}")] [] []
  | .stirred_initially_bitul_ok _ _ _ _ =>
    let wholePot := sc.pieceVol + sc.restOfPotVol
    .node "Siman92.hitPiece.stirred_initially_bitul_ok"
      "Pot stirred/covered initially and whole pot >= 60x drop -> hit piece Not Applicable"
      anchorYD92_1_2_stirred_covered_ok
      [("wholePot", toString wholePot), ("dropVol", toString sc.dropVol),
       ("witness", s!"{wholePot} >= {60 * sc.dropVol}")] [] []
  | .stirred_initially_below_60 _ _ _ _ =>
    let wholePot := sc.pieceVol + sc.restOfPotVol
    .node "Siman92.hitPiece.stirred_initially_below_60"
      "Even with initial stirring/covering, whole pot < 60x drop -> hit piece ASSUR (D'Oraisa — Lav)"
      anchorYD92_1_2_stirred_covered_below60
      [("wholePot", toString wholePot), ("dropVol", toString sc.dropVol),
       ("witness", s!"{wholePot} < {60 * sc.dropVol}")] [] []
  | .never_stirred_hit_piece_doraisa _ _ _ =>
    .node "Siman92.hitPiece.never_stirred_doraisa"
      "Rema YD 92:2: Pot never stirred/covered and hit piece < 60x drop -> hit piece ASSUR (D'Oraisa — Lav)"
      anchorYD92_1_hit_piece_assur
      [("pieceVol", toString sc.pieceVol), ("dropVol", toString sc.dropVol),
       ("witness", s!"{sc.pieceVol} < {60 * sc.dropVol}")] [] []
  | .bbc_stirred_later_hit_piece_doraisa _ _ _ _ =>
    .node "Siman92.hitPiece.bbc_chanan_doraisa"
      "SA YD 92:2–3: Basar B'Chalav hit piece < 60x drop became Chanan -> hit piece ASSUR (D'Oraisa — Lav)"
      anchorYD92_1_hit_piece_assur
      [("pieceVol", toString sc.pieceVol), ("dropVol", toString sc.dropVol),
       ("witness", s!"{sc.pieceVol} < {60 * sc.dropVol}")] [] []
  | .other_below_drop_60_doraisa _ _ _ _ _ =>
    let wholePot := sc.pieceVol + sc.restOfPotVol
    .node "Siman92.hitPiece.other_below_drop_60_doraisa"
      "Whole pot < 60x original Torah drop -> hit piece ASSUR (D'Oraisa — Lav) L'Kuli Alma"
      anchorYD92_4_below_drop_60_doraisa
      [("wholePot", toString wholePot), ("dropVol", toString sc.dropVol),
       ("witness", s!"{wholePot} < {60 * sc.dropVol}")] [] []
  | .other_mechaber_hit_piece_ok _ _ _ _ _ _ =>
    let wholePot := sc.pieceVol + sc.restOfPotVol
    .node "Siman92.hitPiece.other_mechaber_ok"
      "Mechaber (SA YD 92:4): no Chanan b'She'ar Issurim and whole pot >= 60x drop -> hit piece returns to permitted (חוזרת להיות מותרת)"
      anchorYD92_4_mechaber_shear_issur
      [("wholePot", toString wholePot), ("dropVol", toString sc.dropVol),
       ("witness", s!"{wholePot} >= {60 * sc.dropVol}")]
      [⟨disputeChananOnOtherIssurim, false⟩] []
  | .other_rema_davuk_hit_piece_derabanan _ _ _ _ _ _ _ =>
    let wholePot := sc.pieceVol + sc.restOfPotVol
    .node "Siman92.hitPiece.other_rema_davuk_derabanan"
      "Rema & Shach (YD 92:4): Chanan b'She'ar Issurim (davuk/out of gravy) -> hit piece ASSUR (D'Rabbanan)"
      anchorYD92_4_rema_chanan_shear_issur
      [("wholePot", toString wholePot), ("dropVol", toString sc.dropVol),
       ("witness", s!"{wholePot} >= {60 * sc.dropVol}")]
      [⟨disputeChananOnOtherIssurim, true⟩] []
  | .other_rema_non_davuk_hit_piece_derabanan _ _ _ _ _ _ _ =>
    let wholePot := sc.pieceVol + sc.restOfPotVol
    .node "Siman92.hitPiece.other_rema_non_davuk_derabanan"
      "Rema (YD 92:4): Not davuk / partly in gravy -> no Chanan on rest, but stringent to forbid hit piece (יש להחמיר לאסור אותה חתיכה) -> ASSUR (D'Rabbanan)"
      anchorYD92_4_rema_non_davuk_hit_piece
      [("wholePot", toString wholePot), ("dropVol", toString sc.dropVol),
       ("witness", s!"{wholePot} >= {60 * sc.dropVol}")]
      [⟨disputeChananOnOtherIssurim, true⟩] []

/-- Exhaustive constructive deriver for SA & Rema YD 92:2–4 **hit-piece** evaluation. -/
def deriveChananHitPiece
    [chananRule : ChananOnOtherIssurimRule] (sc : ChananDropScenario) :
    Σ v : ScopedVerdict, ChananHitPieceDeriv sc v :=
  if h0 : sc.dropVol = 0 then
    ⟨_, .zero_drop h0⟩
  else
    have hpos : 0 < sc.dropVol := Nat.pos_of_ne_zero h0
    if hpiece : sc.pieceVol ≥ 60 * sc.dropVol then
      ⟨_, .piece_local_bitul_ok hpos hpiece⟩
    else
      have hpiece_lt : sc.pieceVol < 60 * sc.dropVol := Nat.lt_of_not_ge hpiece
      match hst : sc.stirring with
      | .stirredOrCoveredInitially =>
        if h60 : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol then
          ⟨_, .stirred_initially_bitul_ok hpos hpiece_lt hst h60⟩
        else
          ⟨_, .stirred_initially_below_60 hpos hpiece_lt hst (Nat.lt_of_not_ge h60)⟩
      | .neverStirredOrCovered =>
        ⟨_, .never_stirred_hit_piece_doraisa hpos hpiece_lt hst⟩
      | .stirredLaterOnly =>
        match hk : sc.dropKind with
        | .milkOnMeat =>
          ⟨_, .bbc_stirred_later_hit_piece_doraisa hpos hpiece_lt hst hk⟩
        | .otherTorahIssur =>
          if h60_whole : sc.pieceVol + sc.restOfPotVol ≥ 60 * sc.dropVol then
            match hrule : chananRule.appliesToOtherIssurim with
            | false =>
              ⟨_, .other_mechaber_hit_piece_ok hpos hpiece_lt hst hk h60_whole hrule⟩
            | true =>
              match hd : sc.isDavukOrFullyOutOfGravy with
              | true =>
                ⟨_, .other_rema_davuk_hit_piece_derabanan hpos hpiece_lt hst hk h60_whole hrule hd⟩
              | false =>
                ⟨_, .other_rema_non_davuk_hit_piece_derabanan hpos hpiece_lt hst hk h60_whole hrule hd⟩
          else
            ⟨_, .other_below_drop_60_doraisa hpos hpiece_lt hst hk (Nat.lt_of_not_ge h60_whole)⟩

/-- **Strong Soundness Theorem (`ChananHitPieceDeriv`):**
`deriveChananHitPiece` agrees with `evalChananHitPiece` on `floorRuling` across ALL scenarios and *shitos*! -/
theorem deriveChananHitPiece_eq_eval
    [chananRule : ChananOnOtherIssurimRule] (sc : ChananDropScenario) :
    (deriveChananHitPiece sc).1.floorRuling = (evalChananHitPiece sc).floorRuling := by
  rcases sc with ⟨dk, dv, pv, rv, stir, dav, hm⟩
  unfold deriveChananHitPiece evalChananHitPiece evalChananHitPieceOutcome
    Seif02.seif_92_2_hitPiecePreChanan Seif04.seif_92_4_hitPieceStirredLater
  dsimp only
  by_cases h0 : dv = 0
  · simp [h0, renderChananOutcome, ScopedVerdict.floorRuling]
  · have h_ne : (dv == 0) = false := by simp [h0]
    simp only [h0, ↓reduceDIte, h_ne, Bool.false_eq_true, ↓reduceIte]
    by_cases hpiece : pv ≥ 60 * dv
    · have hp60 : hasSixtyFold pv dv = true := (hasSixtyFold_iff_ge _ _).mpr hpiece
      simp [hpiece, hp60, renderChananOutcome, ScopedVerdict.floorRuling]
    · have hp60 : hasSixtyFold pv dv = false := by
        cases h : hasSixtyFold pv dv with
        | false => rfl
        | true => exact False.elim (hpiece ((hasSixtyFold_iff_ge _ _).mp h))
      simp only [hpiece, ↓reduceDIte, hp60, Bool.false_eq_true, ↓reduceIte]
      cases stir with
      | stirredOrCoveredInitially =>
        by_cases h60 : pv + rv ≥ 60 * dv
        · have hs60 : hasSixtyFold (pv + rv) dv = true := (hasSixtyFold_iff_ge _ _).mpr h60
          simp [h60, hs60, renderChananOutcome, ScopedVerdict.floorRuling]
        · have hs60 : hasSixtyFold (pv + rv) dv = false := by
            cases h : hasSixtyFold (pv + rv) dv with
            | false => rfl
            | true => exact False.elim (h60 ((hasSixtyFold_iff_ge _ _).mp h))
          simp [h60, hs60, renderChananOutcome, ScopedVerdict.floorRuling]
      | neverStirredOrCovered =>
        simp [renderChananOutcome, ScopedVerdict.floorRuling]
      | stirredLaterOnly =>
        cases dk with
        | milkOnMeat =>
          simp [renderChananOutcome, ScopedVerdict.floorRuling]
        | otherTorahIssur =>
          by_cases h60_whole : pv + rv ≥ 60 * dv
          · have hw60 : hasSixtyFold (pv + rv) dv = true := (hasSixtyFold_iff_ge _ _).mpr h60_whole
            simp only [h60_whole, ↓reduceDIte, hw60, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rcases chananRule with ⟨app⟩
            cases app <;> cases dav <;> simp [renderChananOutcome, ScopedVerdict.floorRuling]
          · have hw60 : hasSixtyFold (pv + rv) dv = false := by
              cases h : hasSixtyFold (pv + rv) dv with
              | false => rfl
              | true => exact False.elim (h60_whole ((hasSixtyFold_iff_ge _ _).mp h))
            simp [h60_whole, hw60, renderChananOutcome, ScopedVerdict.floorRuling]

/-- Package a `ChananHitPieceDeriv` into a proof-carrying `CertifiedStep`. -/
def mkChananHitPieceCertifiedStep
    [ChananOnOtherIssurimRule] {sc : ChananDropScenario} {v : ScopedVerdict}
    (d : ChananHitPieceDeriv sc v) : CertifiedStep :=
  { verdict := v, findings := d.findings, derivation := d.toDerivationNode }

/-- Trace-guided `DisputeTree CertifiedStep` for SA & Rema YD 92:2–4 **hit-piece** evaluation.
Queries `disputeChananOnOtherIssurim` whenever `dropVol > 0`, `pieceVol < 60 * dropVol`,
`stirring = .stirredLaterOnly`, `dropKind = .otherTorahIssur`, AND
`hasSixtyFold (pieceVol + restOfPotVol) dropVol` — EVEN when `isDavukOrFullyOutOfGravy = false`! -/
def deriveChananHitPieceStepTree (sc : ChananDropScenario) : DisputeTree CertifiedStep :=
  if sc.dropVol == 0 || hasSixtyFold sc.pieceVol sc.dropVol then
    letI : ChananOnOtherIssurimRule := ⟨false⟩
    .leaf (mkChananHitPieceCertifiedStep (deriveChananHitPiece sc).2)
  else
    match sc.stirring with
    | .stirredOrCoveredInitially | .neverStirredOrCovered =>
      letI : ChananOnOtherIssurimRule := ⟨false⟩
      .leaf (mkChananHitPieceCertifiedStep (deriveChananHitPiece sc).2)
    | .stirredLaterOnly =>
      match sc.dropKind with
      | .milkOnMeat =>
        letI : ChananOnOtherIssurimRule := ⟨false⟩
        .leaf (mkChananHitPieceCertifiedStep (deriveChananHitPiece sc).2)
      | .otherTorahIssur =>
        if !hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol then
          letI : ChananOnOtherIssurimRule := ⟨false⟩
          .leaf (mkChananHitPieceCertifiedStep (deriveChananHitPiece sc).2)
        else do
          let applies ← DisputeTree.ask disputeChananOnOtherIssurim
          letI : ChananOnOtherIssurimRule := ⟨applies⟩
          pure (mkChananHitPieceCertifiedStep (deriveChananHitPiece sc).2)

/-- **Certified Trace-Equivalence Theorem (`Chanan` — Hit Piece):**
Evaluating `deriveChananHitPieceStepTree sc` under ANY valuation `v` agrees with
`evalChananHitPiece sc` on `floorRuling`! -/
theorem deriveChananHitPieceStepTree_eval_floorRuling
    (sc : ChananDropScenario) (v : String → Bool) :
    ((deriveChananHitPieceStepTree sc).eval v).verdict.floorRuling =
      (letI : ChananOnOtherIssurimRule := ⟨v disputeChananOnOtherIssurim.id⟩
       (evalChananHitPiece sc).floorRuling) := by
  unfold deriveChananHitPieceStepTree
  cases h0 : (sc.dropVol == 0)
  · cases hp : hasSixtyFold sc.pieceVol sc.dropVol
    · cases hs : sc.stirring
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_leaf,
                   mkChananHitPieceCertifiedStep]
        rw [@deriveChananHitPiece_eq_eval ⟨false⟩ sc]
        cases htot : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol <;>
          simp [evalChananHitPiece, evalChananHitPieceOutcome, Seif02.seif_92_2_hitPiecePreChanan,
                renderChananOutcome, h0, hp, hs, htot]
      · cases hk : sc.dropKind
        · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_leaf,
                     mkChananHitPieceCertifiedStep]
          rw [@deriveChananHitPiece_eq_eval ⟨false⟩ sc]
          simp [evalChananHitPiece, evalChananHitPieceOutcome, Seif02.seif_92_2_hitPiecePreChanan,
                Seif04.seif_92_4_hitPieceStirredLater, renderChananOutcome, h0, hp, hs, hk]
        · cases hw : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol
          · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                       DisputeTree.eval_leaf, mkChananHitPieceCertifiedStep]
            rw [@deriveChananHitPiece_eq_eval ⟨false⟩ sc]
            simp [evalChananHitPiece, evalChananHitPieceOutcome, Seif02.seif_92_2_hitPiecePreChanan,
                  Seif04.seif_92_4_hitPieceStirredLater, renderChananOutcome, h0, hp, hs, hk, hw]
          · simp only [Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                       Bind.bind, Pure.pure, DisputeTree.eval_bind, DisputeTree.eval_leaf,
                       mkChananHitPieceCertifiedStep]
            rw [DisputeTree.eval_ask]
            exact @deriveChananHitPiece_eq_eval ⟨v disputeChananOnOtherIssurim.id⟩ sc
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_leaf,
                   mkChananHitPieceCertifiedStep]
        rw [@deriveChananHitPiece_eq_eval ⟨false⟩ sc]
        simp [evalChananHitPiece, evalChananHitPieceOutcome, Seif02.seif_92_2_hitPiecePreChanan,
              renderChananOutcome, h0, hp, hs]
    · simp only [Bool.false_or, ↓reduceIte, DisputeTree.eval_leaf, mkChananHitPieceCertifiedStep]
      rw [@deriveChananHitPiece_eq_eval ⟨false⟩ sc]
      simp [evalChananHitPiece, evalChananHitPieceOutcome, Seif02.seif_92_2_hitPiecePreChanan,
            renderChananOutcome, h0, hp]
  · simp only [Bool.true_or, ↓reduceIte, DisputeTree.eval_leaf, mkChananHitPieceCertifiedStep]
    rw [@deriveChananHitPiece_eq_eval ⟨false⟩ sc]
    simp [evalChananHitPiece, evalChananHitPieceOutcome, Seif02.seif_92_2_hitPiecePreChanan,
          renderChananOutcome, h0]

/-- **4-Part `PsakReceipt` Entrypoint (*Chanan* Hit-Piece Evaluation, SA & Rema YD 92:2–4).** -/
def evalChananHitPieceReceipt (title : String) (sc : ChananDropScenario) : PsakReceipt :=
  composeCompoundReceipt
    title
    sc.toScenarioFacts
    [deriveChananHitPieceStepTree sc]
    chananCheckedDomains
    chananUncheckedDomains
    chananAssumedMetzius

end HalachaLib.YorehDeah.Siman92
