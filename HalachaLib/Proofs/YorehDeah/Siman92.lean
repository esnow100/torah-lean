import HalachaLib.Spec.YorehDeah.Siman92
import HalachaLib.Text.YorehDeah.Siman92

/-!
# `HalachaLib.Proofs.YorehDeah.Siman92` — Derivations, Soundness Proofs & Receipts (YD 92:1–4)

All proof machinery, constructive `Type`-valued derivations (`ChananDeriv`), strong soundness
theorems (`deriveChanan_eq_eval`, `deriveChananStepTree_eval_floorRuling`), arithmetic and
divergence-window invariants, trace-equivalence proofs, *L'Kuli Alma* universality proofs, and
4-part `PsakReceipt` entrypoint for *Chatichah Na'asis Neveilah (Chanan)* (SA & Rema YD 92:1–4).

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman92` and `HalachaLib.Text.YorehDeah.Siman92`
via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman92

open HalachaLib

/-! ## 1. Trace Equivalence, *L'Kuli Alma* & Arithmetic Theorems (SA & Rema YD 92:1–4) -/

/-- **Exact Trace Equivalence Theorem (`Siman92`):**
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
        · simp [evalChananRestOfPot, Seif01_04.evalRestOfPot, Seif01_04.evalRestOfPotOutcome,
                Seif01_04.effectiveForbiddenVol, Seif01_04.chananAppliesForKind,
                h0, hs, hp, hk]
        · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure,
                     DisputeTree.eval_bind, DisputeTree.eval_leaf]
          rw [DisputeTree.eval_ask]
      · simp [evalChananRestOfPot, Seif01_04.evalRestOfPot, Seif01_04.evalRestOfPotOutcome, h0, hs, hp]
    · cases h60 : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol <;>
        simp [evalChananRestOfPot, Seif01_04.evalRestOfPot, Seif01_04.evalRestOfPotOutcome, h0, hs, h60]
  · simp [evalChananRestOfPot, Seif01_04.evalRestOfPot, Seif01_04.evalRestOfPotOutcome, h0]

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
    unfold effectiveForbiddenVolForPot Seif01_04.effectiveForbiddenVol
    cases h_chanan_on with
    | inl h_milk =>
      simp [h_ne, h_unstirred, h_no60, h_milk, Seif01_04.chananAppliesForKind]
    | inr h_rem =>
      cases hk : sc.dropKind <;>
        simp [h_ne, h_unstirred, h_no60, h_rem, Seif01_04.chananAppliesForKind]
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
  · simp [evalChananRestOfPot, Seif01_04.evalRestOfPot, Seif01_04.evalRestOfPotOutcome,
          Seif01_04.chananAppliesForKind, h_other, h_ne, h_unstirred,
          h_no60_piece, h_60_whole, ScopedVerdict.floorRuling]
  · simp [evalChananRestOfPot, Seif01_04.evalRestOfPot, Seif01_04.evalRestOfPotOutcome,
          Seif01_04.effectiveForbiddenVol,
          Seif01_04.chananAppliesForKind, h_other, h_ne, h_unstirred,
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
  unfold evalChananRestOfPot Seif01_04.evalRestOfPot Seif01_04.evalRestOfPotOutcome
  by_cases h0 : sc.dropVol = 0
  · simp [h0, ScopedVerdict.floorRuling]
  · have h_ne : (sc.dropVol == 0) = false := by simp [h0]
    cases hs : sc.stirredOrCovered
    · cases hp : hasSixtyFold sc.pieceVol sc.dropVol
      · cases hr : chananRule.appliesToOtherIssurim
        · simp [Seif01_04.chananAppliesForKind,
                h_other, h_ne, hr, h_60_whole, ScopedVerdict.floorRuling]
        · cases hc : hasSixtyFold sc.restOfPotVol (sc.pieceVol + sc.dropVol)
          · cases sc.hefsedMerubah <;>
              simp [Seif01_04.effectiveForbiddenVol, Seif01_04.chananAppliesForKind,
                    h_other, h_ne, hs, hp, hr, h_60_rest, hc, ScopedVerdict.floorRuling]
          · simp [Seif01_04.effectiveForbiddenVol, Seif01_04.chananAppliesForKind,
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
  simp [evalChananHitPiece, Seif01_04.evalHitPiece, Seif01_04.evalHitPieceOutcome,
        h_ne, h_unstirred, h_no60, ScopedVerdict.floorRuling]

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
  unfold evalChananRestOfPot Seif01_04.evalRestOfPot Seif01_04.evalRestOfPotOutcome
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

/-! ## 2. Constructive `Type`-Valued Derivation (`ChananDeriv`), Soundness & Receipt -/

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
        Seif01_04.hefsedMerubahQuestion anchorYD92_4_hefsed_merubah.toCitation)

def ChananDeriv.findings
    [ChananOnOtherIssurimRule] {sc : ChananDropScenario} {v : ScopedVerdict} :
    ChananDeriv sc v → List IssurFinding
  | .zero_drop _ => []
  | .stirred_covered_bitul_ok _ _ _ => []
  | .stirred_covered_below_60 _ _ _ =>
    let iss := sc.dropKind.issurId
    [⟨iss, issurSeverityForPot iss .doraisa, anchorYD92_1_2_stirred_covered_below60⟩]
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
  unfold deriveChananDrop evalChananDrop evalChananRestOfPot Seif01_04.evalRestOfPot Seif01_04.evalRestOfPotOutcome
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
        have heff_eq : Seif01_04.effectiveForbiddenVol ⟨dk, dv, pv, rv, false, hm⟩ =
            if Seif01_04.chananAppliesForKind dk then pv + dv else dv := by
          unfold Seif01_04.effectiveForbiddenVol
          simp [h_ne, hp60]
        cases dk with
        | milkOnMeat =>
          simp only [Seif01_04.chananAppliesForKind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [heff_eq]
          simp only [Seif01_04.chananAppliesForKind, ↓reduceIte]
          by_cases h60 : rv ≥ 60 * (pv + dv)
          · have hr60 : hasSixtyFold rv (pv + dv) = true := (hasSixtyFold_iff_ge _ _).mpr h60
            simp [h60, hr60, ScopedVerdict.floorRuling, isNeedsPosek]
          · have hr60 : hasSixtyFold rv (pv + dv) = false := by
              cases h : hasSixtyFold rv (pv + dv) with
              | false => rfl
              | true => exact False.elim (h60 ((hasSixtyFold_iff_ge _ _).mp h))
            simp [h60, hr60, ScopedVerdict.floorRuling, isNeedsPosek]
        | otherTorahIssur =>
          simp only [Seif01_04.chananAppliesForKind]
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
              simp only [Seif01_04.chananAppliesForKind, ↓reduceIte]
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
                  simp only [h60_eff, ↓reduceDIte, he60, Bool.false_eq_true, ↓reduceIte, hd60]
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
              simp [Seif01_04.chananAppliesForKind, hd60, he60, ScopedVerdict.floorRuling, isNeedsPosek]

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
          simp [evalChananDrop, evalChananRestOfPot, Seif01_04.evalRestOfPot,
                Seif01_04.evalRestOfPotOutcome,
                Seif01_04.effectiveForbiddenVol, Seif01_04.chananAppliesForKind,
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
              simp [evalChananDrop, evalChananRestOfPot, Seif01_04.evalRestOfPot,
                    Seif01_04.evalRestOfPotOutcome,
                    Seif01_04.effectiveForbiddenVol, Seif01_04.chananAppliesForKind,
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
        simp [evalChananDrop, evalChananRestOfPot, Seif01_04.evalRestOfPot,
              Seif01_04.evalRestOfPotOutcome, h0, hs, hp]
    · simp only [Bool.false_or, Bool.true_or, ↓reduceIte, DisputeTree.eval_leaf,
                 mkChananCertifiedStep]
      have hfalse := @deriveChanan_eq_eval ⟨false⟩ sc
      rw [hfalse.1, hfalse.2]
      cases h60 : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol <;>
        simp [evalChananDrop, evalChananRestOfPot, Seif01_04.evalRestOfPot,
              Seif01_04.evalRestOfPotOutcome, h0, hs, h60]
  · simp only [Bool.true_or, ↓reduceIte, DisputeTree.eval_leaf, mkChananCertifiedStep]
    have hfalse := @deriveChanan_eq_eval ⟨false⟩ sc
    rw [hfalse.1, hfalse.2]
    simp [evalChananDrop, evalChananRestOfPot, Seif01_04.evalRestOfPot,
          Seif01_04.evalRestOfPotOutcome, h0]

/-- **4-Part `PsakReceipt` Entrypoint (*Chanan* Drop Scenario, SA & Rema YD 92:1–4).** -/
def evalChananReceipt (title : String) (sc : ChananDropScenario) : PsakReceipt :=
  composeCompoundReceipt
    title
    sc.toScenarioFacts
    [deriveChananStepTree sc]
    chananCheckedDomains
    chananUncheckedDomains
    chananAssumedMetzius

end HalachaLib.YorehDeah.Siman92
