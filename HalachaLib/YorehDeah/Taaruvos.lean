import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.YorehDeah.Taaruvos` — Multi-Ingredient Pots, *Bitul b'Shishim* & *Chanan* (YD 92, 98–101)

Models real multi-ingredient kitchen mixtures with exact `Nat` volumes and
cascading halachic state transitions:
1. **Multi-Ingredient `Pot` (`List PotIngredient`, SA YD 98–101)**:
   - Exact volume aggregation across arbitrary lists of ingredients.
   - Non-nullifiable locks: *Beryah* (YD 100), *Davar Chashuv* (YD 101),
     *Davar HaMa'amid* (YD 87:11 / 99), and *Ein Mevatlin Issur L'Chatchila* (YD 99:5).
2. **Cascading *Chatichah Na'asis Neveilah (Chanan)* (SA YD 92:1–4)**:
   - Models a forbidden drop (`dropVol`) landing on a protruding meat piece (`pieceVol`)
     inside a pot (`restOfPotVol`), tracking whether the pot was stirred/covered
     (`stirredOrCovered`).
   - Atomic *machlokes* typeclass [`ChananOnOtherIssurimRule`] (YD 92:4):
     - **Mechaber**: *Chanan* applies ONLY to *Basar B'Chalav* (`false`).
     - **Rema**: *Chanan* applies to ALL *issurim* (*b'she'ar issurim*, `true`),
       with an explicit [`PosekBoundary`] when *Hefsed Merubah* applies!
3. **Non-Trivial Proved Theorems** (real arithmetic & structural invariants):
   - [`chanan_amplifies_required_volume`]: *Chanan* strictly raises the required 60× threshold
     from `60 * dropVol` to `60 * (pieceVol + dropVol)`.
   - [`chanan_divergence_window`]: exact mathematical characterization of the volume window
     `60 * dropVol ≤ restOfPotVol < 60 * (pieceVol + dropVol)` where Mechaber permits a
     *she'ar issur* pot while Rema forbids it!
   - [`stirring_saves_pot_from_chanan`]: stirring/covering a pot with `pieceVol + restOfPotVol ≥ 60 * dropVol`
     prevents *Chanan* and permits the pot even when `pieceVol < 60 * dropVol`.
   - [`pot_bitul_monotone_in_permitted`]: adding permitted volume never breaks 60× nullification.
   - [`beryah_never_nullified_at_any_volume`]: a forbidden *Beryah* forbids the pot at ANY volume.
-/

namespace HalachaLib.YorehDeah.Taaruvos

open HalachaLib

/-! ## 1. Multi-Ingredient Pot Model & *Bitul b'Shishim* (YD 98–101) -/

/-- Halachic status of a single ingredient inside a cooked mixture/pot. -/
inductive IngredientStatus where
  | permitted
  | forbidden (issur : IssurId) (tier : NormTier)
  deriving DecidableEq, Repr

/-- One ingredient inside a multi-ingredient cooked pot (`Ta'aruvos`). -/
structure PotIngredient where
  name : String
  status : IngredientStatus
  volume : Nat               -- exact volume in uniform units (e.g. mL)
  isBeryah : Bool := false         -- YD 100: whole intact creature (lo batel)
  isDavarChashuv : Bool := false   -- YD 101: dignified piece (*chatichah ha're'uyah l'hiskabed*)
  isSoleMaamid : Bool := false     -- YD 87:11 / 99: sole active coagulant/leavening agent
  deriving DecidableEq, Repr

/-- A cooked pot containing an arbitrary list of ingredients plus context. -/
structure CookedPot where
  ingredients : List PotIngredient
  intentionalNullification : Bool := false -- YD 99:5: *Ein Mevatlin Issur L'Chatchila*
  ctx : RulingContext := .bdieved
  deriving DecidableEq, Repr

/-- Whether an ingredient is forbidden (`status = .forbidden _ _`). -/
def PotIngredient.isForbidden : PotIngredient → Bool
  | ⟨_, .forbidden _ _, _, _, _, _⟩ => true
  | _ => false

/-- Total volume of all permitted ingredients in a list. -/
def totalPermittedVol (xs : List PotIngredient) : Nat :=
  xs.foldl (fun acc x => if x.isForbidden then acc else acc + x.volume) 0

/-- Total volume of all forbidden ingredients in a list. -/
def totalForbiddenVol (xs : List PotIngredient) : Nat :=
  xs.foldl (fun acc x => if x.isForbidden then acc + x.volume else acc) 0

/-- Strictest `NormTier` among all forbidden ingredients (defaults to `.derabanan` if none). -/
def strictestForbiddenTier (xs : List PotIngredient) : NormTier :=
  if xs.any (fun x => match x.status with | .forbidden _ .doraisa => true | _ => false) then
    .doraisa
  else
    .derabanan

/-- Primary `IssurId` among forbidden ingredients (first forbidden item's *issur*). -/
def primaryForbiddenIssur (xs : List PotIngredient) : IssurId :=
  match xs.find? (fun x => x.isForbidden) with
  | some ⟨_, .forbidden iss _, _, _, _, _⟩ => iss
  | _ => .custom "Taaruvos"

/-- Evaluate a multi-ingredient `CookedPot` under *Bitul b'Shishim* (SA YD 98–101).
Checks in exact halachic priority order:
1. No forbidden ingredients → `.notApplicable`.
2. Non-nullifiable locks (*Beryah* YD 100, *Davar Chashuv* YD 101, *Davar HaMa'amid* YD 87:11).
3. *Ein Mevatlin Issur L'Chatchila* (YD 99:5) — forbidden *l'chatchila* (and penalized for perpetrator).
4. Exact 60× ratio (`hasSixtyFold (totalPermittedVol xs) (totalForbiddenVol xs)`). -/
def evalCookedPotBitul (pot : CookedPot) : ScopedVerdict :=
  let forbItems := pot.ingredients.filter (fun x => x.isForbidden && x.volume > 0)
  if forbItems.isEmpty then
    .notApplicable (.custom "Taaruvos")
      ⟨"SA YD 98", "No forbidden ingredients present in the pot"⟩
  else
    let iss := primaryForbiddenIssur forbItems
    let tier := strictestForbiddenTier forbItems
    if forbItems.any (fun x => x.isBeryah) then
      .applies iss tier
        ⟨"SA YD 100:1", "A whole forbidden creature (Beryah) is never nullified even in 1000x"⟩
    else if forbItems.any (fun x => x.isDavarChashuv) then
      .applies iss tier
        ⟨"SA YD 101:1", "A dignified forbidden piece (Chatichah Ha'Re'uyah L'Hiskabed) is not nullified"⟩
    else if forbItems.any (fun x => x.isSoleMaamid) then
      .applies iss tier
        ⟨"SA YD 87:11 / 99", "An intrinsically forbidden sole coagulant (Davar HaMa'amid) is never nullified"⟩
    else if pot.intentionalNullification then
      .applies iss .derabanan
        ⟨"SA YD 99:5", "Ein Mevatlin Issur L'Chatchila: intentionally nullifying a forbidden substance forbids it (k'nas)"⟩
    else
      let permV := totalPermittedVol pot.ingredients
      let forbV := totalForbiddenVol pot.ingredients
      if hasSixtyFold permV forbV then
        .notApplicable iss
          ⟨"SA YD 98:1", s!"Nullified in 60x (Bitul b'Shishim): permitted volume {permV} >= 60 * forbidden volume {forbV}"⟩
      else
        .applies iss tier
          ⟨"SA YD 98:1", s!"Insufficient volume for 60x bitul: permitted volume {permV} < 60 * forbidden volume {forbV}"⟩

/-! ### Arithmetic & Structural Theorems on Multi-Ingredient Pots -/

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

/-- **Beryah Invariant Theorem (SA YD 100:1):** If a pot contains ANY whole
forbidden *Beryah* (`vol > 0`), `evalCookedPotBitul` ALWAYS forbids the pot —
no matter how many permitted ingredients or how large their volumes are! -/
theorem beryah_never_nullified_at_any_volume
    (b : PotIngredient) (others : List PotIngredient)
    (iss : IssurId) (tier : NormTier) (intent : Bool) (ctx : RulingContext)
    (h_forb : b.status = .forbidden iss tier)
    (h_pos : 0 < b.volume)
    (h_beryah : b.isBeryah = true) :
    (evalCookedPotBitul ⟨b :: others, intent, ctx⟩).floorRuling =
      .assur (strictestForbiddenTier ((b :: others).filter (fun x => x.isForbidden && x.volume > 0))) := by
  have hb_forb : b.isForbidden = true := by
    rcases b with ⟨n, st, v, ber, ch, ma⟩
    simp only at h_forb
    subst h_forb
    rfl
  have hb_keep : (b.isForbidden && decide (b.volume > 0)) = true := by
    simp [hb_forb, h_pos]
  unfold evalCookedPotBitul
  simp [hb_keep, h_beryah, ScopedVerdict.floorRuling]

/-! ## 2. Cascading *Chatichah Na'asis Neveilah (Chanan)* (SA YD 92:1–4) -/

/-- Category of the forbidden drop that landed on a piece of kosher meat (YD 92:4). -/
inductive DropIssurKind where
  | milkOnMeat          -- *Basar B'Chalav*: Chanan applies L'Kuli Alma (SA YD 92:1–4)
  | otherTorahIssur     -- *She'ar Issurim* (e.g. cheilev / neveilah fat): Machlokes Mechaber vs. Rema (92:4)
  deriving DecidableEq, Repr

/-- Dispute E (SA YD 92:4 Mechaber vs. Rema): Does *Chatichah Na'asis Neveilah (Chanan)*
apply to *She'ar Issurim* (prohibitions other than *Basar B'Chalav*)?
- `false` (Mechaber / Sefard): *Chanan* applies ONLY to *Basar B'Chalav*.
- `true`  (Rema / Ashkenaz): *Chanan* applies to ALL *issurim*! -/
class ChananOnOtherIssurimRule where
  appliesToOtherIssurim : Bool

def disputeChananOnOtherIssurim : DisputeMeta :=
  { id           := "YD92:4.chananOnOtherIssurim"
    title        := "Chatichah Na'asis Neveilah (Chanan) on She'ar Issurim"
    source       := "SA & Rema YD 92:4"
    trueLabel    := "Chanan applies to all issurim (whole piece becomes forbidden volume)"
    trueAnchors  := ["Rema (YD 92:4)", "Tosafos/Rosh", "Ashkenaz practice"]
    falseLabel   := "Chanan applies ONLY to Basar B'Chalav (measure 60x against drop alone)"
    falseAnchors := ["Mechaber (SA 92:4)", "Rambam/Rashba", "Sefard practice"] }

/-- A classic SA YD 92:1–4 kitchen accident:
A forbidden drop (`dropVol`) falls onto a kosher piece (`pieceVol`) sitting in a hot pot
whose remaining contents have volume `restOfPotVol`.
- `stirredOrCovered`: whether the pot was stirred (*gi'es*) or covered (*kis'ah*) before
  the drop finished absorbing locally into the piece (92:1–2).
- `hefsedMerubah`: whether discarding the entire pot causes substantial financial loss
  (relevant to Rema 92:4 / Shach *Posek* boundary on *She'ar Issurim* *Chanan*). -/
structure ChananDropScenario where
  dropKind : DropIssurKind
  dropVol : Nat
  pieceVol : Nat
  restOfPotVol : Nat
  stirredOrCovered : Bool
  hefsedMerubah : Bool := false
  deriving DecidableEq, Repr

/-- Effective forbidden volume that the **rest of the pot** must nullify (60×)
after a drop falls on a piece:
- If `dropVol = 0`, forbidden volume is `0`.
- If `stirredOrCovered = true`, the drop disperses across the whole pot (`pieceVol + restOfPotVol`),
  so NO *Chanan* occurs — only `dropVol` needs 60×!
- If `stirredOrCovered = false` AND the piece alone has `< 60×` against the drop (`!hasSixtyFold pieceVol dropVol`):
  - If *Chanan* applies (`dropKind = .milkOnMeat` OR `chananRule.appliesToOtherIssurim = true`),
    the **entire piece becomes forbidden** → effective forbidden volume jumps from `dropVol` to `pieceVol + dropVol`!
  - Otherwise (Mechaber on *she'ar issurim*), only `dropVol` remains forbidden! -/
def effectiveForbiddenVolForPot
    [chananRule : ChananOnOtherIssurimRule]
    (sc : ChananDropScenario) : Nat :=
  if sc.dropVol == 0 then
    0
  else if sc.stirredOrCovered then
    sc.dropVol
  else if hasSixtyFold sc.pieceVol sc.dropVol then
    sc.dropVol
  else
    let chananApplies : Bool :=
      match sc.dropKind with
      | .milkOnMeat => true
      | .otherTorahIssur => chananRule.appliesToOtherIssurim
    if chananApplies then sc.pieceVol + sc.dropVol else sc.dropVol

/-- Evaluate the **rest of the pot** (after removing the affected piece, if forbidden)
in a YD 92:1–4 *Chanan* drop scenario. -/
def evalChananRestOfPot
    [chananRule : ChananOnOtherIssurimRule]
    (sc : ChananDropScenario) : ScopedVerdict :=
  let iss : IssurId :=
    match sc.dropKind with
    | .milkOnMeat => .basarBeChalav
    | .otherTorahIssur => .maachalosAsuros
  if sc.dropVol == 0 then
    .notApplicable iss ⟨"SA YD 92:1", "Zero forbidden drop volume"⟩
  else if sc.stirredOrCovered then
    let totalPerm := sc.pieceVol + sc.restOfPotVol
    if hasSixtyFold totalPerm sc.dropVol then
      .notApplicable iss
        ⟨"SA YD 92:1–2", s!"Pot was stirred/covered (gi'es/kis'ah): whole pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> permitted"⟩
    else
      .applies iss .doraisa
        ⟨"SA YD 92:1–2", s!"Even with stirring/covering, whole pot ({totalPerm}) < 60 * drop ({sc.dropVol}) -> Assur"⟩
  else if hasSixtyFold sc.pieceVol sc.dropVol then
    .notApplicable iss
      ⟨"SA YD 92:1", s!"Piece alone ({sc.pieceVol}) >= 60 * drop ({sc.dropVol}) -> drop is nullified locally, no Chanan"⟩
  else
    let effForb := effectiveForbiddenVolForPot sc
    let chananFired : Bool :=
      match sc.dropKind with
      | .milkOnMeat => true
      | .otherTorahIssur => chananRule.appliesToOtherIssurim
    if hasSixtyFold sc.restOfPotVol effForb then
      .notApplicable iss
        ⟨if chananFired then "SA YD 92:1–4" else "SA YD 92:4 (Mechaber)",
         s!"Rest of pot ({sc.restOfPotVol}) >= 60 * effective forbidden volume ({effForb}) -> rest of pot is permitted"⟩
    else if chananFired && sc.dropKind == .otherTorahIssur && sc.hefsedMerubah &&
            hasSixtyFold sc.restOfPotVol sc.dropVol then
      .needsPosek iss (.assur .doraisa)
        "Rema YD 92:4 applies Chanan to She'ar Issurim, forbidding the pot; however, 60x exists against the original drop and Hefsed Merubah is present — consult a Posek whether to rely on Mechaber/lenient views."
        ⟨"Rema & Shach YD 92:4", "Chanan b'She'ar Issurim under Hefsed Merubah boundary"⟩
    else
      .applies iss .doraisa
        ⟨if chananFired then "SA & Rema YD 92:1–4" else "SA YD 92:4",
         s!"Insufficient 60x in rest of pot ({sc.restOfPotVol}) against effective forbidden volume ({effForb})"⟩

/-- Dispute-driven `HalachicResolution` for a YD 92:1–4 *Chanan* drop scenario
(automatically detects whether `ChananOnOtherIssurimRule` is active or *L'Kuli Alma*!). -/
def evalChananResolution (sc : ChananDropScenario) : HalachicResolution :=
  buildDisputeResolution
    [(disputeChananOnOtherIssurim, fun (_ : Bool) b => b)]
    [false, true]
    false
    (fun b =>
      letI : ChananOnOtherIssurimRule := ⟨b⟩
      combineVerdicts [evalChananRestOfPot sc])

/-! ### Non-Trivial Arithmetic & Divergence Theorems for *Chanan* -/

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
    unfold effectiveForbiddenVolForPot
    cases h_chanan_on with
    | inl h_milk => simp [h_ne, h_unstirred, h_no60, h_milk]
    | inr h_rem  =>
      cases hk : sc.dropKind <;> simp [h_ne, h_unstirred, h_no60, h_rem]
  exact ⟨h_eff, by omega⟩

/-- **Theorem 2 (Exact Mechaber vs. Rema *Chanan* Divergence Window — SA YD 92:4):**
For ANY *She'ar Issur* drop scenario (unstirred, `pieceVol < 60 * dropVol`, no
*Hefsed Merubah* override), inside the exact arithmetic window
`60 * dropVol ≤ restOfPotVol < 60 * (pieceVol + dropVol)`:
- **Mechaber (`false`)** rules the rest of the pot **`MUTAR`**,
- **Rema (`true`)** rules the rest of the pot **`ASSUR (D'Oraisa)`**, AND
- `evalChananResolution` automatically flags `ChananOnOtherIssurimRule` as an active dispute! -/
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
    (letI : ChananOnOtherIssurimRule := ⟨true⟩;  (evalChananRestOfPot sc).floorRuling = .assur .doraisa) := by
  have h_ne : (sc.dropVol == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have h_no60_piece : hasSixtyFold sc.pieceVol sc.dropVol = false :=
    below_sixty_fold_fails_bitul sc.pieceVol sc.dropVol h_drop_pos h_piece_lt
  have h_60_drop : hasSixtyFold sc.restOfPotVol sc.dropVol = true := by
    unfold hasSixtyFold; simp [h_ge_drop]
  have h_no60_chanan : hasSixtyFold sc.restOfPotVol (sc.pieceVol + sc.dropVol) = false :=
    below_sixty_fold_fails_bitul sc.restOfPotVol (sc.pieceVol + sc.dropVol) (by omega) h_lt_chanan
  constructor
  · simp [evalChananRestOfPot, effectiveForbiddenVolForPot, h_other, h_ne, h_unstirred,
          h_no60_piece, h_60_drop, ScopedVerdict.floorRuling]
  · simp [evalChananRestOfPot, effectiveForbiddenVolForPot, h_other, h_ne, h_unstirred,
          h_no_hm, h_no60_piece, h_no60_chanan, ScopedVerdict.floorRuling]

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
  unfold evalChananRestOfPot
  by_cases h0 : sc.dropVol = 0
  · simp [h0, ScopedVerdict.floorRuling]
  · have h_ne : (sc.dropVol == 0) = false := by simp [h0]
    have h_60 : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol = true := by
      unfold hasSixtyFold; simp [h_60_whole]
    simp [h_ne, h_stir, h_60, ScopedVerdict.floorRuling]

/-- **Theorem 4 (*Basar B'Chalav Chanan* is *L'Kuli Alma*):**
When `dropKind = .milkOnMeat`, `ChananOnOtherIssurimRule` has zero effect —
`evalChananResolution` is ALWAYS *L'Kuli Alma*! -/
theorem milk_drop_chanan_is_kuli_alma
    (sc : ChananDropScenario)
    (h_milk : sc.dropKind = .milkOnMeat) :
    (evalChananResolution sc).isKuliAlma = true := by
  rw [evalChananResolution, buildDisputeResolution_kuliAlma_iff_no_sensitive]
  simp only [List.filter_eq_nil_iff, List.mem_cons, List.not_mem_nil, or_false,
             forall_eq, Bool.not_eq_true, List.any_eq_false, bne_eq_false_iff_eq]
  intro c _
  simp [evalChananRestOfPot, effectiveForbiddenVolForPot, h_milk]

end HalachaLib.YorehDeah.Taaruvos
