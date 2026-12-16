import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.YorehDeah.Taaruvos` — Multi-Ingredient Pots, *Bitul b'Shishim* & *Chanan* (YD 92, 98–101)

Structured **1 se'if = 1 Lean function** with verbatim Hebrew *Shulchan Aruch* & *Rema*
text directly above every se'if:
- [`seif_100_1_beryah`] — SA & Rema YD 100:1 (*Beryah* never nullified—even at `volume = 0`!)
- [`seif_101_1_davarChashuv`] — SA & Rema YD 101:1 (*Chatichah Ha'Re'uyah L'Hiskabed*)
- [`seif_87_11_soleMaamidInPot`] — SA & Rema YD 87:11 (*Davar HaMa'amid Lo Batel*)
- [`seif_98_1_and_9_bitulPerIssur`] — SA YD 98:1 & 98:9 (distinct *issurim* join *heter* to nullify
  each other; normative tier comes strictly from the *issur* tier that actually failed 60×!)
- [`seif_99_5_einMevatlin`] — SA YD 99:5 (*Ein Mevatlin Issur L'Chatchila*, *b'shogeg mutar*,
  and *b'meizid* forbidden only to nullifier/beneficiary — *ולשאר כל אדם מותר*)
- [`seif_92_2_dropOnPiece`] & [`seif_92_4_chanan`] — SA & Rema YD 92:1–4 (*Chanan* across all
  3 stirring states: stirred initially, stirred later only, and Rema 92:2's never stirred at all;
  Mechaber 92:4 *חוזרת להיות מותרת*; Rema 92:4 *דבוק / חוץ לרוטב* & *Hefsed Merubah*).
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
  volume : Nat                     -- exact volume in uniform units (e.g. mL)
  isBeryah : Bool := false         -- YD 100:1: whole intact creature (lo batel, even at volume 0!)
  isDavarChashuv : Bool := false   -- YD 101:1: dignified piece (*chatichah ha're'uyah l'hiskabed*)
  isSoleMaamid : Bool := false     -- YD 87:11 / 99: sole active coagulant/leavening agent
  deriving DecidableEq, Repr

/-- Exact halachic circumstance of the pot query (SA YD 99:5):
Separates *proactively nullifying* an issur (`deliberateMixLchatchila`) from
*eating an already-mixed pot* (accidental vs. after deliberate *bitul* for the
nullifier vs. for everyone else — *"ולשאר כל אדם מותר"*). -/
inductive PotQueryKind where
  | eatAccidentalMixture
      -- Drop fell accidentally (or *b'shogeg*): 60× permits eating even *l'chatchila*!
  | deliberateMixLchatchila
      -- Asking *l'chatchila* to deliberately mix/add *heter* to nullify an *issur* (SA 99:5: forbidden).
  | eatAfterDeliberateBitul (isNullifierOrBeneficiary : Bool)
      -- *B'dieved* after deliberate (*b'meizid*) nullification (SA 99:5):
      -- `true`  → forbidden *D'Rabbanan* (*k'nas*) to nullifier or beneficiary.
      -- `false` → permitted (*"ולשאר כל אדם מותר"*).
  deriving DecidableEq, Repr

/-- A cooked pot containing an arbitrary list of ingredients plus query circumstance. -/
structure CookedPot where
  ingredients : List PotIngredient
  queryKind : PotQueryKind := .eatAccidentalMixture
  deriving DecidableEq, Repr

/-- Whether an ingredient is forbidden (`status = .forbidden _ _`). -/
def PotIngredient.isForbidden : PotIngredient → Bool
  | ⟨_, .forbidden _ _, _, _, _, _⟩ => true
  | _ => false

/-- Total volume of ALL ingredients in a pot (permitted + all forbidden). -/
def totalPotVol (xs : List PotIngredient) : Nat :=
  xs.foldl (fun acc x => acc + x.volume) 0

/-- Total volume of all permitted ingredients in a list. -/
def totalPermittedVol (xs : List PotIngredient) : Nat :=
  xs.foldl (fun acc x => if x.isForbidden then acc else acc + x.volume) 0

/-- Total volume of all forbidden ingredients in a list. -/
def totalForbiddenVol (xs : List PotIngredient) : Nat :=
  xs.foldl (fun acc x => if x.isForbidden then acc + x.volume else acc) 0

/-- Total volume of forbidden ingredients belonging to a specific `IssurId`. -/
def totalVolForIssur (xs : List PotIngredient) (iss : IssurId) : Nat :=
  xs.foldl (fun acc x =>
    match x.status with
    | .forbidden i _ => if i == iss then acc + x.volume else acc
    | .permitted     => acc) 0

/-- Total volume of `.doraisa` forbidden ingredients belonging to a specific `IssurId`. -/
def doraisaVolForIssur (xs : List PotIngredient) (iss : IssurId) : Nat :=
  xs.foldl (fun acc x =>
    match x.status with
    | .forbidden i .doraisa => if i == iss then acc + x.volume else acc
    | _                     => acc) 0

/-- Distinct `IssurId`s among active positive-volume forbidden ingredients. -/
def distinctActiveIssurIds (xs : List PotIngredient) : List IssurId :=
  (xs.filterMap fun x =>
    match x.status with
    | .forbidden i _ => if x.volume > 0 then some i else none
    | .permitted     => none).eraseDups

/-- Strictest `NormTier` among a non-empty list of forbidden items (defaults to `.derabanan`). -/
def strictestForbiddenTier (xs : List PotIngredient) : NormTier :=
  if xs.any (fun x => match x.status with | .forbidden _ .doraisa => true | _ => false) then
    .doraisa
  else
    .derabanan

/-- Primary `IssurId` among forbidden items (prefers `.doraisa` item if present). -/
def primaryForbiddenIssur (xs : List PotIngredient) : IssurId :=
  match xs.find? (fun x => match x.status with | .forbidden _ .doraisa => true | _ => false) with
  | some ⟨_, .forbidden iss _, _, _, _, _⟩ => iss
  | _ =>
    match xs.find? (fun x => x.isForbidden) with
    | some ⟨_, .forbidden iss _, _, _, _, _⟩ => iss
    | _ => .custom "Taaruvos"

/-! ### Per-Se'if Pot Evaluators (YD 100:1, 101:1, 87:11, 98:1 & 98:9, 99:5) -/

/-- **SA & Rema YD 100:1 — *Beryah* (Whole Forbidden Creature Never Nullified):**
> שולחן ערוך יורה דעה ק:א:
> "בריה דהיינו כגון נמלה או עוף טמא וגיד הנשה ואבר מן החי וביצה שיש בה אפרוח וכיוצא בהם אפילו באלף לא בטלה ואין לו דין בריה אלא אם כן הוא דבר שהיה בו חיות... וכן צריך שיהיה שלם:"
> שולחן ערוך יורה דעה ק:ג:
> "קדרה של מרק שנפל שם בריה ונאבדה אסור הכל:"

Crucially, does **NOT** filter out `volume = 0`! A tiny whole creature (e.g., ant/gnat
rounded down to `0` mL) is STILL a *Beryah* and forbids the entire pot at any volume. -/
def seif_100_1_beryah (xs : List PotIngredient) : Option ScopedVerdict :=
  let beryos := xs.filter (fun x => x.isForbidden && x.isBeryah)
  if beryos.isEmpty then none
  else
    some (.applies (primaryForbiddenIssur beryos) (strictestForbiddenTier beryos)
      ⟨"SA YD 100:1 & 100:3",
       "A whole forbidden creature (Beryah) is never nullified even in 1000x (regardless of size/volume)"⟩)

/-- **SA & Rema YD 101:1 — *Chatichah Ha'Re'uyah L'Hiskabed* (Dignified Piece):**
> שולחן ערוך יורה דעה קא:א:
> "חתיכה הראויה להתכבד דינה כבריה דאפילו באלף לא בטלה ואפילו אם היא אסורה בהנאה כיון שאם תתבטל היתה מותרת וראויה להתכבד:"
> הגה (רמ"א):
> "ואפילו אינה אסורה רק מדרבנן אינה בטילה (ב"י בשם הרמב"ם):"
-/
def seif_101_1_davarChashuv (xs : List PotIngredient) : Option ScopedVerdict :=
  let chashuv := xs.filter (fun x => x.isForbidden && x.isDavarChashuv)
  if chashuv.isEmpty then none
  else
    some (.applies (primaryForbiddenIssur chashuv) (strictestForbiddenTier chashuv)
      ⟨"SA & Rema YD 101:1",
       "A dignified forbidden piece (Chatichah Ha'Re'uyah L'Hiskabed) is never nullified"⟩)

/-- **SA & Rema YD 87:11 — *Davar HaMa'amid Lo Batel* (Sole Active Coagulant):**
> שולחן ערוך יורה דעה פז:יא:
> "אבל המעמיד בעור קיבת נבילה וטריפה ובהמה טמאה אוסר בכל שהוא:"
> הגה (רמ"א):
> "משום דדבר האסור בעצמו ומעמיד אפילו באלף לא בטיל (כ"כ ב"י לדעת הרשב"א ור"ן):"
-/
def seif_87_11_soleMaamidInPot (xs : List PotIngredient) : Option ScopedVerdict :=
  let maamids := xs.filter (fun x => x.isForbidden && x.isSoleMaamid && x.volume > 0)
  if maamids.isEmpty then none
  else
    some (.applies (primaryForbiddenIssur maamids) (strictestForbiddenTier maamids)
      ⟨"SA & Rema YD 87:11",
       "An intrinsically forbidden sole coagulant (Davar HaMa'amid) is never nullified"⟩)

/-- **SA YD 98:1 & SA YD 98:9 — Per-*Issur* 60× *Bitul* (Distinct *Issurim* Join *Heter*):**
> שולחן ערוך יורה דעה צח:א:
> "...משערינן בס' ... (ואין נוהגים עכשיו לסמוך אגוי ומשערינן הכל בס'):"
> שולחן ערוך יורה דעה צח:ט:
> "קדירה שיש בה נ"ט זיתים היתר ונפלו בה שני זיתים אחד של דם ואחד של חלב כל אחד מצטרף עם הנ"ט של היתר לבטל חבירו:"
> ש"ך ס"ק לג: "דסברא הוא דכל איסור בטל כשאינו יכול ליתן טעם בהיתר וטעם דם וחלב אינו שוה הרי נתבטל טעם החלב בס' וטעם הדם בס' דמה לי איסור המבטל איסור ומה לי היתר המבטל איסור..."

For each distinct `IssurId` (`iss`):
1. `otherVol = totalPotVol - totalVolForIssur iss` (all *heter* PLUS all other distinct *issurim* per SA 98:9!).
2. Checks `.doraisa` portion of `iss` first: if `doraisaVol > 0` and `otherVol < 60 * doraisaVol` → `.applies iss .doraisa`.
3. Otherwise checks total volume of `iss`: if `otherVol < 60 * issVol` → `.applies iss .derabanan`
   (a nullified *D'Oraisa* item NEVER upgrades a *D'Rabbanan* failure to *D'Oraisa*!).
4. Otherwise `iss` is nullified in 60×! -/
def seif_98_1_and_9_evalSingleIssur (xs : List PotIngredient) (iss : IssurId) : ScopedVerdict :=
  let totalV := totalPotVol xs
  let issV := totalVolForIssur xs iss
  let dorV := doraisaVolForIssur xs iss
  let otherV := totalV - issV
  if dorV > 0 && !hasSixtyFold otherV dorV then
    .applies iss .doraisa
      ⟨"SA YD 98:1 & 98:9",
       s!"Insufficient 60x for D'Oraisa volume ({dorV}) against non-same-issur volume ({otherV})"⟩
  else if !hasSixtyFold otherV issV then
    .applies iss .derabanan
      ⟨"SA YD 98:1 & 98:9",
       s!"Insufficient 60x for D'Rabbanan/remaining issur volume ({issV}) against non-same-issur volume ({otherV})"⟩
  else
    .notApplicable iss
      ⟨"SA YD 98:1 & 98:9",
       s!"Nullified in 60x: other pot volume ({otherV}) >= 60 * issur volume ({issV})"⟩

/-- Evaluate all distinct active `IssurId`s in `xs` per SA YD 98:1 & 98:9,
returning the strictest non-nullified verdict (if any). -/
def seif_98_1_and_9_bitulPerIssur (xs : List PotIngredient) : Option ScopedVerdict :=
  let issIds := distinctActiveIssurIds xs
  let verdicts := issIds.map (seif_98_1_and_9_evalSingleIssur xs)
  match verdicts.find? (fun v => v.floorRuling == .assur .doraisa) with
  | some v => some v
  | none =>
    match verdicts.find? (fun v => v.floorRuling == .assur .derabanan) with
    | some v => some v
    | none   => none

/-- **SA YD 99:5 — *Ein Mevatlin Issur L'Chatchila* & *K'nas* Scope:**
> שולחן ערוך יורה דעה צט:ה:
> "אין מבטלין איסור לכתחילה ואפילו נפל לתוך היתר שאין בו שיעור לבטלו אין מוסיפין עליו היתר כדי לבטלו. עבר וביטלו או שריבה עליו אם בשוגג מותר ואם במזיד אסור למבטל עצמו אם הוא שלו וכן למי שנתבטל בשבילו... ולשאר כל אדם מותר:"
-/
def seif_99_5_einMevatlin (primaryIss : IssurId) (qk : PotQueryKind) : ScopedVerdict :=
  match qk with
  | .eatAccidentalMixture =>
    .notApplicable primaryIss
      ⟨"SA YD 98:1 & 99:5",
       "Accidental / b'shogeg mixture with 60x against each distinct issur is permitted (even l'chatchila to eat)"⟩
  | .deliberateMixLchatchila =>
    .applies primaryIss .derabanan
      ⟨"SA YD 99:5",
       "Ein Mevatlin Issur L'Chatchila: forbidden to intentionally mix or add heter to nullify an issur"⟩
  | .eatAfterDeliberateBitul true =>
    .applies primaryIss .derabanan
      ⟨"SA YD 99:5",
       "Deliberate (b'meizid) nullification is forbidden (k'nas) to the nullifier and the beneficiary"⟩
  | .eatAfterDeliberateBitul false =>
    .notApplicable primaryIss
      ⟨"SA YD 99:5",
       "After deliberate nullification in 60x, the mixture is permitted to all other people (ולשאר כל אדם מותר)"⟩

/-- Evaluate a multi-ingredient `CookedPot` by composing the per-se'if evaluators:
1. SA YD 100:1 (*Beryah* — checked even at `volume = 0`!)
2. SA YD 101:1 (*Davar Chashuv*)
3. SA YD 87:11 (*Davar HaMa'amid*)
4. If no positive-volume forbidden items remain → `.notApplicable` (nothing forbidden present).
5. SA YD 98:1 & 98:9 (per-issur 60× *bitul* with distinct issurim joining *heter*, exact tier).
6. SA YD 99:5 (*Ein Mevatlin* / deliberate *bitul* *k'nas* scope). -/
def evalCookedPotBitul (pot : CookedPot) : ScopedVerdict :=
  match seif_100_1_beryah pot.ingredients with
  | some v => v
  | none =>
    match seif_101_1_davarChashuv pot.ingredients with
    | some v => v
    | none =>
      match seif_87_11_soleMaamidInPot pot.ingredients with
      | some v => v
      | none =>
        let activeForb := pot.ingredients.filter (fun x => x.isForbidden && x.volume > 0)
        if activeForb.isEmpty then
          .notApplicable (.custom "Taaruvos")
            ⟨"SA YD 98:1", "No forbidden ingredients present in the pot"⟩
        else
          match seif_98_1_and_9_bitulPerIssur pot.ingredients with
          | some v => v
          | none   => seif_99_5_einMevatlin (primaryForbiddenIssur activeForb) pot.queryKind

/-! ### Arithmetic, Boundary & Fidelity Theorems on Multi-Ingredient Pots -/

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

/-- **Pot Bitul Monotonicity Theorem:** Adding any permitted ingredient preserves 60× nullification. -/
theorem pot_bitul_monotone_in_permitted
    (x : PotIngredient) (xs : List PotIngredient)
    (h_perm : x.isForbidden = false)
    (h_60 : hasSixtyFold (totalPermittedVol xs) (totalForbiddenVol xs) = true) :
    hasSixtyFold (totalPermittedVol (x :: xs)) (totalForbiddenVol (x :: xs)) = true := by
  rw [totalPermittedVol_cons_permitted x xs h_perm,
      totalForbiddenVol_cons_permitted x xs h_perm, Nat.add_comm]
  exact adding_permitted_preserves_sixty_fold _ x.volume _ h_60

/-- **Beryah Invariant Theorem (SA YD 100:1 — Fixes Audit #5!):**
If a pot contains ANY whole forbidden *Beryah* — **AT ANY VOLUME INCLUDING `0`!** —
`evalCookedPotBitul` ALWAYS forbids the pot, regardless of permitted volume or `queryKind`! -/
theorem beryah_never_nullified_at_any_volume
    (b : PotIngredient) (others : List PotIngredient)
    (iss : IssurId) (tier : NormTier) (qk : PotQueryKind)
    (h_forb : b.status = .forbidden iss tier)
    (h_beryah : b.isBeryah = true) :
    (evalCookedPotBitul ⟨b :: others, qk⟩).floorRuling =
      .assur (strictestForbiddenTier ((b :: others).filter (fun x => x.isForbidden && x.isBeryah))) := by
  have hb_forb : b.isForbidden = true := by
    rcases b with ⟨n, st, v, ber, ch, ma⟩
    simp only at h_forb
    subst h_forb
    rfl
  unfold evalCookedPotBitul seif_100_1_beryah
  simp [hb_forb, h_beryah, ScopedVerdict.floorRuling]

/-- **SA YD 98:9 Verification (Fixes Audit #1 Part 1):**
59mL soup + 1mL blood (`.dam`) + 1mL cheilev (`.maachalosAsuros`) → **`MUTAR`**
(each distinct *issur* joins the 59mL of *heter* to reach 60× against the other!),
whereas 59mL soup + 1mL blood + 1mL blood (same *issur*) → **`ASSUR (D'Oraisa)`**! -/
theorem sa_98_9_distinct_issurim_join_heter :
    let potDistinct : CookedPot :=
      { ingredients := [
          ⟨"soup",    .permitted, 59, false, false, false⟩,
          ⟨"blood",   .forbidden .dam .doraisa, 1, false, false, false⟩,
          ⟨"cheilev", .forbidden .maachalosAsuros .doraisa, 1, false, false, false⟩
        ], queryKind := .eatAccidentalMixture }
    let potSame : CookedPot :=
      { ingredients := [
          ⟨"soup",    .permitted, 59, false, false, false⟩,
          ⟨"blood 1", .forbidden .dam .doraisa, 1, false, false, false⟩,
          ⟨"blood 2", .forbidden .dam .doraisa, 1, false, false, false⟩
        ], queryKind := .eatAccidentalMixture }
    (evalCookedPotBitul potDistinct).floorRuling = .mutar ∧
    (evalCookedPotBitul potSame).floorRuling = .assur .doraisa := by
  decide

/-- **SA YD 98:9 Tier-Accuracy Verification (Fixes Audit #1 Part 2):**
When a *D'Oraisa* item is nullified in 60× (`1` mL in `500`+`10` mL), a non-nullified
*D'Rabbanan* item (`10` mL in `501` mL) yields **`ASSUR (D'Rabbanan)`**, NOT `D'Oraisa`
(both for distinct *issurim* and for mixed-tier items of the same *issur*)! -/
theorem sa_98_9_batel_doraisa_does_not_upgrade_derabanan :
    let potDistinct : CookedPot :=
      { ingredients := [
          ⟨"soup",      .permitted, 500, false, false, false⟩,
          ⟨"blood",     .forbidden .dam .doraisa, 1, false, false, false⟩,
          ⟨"poultry+m", .forbidden .basarBeChalav .derabanan, 10, false, false, false⟩
        ], queryKind := .eatAccidentalMixture }
    let potSameIssur : CookedPot :=
      { ingredients := [
          ⟨"soup",      .permitted, 600, false, false, false⟩,
          ⟨"beef+milk", .forbidden .basarBeChalav .doraisa, 1, false, false, false⟩,
          ⟨"chick+m",   .forbidden .basarBeChalav .derabanan, 10, false, false, false⟩
        ], queryKind := .eatAccidentalMixture }
    (evalCookedPotBitul potDistinct).floorRuling = .assur .derabanan ∧
    (evalCookedPotBitul potSameIssur).floorRuling = .assur .derabanan := by
  decide

/-- **SA YD 99:5 Verification (Fixes Audit #3 — *Ein Mevatlin* & *ולשאר כל אדם מותר*):**
With 60× present:
- Accidental drop (`eatAccidentalMixture`) → **`MUTAR`**
- Deliberate nullification *l'chatchila* (`deliberateMixLchatchila`) → **`ASSUR (D'Rabbanan)`**
- Eating after deliberate nullification for nullifier (`eatAfterDeliberateBitul true`) → **`ASSUR (D'Rabbanan)`**
- Eating after deliberate nullification for others (`eatAfterDeliberateBitul false`) → **`MUTAR`**! -/
theorem sa_99_5_ein_mevatlin_and_others_permitted :
    let ings : List PotIngredient := [
      ⟨"soup",  .permitted, 60, false, false, false⟩,
      ⟨"blood", .forbidden .dam .doraisa, 1, false, false, false⟩
    ]
    (evalCookedPotBitul ⟨ings, .eatAccidentalMixture⟩).floorRuling = .mutar ∧
    (evalCookedPotBitul ⟨ings, .deliberateMixLchatchila⟩).floorRuling = .assur .derabanan ∧
    (evalCookedPotBitul ⟨ings, .eatAfterDeliberateBitul true⟩).floorRuling = .assur .derabanan ∧
    (evalCookedPotBitul ⟨ings, .eatAfterDeliberateBitul false⟩).floorRuling = .mutar := by
  decide

/-- **Systemic No-Downgrade Invariant (*Ein Mevatlin*):**
Switching from `eatAccidentalMixture` to `deliberateMixLchatchila` or
`eatAfterDeliberateBitul true` can NEVER weaken a pot's ruling severity! -/
theorem deliberate_bitul_never_weakens_pot_ruling (ings : List PotIngredient) :
    (evalCookedPotBitul ⟨ings, .eatAccidentalMixture⟩).floorRuling.severity ≤
    (evalCookedPotBitul ⟨ings, .deliberateMixLchatchila⟩).floorRuling.severity ∧
    (evalCookedPotBitul ⟨ings, .eatAccidentalMixture⟩).floorRuling.severity ≤
    (evalCookedPotBitul ⟨ings, .eatAfterDeliberateBitul true⟩).floorRuling.severity := by
  constructor <;>
  · unfold evalCookedPotBitul
    cases seif_100_1_beryah ings with
    | some _ => exact Nat.le_refl _
    | none =>
      cases seif_101_1_davarChashuv ings with
      | some _ => exact Nat.le_refl _
      | none =>
        cases seif_87_11_soleMaamidInPot ings with
        | some _ => exact Nat.le_refl _
        | none =>
          dsimp only
          split
          · exact Nat.le_refl _
          · cases seif_98_1_and_9_bitulPerIssur ings with
            | some _ => exact Nat.le_refl _
            | none => simp [seif_99_5_einMevatlin, ScopedVerdict.floorRuling, Ruling.severity]

/-! ## 2. Cascading *Chatichah Na'asis Neveilah (Chanan)* (SA & Rema YD 92:1–4) -/

/-- Category of the forbidden drop that landed on a piece of kosher meat (SA YD 92:4). -/
inductive DropIssurKind where
  | milkOnMeat          -- *Basar B'Chalav*: Chanan applies L'Kuli Alma (SA YD 92:1–4)
  | otherTorahIssur     -- *She'ar Issurim* (e.g. cheilev / neveilah fat): Machlokes Mechaber vs. Rema (92:4)
  deriving DecidableEq, Repr

/-- Exact 3-state stirring/covering condition from SA & Rema YD 92:2:
- `stirredOrCoveredInitially` (*ניער מתחילה / כיסה מיד*): drop disperses immediately; whole pot joins against `dropVol`.
- `stirredLaterOnly` (*לא ניער בתחילה אלא לבסוף*): drop absorbs locally first, then stirring spreads taste to rest of pot (triggers *Chanan*!).
- `neverStirredOrCovered` (*לא ניער כלל לא בתחילה ולא בסוף ולא כיסה כלל*, Rema 92:2): only hit piece is forbidden; rest of pot needs only 60× against `dropVol`! -/
inductive StirringState where
  | stirredOrCoveredInitially
  | stirredLaterOnly
  | neverStirredOrCovered
  deriving DecidableEq, Repr

/-- Dispute E (SA & Rema YD 92:4): Does *Chatichah Na'asis Neveilah (Chanan)*
apply to *She'ar Issurim* (prohibitions other than *Basar B'Chalav*)?
- `false` (Mechaber / Sefard): *Chanan* applies ONLY to *Basar B'Chalav*; with 60×
  against the drop, *"אפילו חתיכה עצמה חוזרת להיות מותרת"*!
- `true`  (Rema / Ashkenaz): *Chanan* applies to ALL *issurim* (*D'Rabbanan* per Shach YD 92:4)
  when the issur is *davuk* OR the piece is fully out of the gravy! -/
class ChananOnOtherIssurimRule where
  appliesToOtherIssurim : Bool

def disputeChananOnOtherIssurim : DisputeMeta :=
  { id           := "YD92:4.chananOnOtherIssurim"
    title        := "Chatichah Na'asis Neveilah (Chanan) on She'ar Issurim"
    source       := "SA & Rema YD 92:4"
    trueLabel    := "Chanan applies to all issurim when davuk/out of gravy (D'Rabbanan per Shach)"
    trueAnchors  := ["Rema (YD 92:4)", "Tosafos/Rosh", "Ashkenaz practice"]
    falseLabel   := "Chanan applies ONLY to Basar B'Chalav (measure 60x against drop; hit piece returns to permitted)"
    falseAnchors := ["Mechaber (SA 92:4)", "Rambam/Rashba", "Sefard practice"] }

/-- A classic SA & Rema YD 92:1–4 kitchen drop scenario:
- `stirring`: exact 3-state stirring history (SA & Rema 92:2).
- `isDavukOrFullyOutOfGravy`: per Rema YD 92:4 (*"ודוקא אם האיסור דבוק בחתיכת היתר
  או שהחתיכה כולה חוץ לרוטב"*), required for *Chanan b'she'ar issurim*.
- `hefsedMerubah`: substantial financial loss (relevant to Rema 92:4 *Posek* boundary). -/
structure ChananDropScenario where
  dropKind : DropIssurKind
  dropVol : Nat
  pieceVol : Nat
  restOfPotVol : Nat
  stirring : StirringState
  isDavukOrFullyOutOfGravy : Bool := true
  hefsedMerubah : Bool := false
  deriving DecidableEq, Repr

/-- **SA & Rema YD 92:4 — Does *Chanan* Apply to This Unstirred-Initially Drop?**
> שולחן ערוך יורה דעה צב:ד:
> "לא אמרו חתיכה עצמה נעשית נבילה אלא בבשר בחלב אבל לא בשאר איסורים כגון כזית חלב שנבלע בחתיכה ואין בה ששים לבטלו ונאסרה ואחר כך בישלה עם אחרות אין צריך אלא ששים כדי כזית חלב ואז אפילו חתיכה עצמה חוזרת להיות מותרת:"
> הגה (רמ"א):
> "ויש אומרים דאמרינן בכל האיסורים חתיכה נעשית נבילה... ודוקא אם האיסור דבוק בחתיכת היתר או שהחתיכה כולה חוץ לרוטב ונפל עליה איסור אבל אם מקצת החתיכה תוך הרוטב ואין האיסור דבוק בו לא אמרינן חתיכה נעשית נבילה ומצטרף כל הקדירה לבטל האיסור ומכל מקום יש להחמיר לאסור אותה חתיכה... וכל זה בשאר איסורים אבל בבשר בחלב אף על פי שאין האיסור דבוק ומקצת החתיכה תוך הרוטב אמרינן חתיכה נעשית נבילה."
-/
def seif_92_4_chananApplies
    [chananRule : ChananOnOtherIssurimRule]
    (sc : ChananDropScenario) : Bool :=
  match sc.dropKind with
  | .milkOnMeat      => true
  | .otherTorahIssur => chananRule.appliesToOtherIssurim && sc.isDavukOrFullyOutOfGravy

/-- Effective forbidden volume that the **rest of the pot** must nullify (60×)
in a YD 92:2–4 scenario. -/
def effectiveForbiddenVolForPot
    [ChananOnOtherIssurimRule]
    (sc : ChananDropScenario) : Nat :=
  if sc.dropVol == 0 then
    0
  else
    match sc.stirring with
    | .stirredOrCoveredInitially => sc.dropVol
    | .neverStirredOrCovered     => sc.dropVol -- Rema 92:2: rest needs only 60x vs drop!
    | .stirredLaterOnly =>
      if hasSixtyFold sc.pieceVol sc.dropVol then
        sc.dropVol
      else if seif_92_4_chananApplies sc then
        sc.pieceVol + sc.dropVol
      else
        sc.dropVol

/-- **SA & Rema YD 92:2 & 92:4 — Ruling on the Hit Piece Itself:**
> שולחן ערוך יורה דעה צב:ב:
> "נפל חלב לתוך קדירה של בשר... בעינן ששים בחתיכה ואם לאו כולה אסורה... במה דברים אמורים בשלא ניער הקדרה בתחילה כשנפל החלב אלא לבסוף ולא כיסה אבל אם ניער מתחילה ועד סוף או שכיסה משעת נפילה ועד סוף הכל מצטרף לבטל טעם החלב:"
> הגה (רמ"א צב:ב):
> "וכן אם לא ניער כלל לא בתחילה ולא בסוף ולא כיסה כלל אם יש ששים בקדירה נגד טיפת חלב שנפל אינו אסור רק החתיכה לבד ושאר הקדירה מותר:"
> שולחן ערוך צב:ד (מחבר): "אין צריך אלא ששים כדי כזית חלב ואז אפילו חתיכה עצמה חוזרת להיות מותרת:"
> הגה (רמ"א צב:ד): "...ומכל מקום יש להחמיר לאסור אותה חתיכה:"
-/
def seif_92_2_and_4_hitPiece
    [chananRule : ChananOnOtherIssurimRule]
    (sc : ChananDropScenario) : ScopedVerdict :=
  let iss : IssurId :=
    match sc.dropKind with
    | .milkOnMeat => .basarBeChalav
    | .otherTorahIssur => .maachalosAsuros
  if sc.dropVol == 0 then
    .notApplicable iss ⟨"SA YD 92:2", "Zero forbidden drop volume"⟩
  else if hasSixtyFold sc.pieceVol sc.dropVol then
    .notApplicable iss
      ⟨"SA YD 92:2", s!"Hit piece alone ({sc.pieceVol}) >= 60 * drop ({sc.dropVol}) -> permitted"⟩
  else
    match sc.stirring with
    | .stirredOrCoveredInitially =>
      let totalPerm := sc.pieceVol + sc.restOfPotVol
      if hasSixtyFold totalPerm sc.dropVol then
        .notApplicable iss
          ⟨"SA & Rema YD 92:2",
           s!"Pot stirred/covered initially and whole pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> hit piece is permitted"⟩
      else
        .applies iss .doraisa
          ⟨"SA YD 92:2",
           s!"Whole pot ({totalPerm}) < 60 * drop ({sc.dropVol}) -> hit piece is Assur D'Oraisa"⟩
    | .neverStirredOrCovered =>
      .applies iss .doraisa
        ⟨"Rema YD 92:2",
         s!"Pot never stirred/covered and hit piece ({sc.pieceVol}) < 60 * drop ({sc.dropVol}) -> hit piece itself is Assur D'Oraisa"⟩
    | .stirredLaterOnly =>
      match sc.dropKind with
      | .milkOnMeat =>
        .applies iss .doraisa
          ⟨"SA YD 92:2–3",
           s!"Basar B'Chalav hit piece ({sc.pieceVol}) < 60 * drop ({sc.dropVol}) became Chanan -> Assur D'Oraisa"⟩
      | .otherTorahIssur =>
        let totalPerm := sc.pieceVol + sc.restOfPotVol
        if !hasSixtyFold totalPerm sc.dropVol then
          .applies iss .doraisa
            ⟨"SA YD 92:4",
             s!"Whole pot ({totalPerm}) < 60 * drop ({sc.dropVol}) -> hit piece is Assur D'Oraisa"⟩
        else if !chananRule.appliesToOtherIssurim then
          .notApplicable iss
            ⟨"SA YD 92:4 (Mechaber)",
             s!"No Chanan b'She'ar Issurim and whole pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> hit piece returns to permitted (אפילו חתיכה עצמה חוזרת להיות מותרת)"⟩
        else if sc.isDavukOrFullyOutOfGravy then
          .applies iss .derabanan
            ⟨"Rema & Shach YD 92:4",
             "Chanan b'She'ar Issurim (davuk or fully out of gravy): hit piece remains forbidden D'Rabbanan even with 60x against drop"⟩
        else
          .applies iss .derabanan
            ⟨"Rema YD 92:4",
             "Partly in gravy and not davuk: no Chanan on rest of pot, but Rema is stringent to forbid the hit piece itself (יש להחמיר לאסור אותה חתיכה)"⟩

/-- Backwards-compatible alias for [`seif_92_2_and_4_hitPiece`]. -/
abbrev evalChananHitPiece := @seif_92_2_and_4_hitPiece

/-- **SA & Rema YD 92:2 & 92:4 — Ruling on the Rest of the Pot:**
Evaluates the remaining contents of the pot across all 3 stirring states and
both Mechaber / Rema positions on YD 92:4:
- `stirredOrCoveredInitially`: whole pot combines against `dropVol` (SA & Rema 92:2).
- `neverStirredOrCovered`: Rema 92:2 — only hit piece is forbidden; rest needs only `60 * dropVol`!
- `stirredLaterOnly`:
  - If *Chanan* applies (`seif_92_4_chananApplies`), rest needs `60 * (pieceVol + dropVol)`
    (*D'Oraisa* for *Basar B'Chalav*; *D'Rabbanan* per Shach 92:4 for *She'ar Issurim* when
    `restOfPotVol ≥ 60 * dropVol`, with `needsPosek` boundary under `hefsedMerubah`).
  - If *Chanan* does NOT apply (Mechaber on *She'ar Issurim*, OR Rema on *She'ar Issurim*
    when `isDavukOrFullyOutOfGravy = false`), whole pot (`pieceVol + restOfPotVol`) joins
    to nullify `dropVol` (*"מצטרף כל הקדירה לבטל האיסור"*). -/
def seif_92_2_and_4_restOfPot
    [chananRule : ChananOnOtherIssurimRule]
    (sc : ChananDropScenario) : ScopedVerdict :=
  let iss : IssurId :=
    match sc.dropKind with
    | .milkOnMeat => .basarBeChalav
    | .otherTorahIssur => .maachalosAsuros
  if sc.dropVol == 0 then
    .notApplicable iss ⟨"SA YD 92:2", "Zero forbidden drop volume"⟩
  else if hasSixtyFold sc.pieceVol sc.dropVol then
    .notApplicable iss
      ⟨"SA YD 92:2", s!"Piece alone ({sc.pieceVol}) >= 60 * drop ({sc.dropVol}) -> drop is nullified locally, no Chanan"⟩
  else
    match sc.stirring with
    | .stirredOrCoveredInitially =>
      let totalPerm := sc.pieceVol + sc.restOfPotVol
      if hasSixtyFold totalPerm sc.dropVol then
        .notApplicable iss
          ⟨"SA & Rema YD 92:2",
           s!"Pot stirred/covered initially: whole pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> permitted"⟩
      else
        .applies iss .doraisa
          ⟨"SA YD 92:2",
           s!"Even with initial stirring/covering, whole pot ({totalPerm}) < 60 * drop ({sc.dropVol}) -> Assur D'Oraisa"⟩
    | .neverStirredOrCovered =>
      if hasSixtyFold sc.restOfPotVol sc.dropVol then
        .notApplicable iss
          ⟨"Rema YD 92:2",
           s!"Pot never stirred/covered: rest of pot ({sc.restOfPotVol}) >= 60 * drop ({sc.dropVol}) -> only hit piece is forbidden, rest of pot is permitted"⟩
      else
        .applies iss .doraisa
          ⟨"Rema YD 92:2",
           s!"Pot never stirred/covered and rest of pot ({sc.restOfPotVol}) < 60 * drop ({sc.dropVol}) -> Assur D'Oraisa"⟩
    | .stirredLaterOnly =>
      let chananFired := seif_92_4_chananApplies sc
      if !chananFired then
        let totalPerm := sc.pieceVol + sc.restOfPotVol
        if hasSixtyFold totalPerm sc.dropVol then
          .notApplicable iss
            ⟨if chananRule.appliesToOtherIssurim then "Rema YD 92:4" else "SA YD 92:4 (Mechaber)",
             s!"No Chanan on rest of pot: whole pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> rest of pot is permitted"⟩
        else
          .applies iss .doraisa
            ⟨"SA & Rema YD 92:4",
             s!"Whole pot ({totalPerm}) < 60 * drop ({sc.dropVol}) -> Assur D'Oraisa"⟩
      else
        let effForb := sc.pieceVol + sc.dropVol
        if hasSixtyFold sc.restOfPotVol effForb then
          .notApplicable iss
            ⟨"SA & Rema YD 92:2–4",
             s!"Rest of pot ({sc.restOfPotVol}) >= 60 * Chanan volume ({effForb}) -> rest of pot is permitted"⟩
        else if sc.dropKind == .otherTorahIssur && hasSixtyFold sc.restOfPotVol sc.dropVol then
          if sc.hefsedMerubah then
            .needsPosek iss (.assur .derabanan)
              "Rema YD 92:4 applies Chanan to She'ar Issurim (D'Rabbanan per Shach), forbidding the pot; however, 60x exists against the original drop and Hefsed Merubah is present — consult a Posek whether to rely on Mechaber/lenient views."
              ⟨"Rema & Shach YD 92:4", "Chanan b'She'ar Issurim under Hefsed Merubah boundary"⟩
          else
            .applies iss .derabanan
              ⟨"Rema & Shach YD 92:4",
               s!"Chanan b'She'ar Issurim (D'Rabbanan): rest of pot ({sc.restOfPotVol}) >= 60 * drop ({sc.dropVol}) but < 60 * Chanan volume ({effForb})"⟩
        else
          .applies iss .doraisa
            ⟨"SA & Rema YD 92:2–4",
             s!"Insufficient 60x in rest of pot ({sc.restOfPotVol}) against effective forbidden volume ({effForb})"⟩

/-- Backwards-compatible alias for [`seif_92_2_and_4_restOfPot`]. -/
abbrev evalChananRestOfPot := @seif_92_2_and_4_restOfPot

/-- Trace-guided `DisputeTree` evaluator for the **rest of the pot** in YD 92:1–4.
Only queries `disputeChananOnOtherIssurim` when `dropVol > 0`, `stirredLaterOnly`,
`pieceVol < 60 * dropVol`, `dropKind = .otherTorahIssur`, AND `isDavukOrFullyOutOfGravy = true`. -/
def evalChananRestOfPotTree (sc : ChananDropScenario) : DisputeTree ScopedVerdict :=
  if sc.dropVol == 0 || hasSixtyFold sc.pieceVol sc.dropVol then
    .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananRestOfPot sc)
  else
    match sc.stirring with
    | .stirredOrCoveredInitially | .neverStirredOrCovered =>
      .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananRestOfPot sc)
    | .stirredLaterOnly =>
      match sc.dropKind with
      | .milkOnMeat =>
        .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananRestOfPot sc)
      | .otherTorahIssur =>
        if sc.isDavukOrFullyOutOfGravy then do
          let applies ← DisputeTree.ask disputeChananOnOtherIssurim
          letI : ChananOnOtherIssurimRule := ⟨applies⟩
          pure (evalChananRestOfPot sc)
        else
          .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananRestOfPot sc)

/-- Trace-guided `DisputeTree` evaluator for the **hit piece** in YD 92:1–4. -/
def evalChananHitPieceTree (sc : ChananDropScenario) : DisputeTree ScopedVerdict :=
  if sc.dropVol == 0 || hasSixtyFold sc.pieceVol sc.dropVol then
    .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananHitPiece sc)
  else
    match sc.stirring with
    | .stirredOrCoveredInitially | .neverStirredOrCovered =>
      .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananHitPiece sc)
    | .stirredLaterOnly =>
      match sc.dropKind with
      | .milkOnMeat =>
        .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananHitPiece sc)
      | .otherTorahIssur => do
        let applies ← DisputeTree.ask disputeChananOnOtherIssurim
        letI : ChananOnOtherIssurimRule := ⟨applies⟩
        pure (evalChananHitPiece sc)

/-- **Exact Trace Equivalence Theorem (`Taaruvos` — Rest of Pot):** -/
theorem evalChananRestOfPotTree_eval (sc : ChananDropScenario) (v : String → Bool) :
    ((evalChananRestOfPotTree sc).eval v).floorRuling =
      (letI : ChananOnOtherIssurimRule := ⟨v disputeChananOnOtherIssurim.id⟩
       (evalChananRestOfPot sc).floorRuling) := by
  unfold evalChananRestOfPotTree
  cases h0 : (sc.dropVol == 0)
  · cases hp : hasSixtyFold sc.pieceVol sc.dropVol
    · cases hs : sc.stirring
      · simp [evalChananRestOfPot, seif_92_2_and_4_restOfPot, h0, hp, hs]
      · cases hk : sc.dropKind
        · simp [evalChananRestOfPot, seif_92_2_and_4_restOfPot, seif_92_4_chananApplies, h0, hp, hs, hk]
        · cases hd : sc.isDavukOrFullyOutOfGravy
          · cases h_tot : hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol <;>
              simp [evalChananRestOfPot, seif_92_2_and_4_restOfPot, seif_92_4_chananApplies,
                    h0, hp, hs, hk, hd, h_tot, ScopedVerdict.floorRuling]
          · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure,
                       DisputeTree.eval_bind, DisputeTree.eval_leaf]
            rw [DisputeTree.eval_ask]
      · simp [evalChananRestOfPot, seif_92_2_and_4_restOfPot, h0, hp, hs]
    · simp [evalChananRestOfPot, seif_92_2_and_4_restOfPot, h0, hp]
  · simp [evalChananRestOfPot, seif_92_2_and_4_restOfPot, h0]

/-- **Exact Trace Equivalence Theorem (`Taaruvos` — Hit Piece):** -/
theorem evalChananHitPieceTree_eval (sc : ChananDropScenario) (v : String → Bool) :
    (evalChananHitPieceTree sc).eval v =
      (letI : ChananOnOtherIssurimRule := ⟨v disputeChananOnOtherIssurim.id⟩
       evalChananHitPiece sc) := by
  unfold evalChananHitPieceTree
  cases h0 : (sc.dropVol == 0)
  · cases hp : hasSixtyFold sc.pieceVol sc.dropVol
    · cases hs : sc.stirring
      · simp [evalChananHitPiece, seif_92_2_and_4_hitPiece, h0, hp, hs]
      · cases hk : sc.dropKind
        · simp [evalChananHitPiece, seif_92_2_and_4_hitPiece, h0, hp, hs, hk]
        · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure,
                     DisputeTree.eval_bind, DisputeTree.eval_leaf]
          rw [DisputeTree.eval_ask]
      · simp [evalChananHitPiece, seif_92_2_and_4_hitPiece, h0, hp, hs]
    · simp [evalChananHitPiece, seif_92_2_and_4_hitPiece, h0, hp]
  · simp [evalChananHitPiece, seif_92_2_and_4_hitPiece, h0]

/-- Dispute-driven `HalachicResolution` for the rest of the pot (YD 92:1–4). -/
def evalChananResolution (sc : ChananDropScenario) : HalachicResolution :=
  (combineVerdictTrees [evalChananRestOfPotTree sc]).toResolution

/-- Dispute-driven `HalachicResolution` for the hit piece itself (YD 92:1–4). -/
def evalChananHitPieceResolution (sc : ChananDropScenario) : HalachicResolution :=
  (combineVerdictTrees [evalChananHitPieceTree sc]).toResolution

/-- **Zero-Empty-Citation Guarantee (`Chanan`):** -/
theorem evalChananResolution_nonempty_receipts (sc : ChananDropScenario) :
    (∀ p ∈ (evalChananResolution sc).positions, p.result.receipts ≠ []) ∧
    (∀ p ∈ (evalChananHitPieceResolution sc).positions, p.result.receipts ≠ []) := by
  constructor
  · exact combineVerdictTrees_nonempty_receipts [evalChananRestOfPotTree sc] (by simp)
  · exact combineVerdictTrees_nonempty_receipts [evalChananHitPieceTree sc] (by simp)

/-! ### Non-Trivial Arithmetic, Tier-Ceiling & Divergence Theorems for *Chanan* -/

/-- **Theorem 1 (*Chanan* Volume Amplification — SA YD 92:2–4):** -/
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
    unfold effectiveForbiddenVolForPot seif_92_4_chananApplies
    cases h_chanan_on with
    | inl h_milk => simp [h_ne, h_later, h_no60, h_milk]
    | inr h_rem  =>
      rcases h_rem with ⟨hr, hd⟩
      cases hk : sc.dropKind <;> simp [h_ne, h_later, h_no60, hr, hd]
  exact ⟨h_eff, by omega⟩

/-- **Theorem 2 (Exact Mechaber vs. Rema *Chanan* Divergence Window — SA & Rema YD 92:4):**
Inside `60 * dropVol ≤ restOfPotVol < 60 * (pieceVol + dropVol)` (stirred later,
davuk/out of gravy, no *Hefsed Merubah*):
- **Mechaber (`false`)**: BOTH rest of pot AND hit piece are **`MUTAR`** (*"אפילו חתיכה עצמה חוזרת להיות מותרת"*),
- **Rema (`true`)**: rest of pot AND hit piece are **`ASSUR (D'Rabbanan)`** (Shach YD 92:4)! -/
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
  · simp [evalChananRestOfPot, seif_92_2_and_4_restOfPot, seif_92_4_chananApplies,
          h_other, h_ne, h_later, h_no60_piece, h_60_whole, ScopedVerdict.floorRuling]
  · simp [evalChananHitPiece, seif_92_2_and_4_hitPiece,
          h_other, h_ne, h_later, h_no60_piece, h_60_whole, ScopedVerdict.floorRuling]
  · simp [evalChananRestOfPot, seif_92_2_and_4_restOfPot, seif_92_4_chananApplies,
          h_other, h_ne, h_later, h_davuk, h_no_hm, h_no60_piece, h_60_drop,
          h_no60_chanan, ScopedVerdict.floorRuling]
  · simp [evalChananHitPiece, seif_92_2_and_4_hitPiece,
          h_other, h_ne, h_later, h_davuk, h_no60_piece, h_60_whole, ScopedVerdict.floorRuling]

/-- **Rema YD 92:2 Never-Stirred Theorem (Fixes Audit #2 Bullet 1):**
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

/-- **Rema YD 92:4 Partly-In-Gravy / Non-Davuk Theorem (Fixes Audit #2 Bullet 3):**
When a non-davuk *she'ar issur* drop lands on a piece partly in gravy
(`isDavukOrFullyOutOfGravy = false`) with 60× in the pot against the drop:
- Rest of pot is **`MUTAR`** *L'Kuli Alma* (both Mechaber AND Rema agree!),
- Hit piece is **`MUTAR`** per Mechaber and **`ASSUR (D'Rabbanan)`** per Rema (*יש להחמיר לאסור אותה חתיכה*)! -/
theorem rema_92_4_non_davuk_in_gravy_no_chanan_on_rest :
    let sc : ChananDropScenario :=
      { dropKind := .otherTorahIssur, dropVol := 2, pieceVol := 50, restOfPotVol := 1000,
        stirring := .stirredLaterOnly, isDavukOrFullyOutOfGravy := false }
    (letI : ChananOnOtherIssurimRule := ⟨true⟩; (evalChananRestOfPot sc).floorRuling = .mutar) ∧
    (letI : ChananOnOtherIssurimRule := ⟨false⟩; (evalChananHitPiece sc).floorRuling = .mutar) ∧
    (letI : ChananOnOtherIssurimRule := ⟨true⟩; (evalChananHitPiece sc).floorRuling = .assur .derabanan) := by
  decide

/-- **Tier-Ceiling Invariant (Shach YD 92:4):**
When a *She'ar Issur* drop has 60× in `restOfPotVol` against the original drop,
`evalChananRestOfPot` NEVER rules `.assur .doraisa`. -/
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
  unfold evalChananRestOfPot seif_92_2_and_4_restOfPot
  by_cases h0 : sc.dropVol = 0
  · simp [h0, ScopedVerdict.floorRuling]
  · have h_ne : (sc.dropVol == 0) = false := by simp [h0]
    cases hp : hasSixtyFold sc.pieceVol sc.dropVol
    · cases hs : sc.stirring
      · simp [h_ne, h_60_whole, ScopedVerdict.floorRuling]
      · cases hr : chananRule.appliesToOtherIssurim <;> cases hd : sc.isDavukOrFullyOutOfGravy
        · simp [seif_92_4_chananApplies, h_other, h_ne, hr, hd, h_60_whole, ScopedVerdict.floorRuling]
        · simp [seif_92_4_chananApplies, h_other, h_ne, hr, hd, h_60_whole, ScopedVerdict.floorRuling]
        · simp [seif_92_4_chananApplies, h_other, h_ne, hr, hd, h_60_whole, ScopedVerdict.floorRuling]
        · cases hc : hasSixtyFold sc.restOfPotVol (sc.pieceVol + sc.dropVol)
          · cases sc.hefsedMerubah <;>
              simp [seif_92_4_chananApplies, h_other, h_ne, hr, hd, h_60_rest, hc, ScopedVerdict.floorRuling]
          · simp [seif_92_4_chananApplies, h_other, h_ne, hr, hd, hc, ScopedVerdict.floorRuling]
      · simp [h_ne, h_60_rest, ScopedVerdict.floorRuling]
    · simp [h_ne, ScopedVerdict.floorRuling]

/-- **Theorem 3 (Initial Stirring / Covering Prevents *Chanan* — SA & Rema YD 92:2):** -/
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
  · unfold evalChananRestOfPot seif_92_2_and_4_restOfPot
    by_cases h0 : sc.dropVol = 0
    · simp [h0, ScopedVerdict.floorRuling]
    · have h_ne : (sc.dropVol == 0) = false := by simp [h0]
      cases hp : hasSixtyFold sc.pieceVol sc.dropVol <;>
        simp [h_ne, h_stir, h_60, ScopedVerdict.floorRuling]
  · unfold evalChananHitPiece seif_92_2_and_4_hitPiece
    by_cases h0 : sc.dropVol = 0
    · simp [h0, ScopedVerdict.floorRuling]
    · have h_ne : (sc.dropVol == 0) = false := by simp [h0]
      cases hp : hasSixtyFold sc.pieceVol sc.dropVol <;>
        simp [h_ne, h_stir, h_60, ScopedVerdict.floorRuling]

/-- **Theorem 4 (*Basar B'Chalav Chanan* is *L'Kuli Alma* with Zero Branching):** -/
theorem milk_drop_chanan_zero_branches
    (sc : ChananDropScenario)
    (h_milk : sc.dropKind = .milkOnMeat) :
    (evalChananRestOfPotTree sc).branchCount = 0 := by
  unfold evalChananRestOfPotTree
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

end HalachaLib.YorehDeah.Taaruvos
