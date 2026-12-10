import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Taaruvos` — Shulchan Aruch Yoreh De'ah Simanim 92, 98–101

Pure, human-auditable halachic specification for *Hilchos Ta'aruvos*, *Bitul b'Shishim*,
and *Chatichah Na'asis Neveilah (Chanan)* (SA & Rema YD 92:1–4, 98–101). Pure types, atomic
*machlokes* typeclasses, and Rule A exhaustive rules ONLY—zero string literals, zero citation
prose (`Text/YorehDeah/Taaruvos.lean`), and zero proofs (`Proofs/YorehDeah/Taaruvos.lean`).
-/

namespace HalachaLib.YorehDeah.Taaruvos

open HalachaLib

/-! ## Shared Domain Vocabulary (Multi-Ingredient Pots & *Chanan* Drops) -/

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

/-- Category of the forbidden drop that landed on a piece of kosher meat (YD 92:4). -/
inductive DropIssurKind where
  | milkOnMeat          -- *Basar B'Chalav*: Chanan applies L'Kuli Alma (SA YD 92:1–4)
  | otherTorahIssur     -- *She'ar Issurim* (e.g. cheilev / neveilah fat): Machlokes Mechaber vs. Rema (92:4)
  deriving DecidableEq, Repr

def DropIssurKind.issurId : DropIssurKind → IssurId
  | .milkOnMeat      => .basarBeChalav
  | .otherTorahIssur => .maachalosAsuros

/-- A classic SA YD 92:1–4 kitchen accident:
A forbidden drop (`dropVol`) falls onto a kosher piece (`pieceVol`) sitting in a hot pot
whose remaining contents have volume `restOfPotVol`. -/
structure ChananDropScenario where
  dropKind : DropIssurKind
  dropVol : Nat
  pieceVol : Nat
  restOfPotVol : Nat
  stirredOrCovered : Bool
  hefsedMerubah : Bool := false
  deriving DecidableEq, Repr

/-- Whether an ingredient is forbidden (`status = .forbidden _ _`). -/
def PotIngredient.isForbidden : PotIngredient → Bool
  | ⟨_, .forbidden _ _, _, _, _, _⟩ => true
  | ⟨_, .permitted, _, _, _, _⟩     => false

/-- Total volume of all permitted ingredients in a list. -/
def totalPermittedVol (xs : List PotIngredient) : Nat :=
  xs.foldl (fun acc x => if x.isForbidden then acc else acc + x.volume) 0

/-- Total volume of all forbidden ingredients in a list. -/
def totalForbiddenVol (xs : List PotIngredient) : Nat :=
  xs.foldl (fun acc x => if x.isForbidden then acc + x.volume else acc) 0

/-- Strictest `NormTier` among all forbidden ingredients (defaults to `.derabanan` if none). -/
def strictestForbiddenTier (xs : List PotIngredient) : NormTier :=
  if xs.any (fun x =>
      match x.status with
      | .forbidden _ .doraisa   => true
      | .forbidden _ .derabanan => false
      | .permitted              => false) then
    .doraisa
  else
    .derabanan

/-- Map an `(IssurId, NormTier)` pair to its canonical fine-grained `ProhibitionSeverity` rung
without ever overclaiming a stronger penalty than warranted. Exhaustive (zero wildcards). -/
def issurSeverityForPot (iss : IssurId) (tier : NormTier) : ProhibitionSeverity :=
  match tier with
  | .derabanan => .derabanan
  | .doraisa =>
    match iss with
    | .dam             => .doraisa .kares
    | .basarBeChalav   => .doraisa .lav
    | .maachalosAsuros => .doraisa .lav
    | .marisAyin       => .doraisa .unspecified
    | .custom _        => .doraisa .unspecified

/-- Highest-severity `IssurId` among forbidden ingredients (`none` if no forbidden items).
`.dam` (*Kares*) ALWAYS beats `.maachalosAsuros` (*Lav*) regardless of list order. -/
def primaryForbiddenIssur? (xs : List PotIngredient) : Option IssurId :=
  (xs.foldl (fun (acc : Option (IssurId × Nat)) x =>
    match x.status with
    | .permitted => acc
    | .forbidden iss tier =>
      let r := (issurSeverityForPot iss tier).rank
      match acc with
      | none => some (iss, r)
      | some (_, bestR) => if r > bestR then some (iss, r) else acc) none).map Prod.fst

/-- Pure halachic outcome for SA & Rema YD 92:1–4 *Chanan* drop evaluation (citations attached in `Text/`). -/
inductive ChananOutcome where
  | zeroDrop (iss : IssurId)
  | stirredCoveredOk (iss : IssurId)
  | stirredCoveredBelow60 (iss : IssurId)
  | pieceLocal60Ok (iss : IssurId)
  | hitPieceAssur (iss : IssurId)
  | chananBitulOk (iss : IssurId)
  | chananBbcDoraisa
  | mechaberShearIssurOk
  | belowDrop60WholePotDoraisa
  | belowDrop60RestOfPotDoraisa
  | remaChananShearIssurDerabanan
  | remaChananHefsedMerubahBoundary
  deriving DecidableEq, Repr

/-! ## Isolated Se'if Micro-Modules (SA & Rema YD 92, 98–101) -/

namespace Seif92_1_4
/-! ### Se'if 92:1–4 — *Chatichah Na'asis Neveilah (Chanan)*, Stirring/Covering & *She'ar Issurim*
> **שולחן ערוך יורה דעה צב:ב:** נפל חלב לתוך קדירה של בשר... אם יש בחתיכה מטעימת חלב נאסרה אותה החתיכה (ולדידן דאין סומכין אגוי בעינן ששים בחתיכה ואם לאו כולה אסורה) ומשערים בכולה... במה דברים אמורים בשלא ניער הקדרה בתחילה כשנפל החלב אלא לבסוף ולא כיסה אבל אם ניער מתחילה ועד סוף או שכיסה משעת נפילה ועד סוף הכל מצטרף לבטל טעם החלב:
> **צב:ג:** כשנאסרה החתיכה מחמת החלב נעשית כל החתיכה איסור ואם בשלה עם אחרות צריך ששים לבטל כולה...
> **צב:ד:** לא אמרו חתיכה עצמה נעשית נבילה אלא בבשר בחלב אבל לא בשאר איסורים...
> **הגה (רמ"א):** ויש אומרים דאמרינן בכל האיסורים חתיכה נעשית נבילה (תוספות וסמ"ג וסמ"ק ומרדכי והאחרונים) וכן המנהג פשוט ואין לשנות... ויש לסמוך על זה בשאר אסורים לצורך הפסד גדול אבל לא בבשר בחלב. -/

/-- Dispute E (SA YD 92:4 Mechaber vs. Rema): Does *Chanan* apply to *She'ar Issurim*?
- `false` (Mechaber / Sefard): *Chanan* applies ONLY to *Basar B'Chalav*.
- `true`  (Rema / Ashkenaz): *Chanan* applies to ALL *issurim* (*D'Rabbanan* per Shach YD 92:4). -/
class ChananOnOtherIssurimRule where
  appliesToOtherIssurim : Bool

/-- Whether *Chanan* applies to a given `DropIssurKind` under the active *shita*. -/
def chananAppliesForKind [chananRule : ChananOnOtherIssurimRule] : DropIssurKind → Bool
  | .milkOnMeat      => true
  | .otherTorahIssur => chananRule.appliesToOtherIssurim

/-- Effective forbidden volume that the **rest of the pot** must nullify (60×)
after a drop falls on a piece (SA & Rema YD 92:1–4). -/
def effectiveForbiddenVol
    [ChananOnOtherIssurimRule]
    (sc : ChananDropScenario) : Nat :=
  if sc.dropVol == 0 then
    0
  else if sc.stirredOrCovered then
    sc.dropVol
  else if hasSixtyFold sc.pieceVol sc.dropVol then
    sc.dropVol
  else if chananAppliesForKind sc.dropKind then
    sc.pieceVol + sc.dropVol
  else
    sc.dropVol

/-- Pure evaluation of the **hit piece itself** in a YD 92:1–4 drop scenario. -/
def evalHitPieceOutcome (sc : ChananDropScenario) : ChananOutcome :=
  let iss := sc.dropKind.issurId
  if sc.dropVol == 0 then
    .zeroDrop iss
  else if sc.stirredOrCovered then
    if hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol then
      .stirredCoveredOk iss
    else
      .stirredCoveredBelow60 iss
  else if hasSixtyFold sc.pieceVol sc.dropVol then
    .pieceLocal60Ok iss
  else
    .hitPieceAssur iss

/-- Pure evaluation of the **rest of the pot** (after removing the affected piece, if forbidden)
in a YD 92:1–4 *Chanan* drop scenario. -/
def evalRestOfPotOutcome
    [ChananOnOtherIssurimRule]
    (sc : ChananDropScenario) : ChananOutcome :=
  let iss := sc.dropKind.issurId
  if sc.dropVol == 0 then
    .zeroDrop iss
  else if sc.stirredOrCovered then
    if hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol then
      .stirredCoveredOk iss
    else
      .stirredCoveredBelow60 iss
  else if hasSixtyFold sc.pieceVol sc.dropVol then
    .pieceLocal60Ok iss
  else if !chananAppliesForKind sc.dropKind then
    if hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol then
      .mechaberShearIssurOk
    else
      .belowDrop60WholePotDoraisa
  else
    let effForb := effectiveForbiddenVol sc
    if hasSixtyFold sc.restOfPotVol effForb then
      .chananBitulOk iss
    else
      match sc.dropKind with
      | .milkOnMeat => .chananBbcDoraisa
      | .otherTorahIssur =>
        if hasSixtyFold sc.restOfPotVol sc.dropVol then
          if sc.hefsedMerubah then
            .remaChananHefsedMerubahBoundary
          else
            .remaChananShearIssurDerabanan
        else
          .belowDrop60RestOfPotDoraisa
end Seif92_1_4

namespace Seif98_99
/-! ### Se'if 98–99 — 60× *Bitul b'Shishim* & *Ein Mevatlin Issur L'Chatchila*
> **שולחן ערוך יורה דעה צח:א:** ...משערינן בס'... (ואין נוהגים עכשיו לסמוך אגוי ומשערינן הכל בס'):
> **צט:ה:** אין מבטלין איסור לכתחילה ואפילו נפל לתוך היתר שאין בו שיעור לבטלו אין מוסיפין עליו היתר כדי לבטלו. עבר וביטלו או שריבה עליו אם בשוגג מותר ואם במזיד אסור למבטל עצמו אם הוא שלו וכן למי שנתבטל בשבילו... -/

/-- Pure ratio & *Ein Mevatlin* outcome (SA YD 98:1 & 99:5). -/
inductive RatioOutcome where
  | belowSixtyFold (tier : NormTier)
  | einMevatlin
  | bitulOk
  deriving DecidableEq, Repr

/-- Pure evaluation of 60× volume ratio and *Ein Mevatlin Issur L'Chatchila* (SA YD 98:1 & 99:5). -/
def evalRatioAndEinMevatlinOutcome
    (tier : NormTier) (permV forbV : Nat)
    (intentional : Bool) (ctx : RulingContext) : RatioOutcome :=
  if !hasSixtyFold permV forbV then
    .belowSixtyFold tier
  else if intentional || ctx == .lchatchila then
    .einMevatlin
  else
    .bitulOk
end Seif98_99

namespace Seif100_101
/-! ### Se'if 100–101 — Non-Nullifiable Locks (*Beryah*, *Davar Chashuv*, *Davar HaMa'amid*)
> **שולחן ערוך יורה דעה ק:א:** בריה דהיינו כגון נמלה או עוף טמא וגיד הנשה ואבר מן החי וביצה שיש בה אפרוח וכיוצא בהם אפילו באלף לא בטלה...
> **קא:א:** חתיכה הראויה להתכבד דינה כבריה דאפילו באלף לא בטלה ואפילו אם היא אסורה בהנאה כיון שאם תתבטל היתה מותרת וראויה להתכבד:
> **הגה (רמ"א):** ואפילו אינה אסורה רק מדרבנן אינה בטילה (ב"י בשם הרמב"ם)... -/

/-- Non-nullifiable lock preventing 60× *Bitul* (YD 100:1, 101:1, 87:11 / 99). -/
inductive NonNullifiableLock where
  | beryah
  | davarChashuv
  | soleMaamid
  deriving DecidableEq, Repr

/-- Detect the highest-priority non-nullifiable lock among positive-volume forbidden items. -/
def detectLock (forbItems : List PotIngredient) : Option NonNullifiableLock :=
  if forbItems.any (fun x => x.isBeryah) then
    some .beryah
  else if forbItems.any (fun x => x.isDavarChashuv) then
    some .davarChashuv
  else if forbItems.any (fun x => x.isSoleMaamid) then
    some .soleMaamid
  else
    none

/-- Filter positive-volume forbidden items strictly to those carrying the active non-nullifiable lock. -/
def lockedItems (forbItems : List PotIngredient) : NonNullifiableLock → List PotIngredient
  | .beryah       => forbItems.filter (fun x => x.isBeryah)
  | .davarChashuv => forbItems.filter (fun x => x.isDavarChashuv)
  | .soleMaamid   => forbItems.filter (fun x => x.isSoleMaamid)
end Seif100_101

/-! ## Compose Layer — Pure *Ta'aruvos* & *Chanan* Evaluators -/

export Seif92_1_4 (ChananOnOtherIssurimRule)
export Seif100_101 (lockedItems)

/-- Pure halachic outcome for multi-ingredient pot *Bitul b'Shishim* (SA YD 98–101). -/
inductive PotBitulOutcome where
  | noForbidden
  | belowSixtyFold (iss : Option IssurId) (tier : NormTier)
  | lockedBy (iss : Option IssurId) (tier : NormTier) (lock : Seif100_101.NonNullifiableLock)
  | einMevatlin (iss : Option IssurId)
  | bitulOk (iss : Option IssurId)
  deriving DecidableEq, Repr

/-- Pure evaluation of a multi-ingredient `CookedPot` under *Bitul b'Shishim* (SA YD 98–101).
Checks `< 60×` first (all forbidden items fail to nullify), and when `≥ 60×` attributes any
non-nullifiable lock (`Seif100_101`) strictly to `lockedItems`. -/
def evalCookedPotBitulOutcome (pot : CookedPot) : PotBitulOutcome :=
  let forbItems := pot.ingredients.filter (fun x => x.isForbidden && x.volume > 0)
  if forbItems.isEmpty then
    .noForbidden
  else
    let permV := totalPermittedVol pot.ingredients
    let forbV := totalForbiddenVol pot.ingredients
    let iss := primaryForbiddenIssur? forbItems
    let tier := strictestForbiddenTier forbItems
    if !hasSixtyFold permV forbV then
      match Seif98_99.evalRatioAndEinMevatlinOutcome tier permV forbV pot.intentionalNullification pot.ctx with
      | .belowSixtyFold t => .belowSixtyFold iss t
      | .einMevatlin      => .einMevatlin iss
      | .bitulOk          => .bitulOk iss
    else
      match Seif100_101.detectLock forbItems with
      | some lock =>
        let locked := lockedItems forbItems lock
        .lockedBy (primaryForbiddenIssur? locked) (strictestForbiddenTier locked) lock
      | none =>
        match Seif98_99.evalRatioAndEinMevatlinOutcome tier permV forbV pot.intentionalNullification pot.ctx with
        | .belowSixtyFold t => .belowSixtyFold iss t
        | .einMevatlin      => .einMevatlin iss
        | .bitulOk          => .bitulOk iss

/-- Pure functional entrypoint for multi-ingredient pot *Bitul b'Shishim* (SA YD 98–101). -/
def evalPotBitulOutcome
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) : PotBitulOutcome :=
  evalCookedPotBitulOutcome ⟨pot, intentional, ctx⟩

/-- Effective forbidden volume for the rest of the pot in a YD 92:1–4 *Chanan* drop scenario. -/
def effectiveForbiddenVolForPot
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : Nat :=
  Seif92_1_4.effectiveForbiddenVol sc

/-- Pure evaluation of the **hit piece itself** in a YD 92:1–4 drop scenario. -/
def evalChananHitPieceOutcome (sc : ChananDropScenario) : ChananOutcome :=
  Seif92_1_4.evalHitPieceOutcome sc

/-- Pure evaluation of the **rest of the pot** in a YD 92:1–4 *Chanan* drop scenario. -/
def evalChananRestOfPotOutcome
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : ChananOutcome :=
  Seif92_1_4.evalRestOfPotOutcome sc

end HalachaLib.YorehDeah.Taaruvos
