import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.NatBarNat` — Shulchan Aruch Yoreh De'ah Simanim 95–96, 103

Pure, human-auditable halachic specification for utensil-mediated flavor absorption (*Bliyos*),
*Nosen Ta'am Bar Nosen Ta'am (Nat bar Nat)*, *Davar Charif*, and *Eino Ben Yomo* (*Nat Lifgam*)
(SA & Rema YD 95:1–2, 96:1–4, 103:5–6). Pure types, atomic *machlokes* typeclasses, and Rule A
exhaustive rules ONLY—zero string literals, zero citation prose (`Text/YorehDeah/NatBarNat.lean`),
and zero proofs (`Proofs/YorehDeah/NatBarNat.lean`).
-/

namespace HalachaLib.YorehDeah.NatBarNat

open HalachaLib

/-! ## Shared Domain Vocabulary (Flavor Status, Utensil State & Transferred Flavor) -/

/-- The halachic flavor category absorbed inside a utensil or carried by a food. -/
inductive FlavorKind where
  | pareve
  | meat
  | dairy
  | nonKosherIssur (issur : IssurId)
  deriving DecidableEq, Repr

/-- Alias matching cross-module vocabulary (`FlavorStatus` = `FlavorKind`). -/
abbrev FlavorStatus := FlavorKind

/-- Whether two `FlavorKind`s conflict as *Basar B'Chalav* (`meat` vs. `dairy`).
Exhaustive over all 16 combinations (zero wildcards). -/
def FlavorKind.conflictsBasarBeChalav : FlavorKind → FlavorKind → Bool
  | .meat, .dairy  => true
  | .dairy, .meat  => true
  | .pareve, .pareve | .pareve, .meat | .pareve, .dairy | .pareve, .nonKosherIssur _ => false
  | .meat, .pareve | .meat, .meat | .meat, .nonKosherIssur _ => false
  | .dairy, .pareve | .dairy, .dairy | .dairy, .nonKosherIssur _ => false
  | .nonKosherIssur _, .pareve | .nonKosherIssur _, .meat
  | .nonKosherIssur _, .dairy | .nonKosherIssur _, .nonKosherIssur _ => false

/-- A cooking utensil (*Kli*) with its absorbed *bliyos* state. -/
structure Utensil where
  absorbed : FlavorKind
  benYomo : Bool                -- used hot within 24 hours (`true`) vs. >24h (`false` = *Eino Ben Yomo*)
  hasActualResidueBein : Bool   -- `true` if visibly dirty (*b'ein*), `false` if clean
  deriving DecidableEq, Repr

/-- Effective flavor state acquired by a pareve food after being cooked hot in a `Utensil`. -/
inductive TransferredFlavor where
  | none                                         -- completely pareve
  | directResidue (kind : FlavorKind)            -- actual *b'ein* residue (NOT Nat bar Nat!)
  | fullDegreeFromCharif (kind : FlavorKind)     -- YD 96: *charif* upgrades transfer to full taste
  | secondDegreeNatBarNat (kind : FlavorKind)    -- YD 95: clean *benYomo* pot → pareve food (*Nat bar Nat*)
  | lifgamStale (kind : FlavorKind)              -- YD 103:5: *Eino Ben Yomo* (*Nat Lifgam*)
  deriving DecidableEq, Repr

/-- Pure halachic outcome for SA & Rema YD 95–96, 103 *Nat bar Nat* evaluation (citations attached in `Text/`). -/
inductive NatBarNatOutcome where
  | nonKosherCompanion (iss : IssurId)
  | pareveNoConflict
  | directResidueIssur (iss : IssurId)
  | directResidueBbcCooked
  | directResidueBbcCold
  | charifIssur (iss : IssurId)
  | charifBenYomoBbcCooked
  | charifBenYomoBbcCold
  | charifEinoBenYomoBbc
  | secondDegreeDissura (iss : IssurId)
  | secondDegreeDheteiraBdieved
  | secondDegreeDheteiraMechaberLchatchila
  | secondDegreeDheteiraRemaLchatchila
  | lifgamIssurBdieved (iss : IssurId)
  | lifgamIssurLchatchila (iss : IssurId)
  | lifgamBbcPermitted
  deriving DecidableEq, Repr

/-! ## Isolated Se'if Micro-Modules (SA & Rema YD 95–96, 103) -/

namespace Seif95_1_2
/-! ### Se'if 95:1–2 — *Nat bar Nat d'Heteira* vs. *d'Issura* & Direct Residue *B'Ein*
> **שולחן ערוך יורה דעה צה:א:** דגים שנתבשלו או שנצלו בקדירה של בשר רחוצה יפה שאין שום שומן דבוק בה מותר לאכלם בכותח משום דהוי נותן טעם בר נותן טעם דהיתירא ואם לא היתה רחוצה יפה אם יש בממש שעל פני הקדירה יותר מאחד בששים בדגים אסור לאכלם בכותח:
> **צה:ב:** ביצה שנתבשלה במים בקדירה חולבת מותר לתת אותה בתוך התרנגולת אפילו לכתחלה...
> **הגה (רמ"א):** ויש מחמירים בצלייה ובישול לאסור נותן טעם בר נותן טעם... והמנהג לאסור לכתחילה ובדיעבד מותר בכל ענין... וכן אם היה הכלי שנתבשלו או נצלו בו לפגם שלא היה בן יומו נוהגין היתר לכתחילה לאכלן עם המין השני. וכל זה כשהמאכל אינו דבר חריף אבל אם היה דבר חריף כגון שבשלו דברים חריפים בכלי של בשר אפילו אינו בן יומו... אוסר אפילו בדיעבד... -/

/-- Dispute F (SA YD 95:1–2 Mechaber vs. Rema): Is *Nat bar Nat d'Heteira*
permitted *l'chatchila* to eat with the opposite food type?
- `true`  (Mechaber / Sefard): Permitted even *l'chatchila*.
- `false` (Rema / Ashkenaz): Forbidden *l'chatchila*, permitted *b'dieved*. -/
class NatBarNatLchatchilaRule where
  permitsLchatchila : Bool

/-- Pure evaluation of direct meat/dairy residue *b'ein* conflicting with companion food (SA YD 95:1 & 87:1). -/
def evalDirectResidueBbcConflictOutcome (cookedWithCompanion : Bool) : NatBarNatOutcome :=
  if cookedWithCompanion then .directResidueBbcCooked else .directResidueBbcCold

/-- Pure evaluation of conflicting *Nat bar Nat d'Heteira* (clean *Ben Yomo* meat/dairy pot, non-charif). -/
def evalSecondDegreeConflictOutcome
    [natRule : NatBarNatLchatchilaRule] (ctx : RulingContext) : NatBarNatOutcome :=
  match ctx with
  | .bdieved => .secondDegreeDheteiraBdieved
  | .lchatchila =>
    if natRule.permitsLchatchila then
      .secondDegreeDheteiraMechaberLchatchila
    else
      .secondDegreeDheteiraRemaLchatchila
end Seif95_1_2

namespace Seif96
/-! ### Se'if 96 — *Davar Charif* (Sharp/Pungent Food Breaking *Nat bar Nat* & Rejuvenating *Eino Ben Yomo*)
> **שולחן ערוך יורה דעה צו:א:** צנון או סילקא שחתכם בסכין של בשר בן יומו או שאינו מקונח אסור לאכלם בחלב... ויש אומרים דהוא הדין לאינו בן יומו והוא מקונח...
> **צו:ג:** תבלין שנדוכו במדוכה של בשר בן יומו אסור לאכלם בחלב. (ויש אומרים אפילו אינו בן יומו): -/

/-- Dispute G (SA YD 96 & 103:6): Does a sharp/pungent food (*Davar Charif*) rejuvenate
the stale absorbed taste of an *Eino Ben Yomo* (>24h) utensil back to full favorable taste?
- `true`  (Rema / Ashkenaz): Yes — *achulei m'chalyah l'shvach*.
- `false` (Mechaber / Sefard): No — *Eino Ben Yomo* remains *Nat Lifgam*. -/
class CharifRejuvenatesEinoBenYomoRule where
  rejuvenatesStaleTaste : Bool

/-- Pure evaluation of a *Davar Charif* meat/dairy flavor conflict (Rema YD 95:2 / YD 96:4 / YD 103:6). -/
def evalCharifMeatDairyConflictOutcome (benYomo cookedWithCompanion : Bool) : NatBarNatOutcome :=
  if benYomo then
    if cookedWithCompanion then .charifBenYomoBbcCooked else .charifBenYomoBbcCold
  else
    .charifEinoBenYomoBbc
end Seif96

namespace Seif103_5_6
/-! ### Se'if 103:5–6 — *Eino Ben Yomo* (*Nat Lifgam*) 24-Hour Rule & *Charif* Rejuvenation
> **שולחן ערוך יורה דעה קג:ה:** כל קדירה שאינה בת יומא חשיבה טעמה לפגם ואינה אוסרת ונקראת בת יומא כל זמן שלא שהתה מעת לעת אחר שנתבשל בה האיסור וכיון שעבר עליה מעת לעת אחר שנתבשל בה האיסור אינה נקראת בת יומא ואם בישל בה כשאינה בת יומא התבשיל מותר דהוי נותן טעם לפגם והוא שתהיה מודחת שלא יהא שומן על פניה שאם לא הדיחה אוסר...
> **קג:ו:** יש מי שאומר שאם שמו פלפלין בקדרה של איסור שאינה בת יומא הכל אסור דחורפיה משויא ליה לשבח (הכרעת עצמו בב"י): -/

/-- Classify the `TransferredFlavor` absorbed from a non-pareve utensil (YD 95, 96, 103:5–6). -/
def classifyNonPareveTransfer
    [charifRule : Seif96.CharifRejuvenatesEinoBenYomoRule]
    (kind : FlavorKind) (benYomo hasResidue isCharif : Bool) : TransferredFlavor :=
  if hasResidue then
    .directResidue kind
  else if benYomo then
    if isCharif then .fullDegreeFromCharif kind
    else .secondDegreeNatBarNat kind
  else if isCharif && charifRule.rejuvenatesStaleTaste then
    .fullDegreeFromCharif kind
  else
    .lifgamStale kind

/-- Step 1 of the kitchen pipeline: Compute the `TransferredFlavor` absorbed by a
pareve food (`isCharif`) when cooked hot inside `pot : Utensil` (exhaustive over `FlavorKind`). -/
def classifyUtensilTransfer
    [Seif96.CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (isCharif : Bool) : TransferredFlavor :=
  match pot.absorbed with
  | .pareve => .none
  | .meat =>
    classifyNonPareveTransfer .meat pot.benYomo pot.hasActualResidueBein isCharif
  | .dairy =>
    classifyNonPareveTransfer .dairy pot.benYomo pot.hasActualResidueBein isCharif
  | .nonKosherIssur iss =>
    classifyNonPareveTransfer (.nonKosherIssur iss) pot.benYomo pot.hasActualResidueBein isCharif

/-- Pure evaluation of stale *Nat Lifgam* flavor from an *Eino Ben Yomo* non-kosher utensil (SA YD 103:5). -/
def evalLifgamIssurOutcome (iss : IssurId) (ctx : RulingContext) : NatBarNatOutcome :=
  match ctx with
  | .bdieved    => .lifgamIssurBdieved iss
  | .lchatchila => .lifgamIssurLchatchila iss
end Seif103_5_6

/-! ## Compose Layer — *Shita* Bundle & Pure Utensil Pipeline Evaluators -/

export Seif95_1_2 (NatBarNatLchatchilaRule)
export Seif96 (CharifRejuvenatesEinoBenYomoRule)

/-- Bundled configuration for the two Nat-bar-Nat / Charif disputes. -/
structure ShitaNatBarNat where
  natBarNatLchatchila : NatBarNatLchatchilaRule
  charifEinoBenYomo   : CharifRejuvenatesEinoBenYomoRule

/-- Step 1 of the kitchen pipeline: Compute the `TransferredFlavor` absorbed by a
pareve food (`isCharif`) when cooked hot inside `pot : Utensil`. -/
def cookPareveInUtensil
    [CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (isCharif : Bool) : TransferredFlavor :=
  Seif103_5_6.classifyUtensilTransfer pot isCharif

/-- Step 2 of the kitchen pipeline (pure outcome): Evaluate consuming that cooked pareve food
alongside (`cookedWithCompanion = false`) or cooked together with (`cookedWithCompanion = true`)
a `companion : FlavorKind` in context `ctx : RulingContext` (Rule A exhaustive, zero wildcards). -/
def evalEatCookedPareveWithOutcome
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (ctx : RulingContext)
    (cookedWithCompanion : Bool := false) : NatBarNatOutcome :=
  match companion with
  | .nonKosherIssur iss => .nonKosherCompanion iss
  | .pareve | .meat | .dairy =>
    match cookPareveInUtensil pot isCharif with
    | .none => .pareveNoConflict
    | .directResidue (.nonKosherIssur iss) => .directResidueIssur iss
    | .directResidue .pareve => .pareveNoConflict
    | .directResidue .meat =>
      if FlavorKind.conflictsBasarBeChalav .meat companion then
        Seif95_1_2.evalDirectResidueBbcConflictOutcome cookedWithCompanion
      else
        .pareveNoConflict
    | .directResidue .dairy =>
      if FlavorKind.conflictsBasarBeChalav .dairy companion then
        Seif95_1_2.evalDirectResidueBbcConflictOutcome cookedWithCompanion
      else
        .pareveNoConflict
    | .fullDegreeFromCharif (.nonKosherIssur iss) => .charifIssur iss
    | .fullDegreeFromCharif .pareve => .pareveNoConflict
    | .fullDegreeFromCharif .meat =>
      if FlavorKind.conflictsBasarBeChalav .meat companion then
        Seif96.evalCharifMeatDairyConflictOutcome pot.benYomo cookedWithCompanion
      else
        .pareveNoConflict
    | .fullDegreeFromCharif .dairy =>
      if FlavorKind.conflictsBasarBeChalav .dairy companion then
        Seif96.evalCharifMeatDairyConflictOutcome pot.benYomo cookedWithCompanion
      else
        .pareveNoConflict
    | .secondDegreeNatBarNat (.nonKosherIssur iss) => .secondDegreeDissura iss
    | .secondDegreeNatBarNat .pareve => .pareveNoConflict
    | .secondDegreeNatBarNat .meat =>
      if FlavorKind.conflictsBasarBeChalav .meat companion then
        Seif95_1_2.evalSecondDegreeConflictOutcome ctx
      else
        .pareveNoConflict
    | .secondDegreeNatBarNat .dairy =>
      if FlavorKind.conflictsBasarBeChalav .dairy companion then
        Seif95_1_2.evalSecondDegreeConflictOutcome ctx
      else
        .pareveNoConflict
    | .lifgamStale (.nonKosherIssur iss) =>
      Seif103_5_6.evalLifgamIssurOutcome iss ctx
    | .lifgamStale .pareve => .pareveNoConflict
    | .lifgamStale .meat =>
      if FlavorKind.conflictsBasarBeChalav .meat companion then
        .lifgamBbcPermitted
      else
        .pareveNoConflict
    | .lifgamStale .dairy =>
      if FlavorKind.conflictsBasarBeChalav .dairy companion then
        .lifgamBbcPermitted
      else
        .pareveNoConflict

end HalachaLib.YorehDeah.NatBarNat
