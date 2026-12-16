import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.YorehDeah.NatBarNat` — Multi-Hop Utensil Flavor Transfer (SA YD 95–96, 103)

Structured **1 se'if = 1 Lean function** with verbatim Hebrew *Shulchan Aruch* & *Rema*
text directly above every se'if:
- [`seif_95_1_dirtyPotResidue`] — SA YD 95:1 (actual *b'ein* residue in utensil with exact 60× check)
- [`seif_95_1_natBarNatDIssura`] — SA YD 95:1 & 98:4 (*Nat bar Nat d'Issura* in *ben yomo* treif pot with 60×)
- [`seif_95_2_natBarNatDHeteira`] — SA & Rema YD 95:1–2 (*Nat bar Nat d'Heteira*, Mechaber vs. Rema *l'chatchila*)
- [`seif_96_1_and_95_2_charif`] — SA YD 96:1 & Rema YD 95:2 (*Davar Charif* in meat/dairy pot with 60× limit)
- [`seif_103_5_einoBenYomo`] — SA & Rema YD 103:5 (*Eino Ben Yomo* = *Nat Lifgam*: already-cooked food is
  `MUTAR` even when asked *l'chatchila* to eat; cooking *l'chatchila* in treif pot is forbidden *D'Rabbanan*;
  Rema 103:5 permits dirty *eino ben yomo* pot when 60× exists against the residue!)
- [`seif_103_6_charifInEinoBenYomoTreif`] — SA YD 103:6 (*Davar Charif* in *eino ben yomo* treif pot;
  Mechaber's own *hachra'ah* in Beis Yosef is stringent, with 60× limit).
-/

namespace HalachaLib.YorehDeah.NatBarNat

open HalachaLib

/-! ## 1. Flavor Ontology, Utensil State, Query Kind & Volumes -/

/-- The halachic flavor category absorbed inside a utensil or carried by a food. -/
inductive FlavorKind where
  | pareve
  | meat
  | dairy
  | nonKosherIssur (issur : IssurId)
  deriving DecidableEq, Repr

/-- Whether two `FlavorKind`s conflict as *Basar B'Chalav* (`meat` vs. `dairy`). -/
def FlavorKind.conflictsBasarBeChalav : FlavorKind → FlavorKind → Bool
  | .meat, .dairy => true
  | .dairy, .meat => true
  | _, _          => false

/-- A cooking utensil (*Kli*) with its absorbed *bliyos* state. -/
structure Utensil where
  absorbed : FlavorKind
  benYomo : Bool                -- used hot within 24 hours (`true`) vs. >24h (`false` = *Eino Ben Yomo*)
  hasActualResidueBein : Bool   -- `true` if visibly dirty (*b'ein*), `false` if clean
  deriving DecidableEq, Repr

/-- Exact halachic question being asked about the utensil cooking scenario (SA YD 103:5 & 95:2):
Separates *asking before cooking in the pot* (`cookLchatchilaInPot`) from
*eating food that was ALREADY cooked in the pot* (`eatAlreadyCookedFood`), so an
*Eino Ben Yomo* non-kosher pot permits already-cooked food (`התבשיל מותר`, SA 103:5)
while still forbidding *l'chatchila* cooking in that pot (*gezeirah atu ben yomo*)! -/
inductive UtensilQuery where
  | cookLchatchilaInPot
      -- Asking *l'chatchila* BEFORE cooking the pareve food inside `pot`.
  | eatAlreadyCookedFood (eatWithCompanionCtx : RulingContext)
      -- Food has ALREADY been cooked in `pot`!
      -- `eatWithCompanionCtx` applies ONLY to combining it with `companion`
      -- (`.lchatchila` = asking before eating with companion; `.bdieved` = already mixed).
  deriving DecidableEq, Repr

/-- Exact `Nat` volumes for *Bitul b'Shishim* in utensil cooking (SA YD 95:1, Rema 95:2,
SA YD 96:1, Rema YD 103:5). Defaults represent a small dish (`foodVol = 10`) without 60×
nullification against `residueVol = 1` or `absorbedPotVol = 1`. -/
structure UtensilCookingVols where
  foodVol : Nat := 10
  residueVol : Nat := 1
  absorbedPotVol : Nat := 1
  deriving DecidableEq, Repr

/-! ## 2. Atomic *Machlokes* Typeclasses & Dispute Metadata -/

/-- Dispute F (SA YD 95:1–2 Mechaber vs. Rema): Is *Nat bar Nat d'Heteira*
permitted *l'chatchila* to eat with the opposite food type (e.g., pareve fish
cooked in a clean `benYomo` dairy pot eaten with meat)?
- `true`  (Mechaber / Sefard): Permitted even *l'chatchila*!
- `false` (Rema / Ashkenaz): Forbidden *l'chatchila*, permitted *b'dieved*. -/
class NatBarNatLchatchilaRule where
  permitsLchatchila : Bool

/-- Dispute G (SA YD 95:2, 96:1 & 103:6): Does a sharp/pungent food (*Davar Charif*,
e.g., onion, garlic, lemon, peppers) rejuvenate the stale absorbed taste of an
*Eino Ben Yomo* (>24h) utensil back to favorable taste (*l'shvach*)?
- `true`  (Mechaber SA 103:6 own *hachra'ah* in BY; Rema YD 95:2 & 96:1): Yes — *achulei m'chalyah l'shvach*!
- `false` (Lenient Rishonim / Poskim relying on *Eino Ben Yomo = Nat Lifgam* in non-knife cases): No. -/
class CharifRejuvenatesEinoBenYomoRule where
  rejuvenatesStaleTaste : Bool

def disputeNatBarNatLchatchila : DisputeMeta :=
  { id           := "YD95:2.natBarNatLchatchila"
    title        := "Nat bar Nat d'Heteira L'Chatchila (Clean Ben Yomo Pot)"
    source       := "SA & Rema YD 95:1–2"
    trueLabel    := "Permitted even l'chatchila to eat with the opposite food type"
    trueAnchors  := ["Mechaber (SA 95:1–2)", "Rambam/Rashba", "Sefard practice"]
    falseLabel   := "Forbidden l'chatchila (permitted b'dieved if already mixed)"
    falseAnchors := ["Rema (YD 95:2)", "Tosafos/Rosh", "Ashkenaz practice"] }

def disputeCharifEinoBenYomo : DisputeMeta :=
  { id           := "YD96.charifRejuvenatesEinoBenYomo"
    title        := "Davar Charif Cooked in an Eino Ben Yomo Utensil"
    source       := "SA YD 103:6 & Rema YD 95:2 / 96:1"
    trueLabel    := "Charif rejuvenates stale bliyos back to favorable taste (l'shvach)"
    trueAnchors  := ["Mechaber (SA 103:6 — own hachra'ah in BY)", "Rema (YD 95:2 & 96:1)", "Ashkenaz practice"]
    falseLabel   := "Eino Ben Yomo remains Nat Lifgam (lenient non-knife opinions)"
    falseAnchors := ["Lenient Rishonim (Maharam/Rashba view)", "Sefardic poskim lenient on heter non-knife charif"] }

/-- Bundled configuration for the two Nat-bar-Nat / Charif disputes. -/
structure ShitaNatBarNat where
  natBarNatLchatchila : NatBarNatLchatchilaRule
  charifEinoBenYomo   : CharifRejuvenatesEinoBenYomoRule

/-! ## 3. Per-Se'if Evaluators (1 Se'if = 1 Lean Function with Verbatim Hebrew Text) -/

/-- **SA YD 95:1 — Dirty Utensil with Tangible Residue (*Mamas / B'Ein*) & 60× Check:**

> **שולחן ערוך יורה דעה צה:א:**
> "דגים שנתבשלו או שנצלו בקדירה של בשר רחוצה יפה שאין שום שומן דבוק בה מותר לאכלם בכותח
> משום דהוי נותן טעם בר נותן טעם דהיתירא ואם לא היתה רחוצה יפה אם יש בממש שעל פני הקדירה
> יותר מאחד בששים בדגים אסור לאכלם בכותח:"

Returns `some verdict` when tangible residue is NOT nullified in 60×; returns `none` when
the pot is clean OR the food has ≥ 60× against `vols.residueVol` (falling through to the
absorbed-flavor rules with `effectiveResidue = vols.residueVol`). -/
def seif_95_1_dirtyPotResidue
    (pot : Utensil)
    (companion : FlavorKind)
    (cookedWithCompanion : Bool)
    (vols : UtensilCookingVols) : Option ScopedVerdict :=
  if !pot.hasActualResidueBein then
    none
  else
    match pot.absorbed with
    | .pareve => none
    | .nonKosherIssur iss =>
      if hasSixtyFold vols.foodVol vols.residueVol then
        none
      else
        some (.applies iss .doraisa
          ⟨"SA YD 95:1 & 103:5",
           "Utensil had actual non-kosher residue (b'ein) without 60x in the food -> Assur D'Oraisa"⟩)
    | .meat | .dairy =>
      if !pot.absorbed.conflictsBasarBeChalav companion then
        none
      else if hasSixtyFold vols.foodVol vols.residueVol then
        none
      else
        let tier : NormTier := if cookedWithCompanion then .doraisa else .derabanan
        some (.applies .basarBeChalav tier
          ⟨if cookedWithCompanion then "SA YD 95:1 & 87:1" else "SA YD 95:1 & 87:1 (Cold Eating)",
           if cookedWithCompanion then
             "Utensil had actual meat/dairy residue (b'ein) without 60x cooked with opposite food -> Assur D'Oraisa"
           else
             "Utensil had actual meat/dairy residue (b'ein) without 60x eaten cold with opposite food -> Assur D'Rabbanan"⟩)

/-- **SA YD 95:1 & 98:4 — *Nat bar Nat d'Issura* (Clean *Ben Yomo* Non-Kosher Utensil) with 60×:**

> **שולחן ערוך יורה דעה צה:א:**
> "דגים שנתבשלו או שנצלו בקדירה של בשר רחוצה יפה... מותר לאכלם בכותח משום דהוי נותן טעם
> בר נותן טעם דהיתירא..." (ודווקא דהיתירא, אבל באיסור — נ"ט בר נ"ט דאיסורא אסור עד שיש ששים
> כנגד הבלוע בקדירה, שו"ע יו"ד צח:ד). -/
def seif_95_1_natBarNatDIssura
    (iss : IssurId)
    (query : UtensilQuery)
    (vols : UtensilCookingVols)
    (effectiveResidue : Nat) : ScopedVerdict :=
  if hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) then
    match query with
    | .cookLchatchilaInPot =>
      .applies iss .derabanan
        ⟨"SA YD 95:1 & 99:5",
         "Cannot deliberately cook l'chatchila in a Ben Yomo non-kosher pot to nullify its flavor (Ein Mevatlin Issur L'Chatchila)"⟩
    | .eatAlreadyCookedFood _ =>
      .notApplicable iss
        ⟨"SA YD 95:1 & 98:4",
         "Food already cooked in a Ben Yomo non-kosher pot has >= 60x against absorbed bliyos (and any residue) -> batel b'shishim"⟩
  else
    .applies iss .doraisa
      ⟨"SA YD 95:1",
       "Nat bar Nat d'Issura (Ben Yomo non-kosher pot without 60x) is forbidden D'Oraisa — leniency applies only to d'Heteira"⟩

/-- **SA & Rema YD 95:2 — *Nat bar Nat d'Heteira* (Non-Charif in Clean *Ben Yomo* Meat/Dairy Pot):**

> **שולחן ערוך יורה דעה צה:ב:**
> "ביצה שנתבשלה במים בקדירה חולבת מותר לתת אותה בתוך התרנגולת אפילו לכתחלה..."
>
> **רמ"א יורה דעה צה:ב:**
> "הגה: וכל זה במקום שהקדירה מלוכלכת או שדבוק בה ממש... והמנהג לאסור לכתחילה ובדיעבד מותר
> בכל ענין... וכן אם היה הכלי שנתבשלו או נצלו בו לפגם שלא היה בן יומו נוהגין היתר לכתחילה
> לאכלן עם המין השני..." -/
def seif_95_2_natBarNatDHeteira
    [natRule : NatBarNatLchatchilaRule]
    (query : UtensilQuery) : ScopedVerdict :=
  match query with
  | .eatAlreadyCookedFood .bdieved =>
    .notApplicable .basarBeChalav
      ⟨"SA & Rema YD 95:2", "Nat bar Nat d'Heteira is permitted b'dieved L'Kuli Alma"⟩
  | .eatAlreadyCookedFood .lchatchila | .cookLchatchilaInPot =>
    if natRule.permitsLchatchila then
      .notApplicable .basarBeChalav
        ⟨"SA YD 95:1–2 (Mechaber)", "Nat bar Nat d'Heteira is permitted even l'chatchila to eat with the opposite food type"⟩
    else
      .applies .basarBeChalav .derabanan
        ⟨"Rema YD 95:2", "Ashkenaz practice forbids Nat bar Nat d'Heteira l'chatchila with the opposite food type (permitted b'dieved)"⟩

/-- **SA YD 96:1 & Rema YD 95:2 — *Davar Charif* (Sharp Food) in Meat/Dairy Pot with 60× Limit:**

> **רמ"א יורה דעה צה:ב:**
> "וכל זה כשהמאכל אינו דבר חריף אבל אם היה דבר חריף כגון שבשלו דברים חריפים בכלי של בשר
> אפילו אינו בן יומו... אם אכלו בחלב אוסר אפילו בדיעבד עד דאיכא ששים נגד הבשר הבלוע בהם:"
>
> **שולחן ערוך יורה דעה צו:א:**
> "צנון או סילקא שחתכם בסכין של בשר בן יומו או שאינו מקונח אסור לאכלם בחלב... ואם לא נטל
> מהם כדי נטילת מקום וגם לא טעמם ובשלם בחלב צריך ששים כנגד מה שנגע מהסכין בהם:" -/
def seif_96_1_and_95_2_charif
    [natRule : NatBarNatLchatchilaRule]
    (potBenYomo : Bool)
    (query : UtensilQuery)
    (cookedWithCompanion : Bool)
    (vols : UtensilCookingVols)
    (effectiveResidue : Nat) : ScopedVerdict :=
  if hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) then
    match query with
    | .cookLchatchilaInPot =>
      .applies .basarBeChalav .derabanan
        ⟨if potBenYomo then "Rema YD 95:2 / 99:5" else "SA YD 103:6 / Rema YD 95:2",
         "Cannot deliberately cook Davar Charif in a meat/dairy pot to rely on 60x nullification l'chatchila"⟩
    | .eatAlreadyCookedFood .lchatchila =>
      if potBenYomo && !natRule.permitsLchatchila then
        .applies .basarBeChalav .derabanan
          ⟨"Rema YD 95:2",
           "Even with 60x against absorbed bliyos, Rema forbids eating Ben Yomo pot food with the opposite type l'chatchila"⟩
      else
        .notApplicable .basarBeChalav
          ⟨"Rema YD 95:2 / SA YD 96:1",
           "Davar Charif has >= 60x against absorbed meat/dairy bliyos (and any residue) -> nullified"⟩
    | .eatAlreadyCookedFood .bdieved =>
      .notApplicable .basarBeChalav
        ⟨"Rema YD 95:2 / SA YD 96:1",
         "Davar Charif cooked in meat/dairy pot has >= 60x against absorbed bliyos (and any residue) -> permitted b'dieved"⟩
  else
    let tier : NormTier := if potBenYomo && cookedWithCompanion then .doraisa else .derabanan
    .applies .basarBeChalav tier
      ⟨if potBenYomo then "Rema YD 95:2 / SA YD 96:1" else "SA YD 103:6 / Rema YD 95:2 & 96:1",
       if potBenYomo then
         if cookedWithCompanion then
           "Davar Charif cooked in a Ben Yomo pot without 60x acquires full meat/dairy status; cooking with opposite food -> Assur D'Oraisa"
         else
           "Davar Charif cooked in a Ben Yomo pot without 60x acquires full meat/dairy status; eating with opposite food -> Assur D'Rabbanan"
       else
         "Davar Charif rejuvenates Eino Ben Yomo bliyos back to favorable taste (achulei m'chalyah l'shvach) without 60x -> Assur D'Rabbanan"⟩

/-- **SA & Rema YD 103:5 — *Eino Ben Yomo* (>24h Utensil = *Nat Lifgam*) & Rema's 60× Residue Rule:**

> **שולחן ערוך יורה דעה קג:ה:**
> "כל קדירה שאינה בת יומא חשיבה טעמה לפגם ואינה אוסרת... ואם בישל בה כשאינה בת יומא
> התבשיל מותר דהוי נותן טעם לפגם והוא שתהיה מודחת שלא יהא שומן על פניה שאם לא הדיחה אוסר..."
>
> **רמ"א יורה דעה קג:ה:**
> "הגה: ואם יש ס' נגד מה שדבוק עליו לכולי עלמא שרי מאחר דהקדירה אינה בת יומא והכי נהוג:"

Crucially, once food has **already been cooked** in a clean (or 60×-nullified residue)
*Eino Ben Yomo* non-kosher pot (`query = .eatAlreadyCookedFood _`), the food is **`MUTAR`**
(`התבשיל מותר`) — only cooking *l'chatchila* (`cookLchatchilaInPot`) is forbidden *D'Rabbanan*! -/
def seif_103_5_einoBenYomo
    (pot : Utensil)
    (query : UtensilQuery) : ScopedVerdict :=
  match pot.absorbed with
  | .nonKosherIssur iss =>
    match query with
    | .cookLchatchilaInPot =>
      .applies iss .derabanan
        ⟨"SA YD 103:5 / 93:1",
         "Cooking l'chatchila in an Eino Ben Yomo non-kosher pot is forbidden D'Rabbanan (gezeirah atu Ben Yomo)"⟩
    | .eatAlreadyCookedFood _ =>
      .notApplicable iss
        ⟨if pot.hasActualResidueBein then "Rema YD 103:5" else "SA YD 103:5",
         if pot.hasActualResidueBein then
           "Eino Ben Yomo non-kosher pot with >= 60x against tangible residue -> permitted L'Kuli Alma (Rema 103:5)"
         else
           "Food already cooked in a clean Eino Ben Yomo non-kosher pot imparts stale flavor (Nat Lifgam) -> התבשיל מותר (SA 103:5)"⟩
  | .pareve =>
    .notApplicable .basarBeChalav
      ⟨"SA YD 95:2", "Pareve utensil has no flavor conflict"⟩
  | .meat | .dairy =>
    .notApplicable .basarBeChalav
      ⟨if pot.hasActualResidueBein then "Rema YD 103:5 & 95:2" else "SA & Rema YD 95:2 & 103:5",
       if pot.hasActualResidueBein then
         "Eino Ben Yomo meat/dairy pot with >= 60x against residue imparts stale taste (Nat Lifgam) -> permitted"
       else
         "Clean Eino Ben Yomo meat/dairy pot imparts stale taste (Nat Lifgam) -> pareve food permitted even l'chatchila with opposite type"⟩

/-- **SA YD 103:6 — *Davar Charif* in an *Eino Ben Yomo* Non-Kosher Utensil:**

> **שולחן ערוך יורה דעה קג:ו:**
> "יש מי שאומר שאם שמו פלפלין בקדרה של איסור שאינה בת יומא הכל אסור דחורפיה משויא ליה
> לשבח (הכרעת עצמו בב"י):"

Note that this is the Mechaber's **own *hachra'ah*** in the Beis Yosef (stringent!).
When 60× exists against the absorbed flavor (plus any residue), already-cooked food is nullified. -/
def seif_103_6_charifInEinoBenYomoTreif
    (iss : IssurId)
    (query : UtensilQuery)
    (vols : UtensilCookingVols)
    (effectiveResidue : Nat) : ScopedVerdict :=
  if hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) then
    match query with
    | .cookLchatchilaInPot =>
      .applies iss .derabanan
        ⟨"SA YD 103:5–6 / 99:5",
         "Cannot deliberately cook Davar Charif l'chatchila in an Eino Ben Yomo non-kosher pot (gezeirah atu Ben Yomo / Ein Mevatlin)"⟩
    | .eatAlreadyCookedFood _ =>
      .notApplicable iss
        ⟨"SA YD 103:6 & 98:4",
         "Davar Charif already cooked in an Eino Ben Yomo non-kosher pot has >= 60x against absorbed bliyos -> batel b'shishim"⟩
  else
    .applies iss .doraisa
      ⟨"SA YD 103:6",
       "Davar Charif in an Eino Ben Yomo non-kosher pot rejuvenates stale bliyos (achulei m'chalyah l'shvach) without 60x -> Assur D'Oraisa (Mechaber BY & Rema)"⟩

/-! ## 4. Composed Multi-Hop Utensil Pipeline & Trace-Guided `DisputeTree` -/

/-- Helper: When `pot.hasActualResidueBein = true` and `query = .cookLchatchilaInPot`,
even if 60× would nullify the residue *b'dieved*, one may not deliberately cook in a
dirty pot to nullify a conflicting/treif residue *l'chatchila* (SA YD 95:1 / 99:5). -/
private def enforceDirtyLchatchilaBan
    (pot : Utensil)
    (companion : FlavorKind)
    (query : UtensilQuery)
    (v : ScopedVerdict) : ScopedVerdict :=
  if !pot.hasActualResidueBein then
    v
  else
    match query, v with
    | .cookLchatchilaInPot, .notApplicable _ _ =>
      match pot.absorbed with
      | .nonKosherIssur iss =>
        .applies iss .derabanan
          ⟨"SA YD 95:1 & 99:5",
           "Cannot deliberately cook l'chatchila in a dirty non-kosher pot to nullify residue (Ein Mevatlin)"⟩
      | .meat | .dairy =>
        if pot.absorbed.conflictsBasarBeChalav companion then
          .applies .basarBeChalav .derabanan
            ⟨"SA YD 95:1 & 99:5",
             "Cannot deliberately cook l'chatchila in a dirty meat/dairy pot to nullify conflicting residue (Ein Mevatlin)"⟩
        else
          v
      | .pareve => v
    | _, _ => v

/-- Full multi-hop utensil cooking & consumption evaluator composing the per-se'if
functions (`seif_95_1_dirtyPotResidue`, `seif_95_1_natBarNatDIssura`,
`seif_95_2_natBarNatDHeteira`, `seif_96_1_and_95_2_charif`, `seif_103_5_einoBenYomo`,
`seif_103_6_charifInEinoBenYomoTreif`).

Safety & Halachic Fidelity Guarantees:
1. If `companion = .nonKosherIssur iss`, eating is ALWAYS `ASSUR (D'Oraisa)`.
2. Kosher meat/dairy eaten cold (`cookedWithCompanion = false`) NEVER exceeds `D'Rabbanan`.
3. Already-cooked food in a clean *Eino Ben Yomo* treif pot is ALWAYS `MUTAR` (SA 103:5).
4. Exact 60× limits apply to dirty residue (SA 95:1, Rema 103:5), *Davar Charif* (Rema 95:2 /
   SA 96:1), and absorbed *ben yomo* treif taste (SA 95:1 / 98:4). -/
def evalEatCookedPareveWith
    [natRule : NatBarNatLchatchilaRule]
    [charifRule : CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (query : UtensilQuery)
    (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) : ScopedVerdict :=
  match companion with
  | .nonKosherIssur iss =>
    .applies iss .doraisa
      ⟨"Vayikra 11 / SA YD 79", "Consuming food alongside or cooked with a non-kosher companion is Assur D'Oraisa"⟩
  | .pareve | .meat | .dairy =>
    match pot.absorbed with
    | .pareve =>
      .notApplicable .basarBeChalav
        ⟨"SA YD 95", "Cooked in a pareve utensil; food remains completely pareve"⟩
    | .nonKosherIssur iss =>
      match seif_95_1_dirtyPotResidue pot companion cookedWithCompanion vols with
      | some v => v
      | none =>
        let effRes := if pot.hasActualResidueBein then vols.residueVol else 0
        let base :=
          if pot.benYomo then
            seif_95_1_natBarNatDIssura iss query vols effRes
          else if isCharif && charifRule.rejuvenatesStaleTaste then
            seif_103_6_charifInEinoBenYomoTreif iss query vols effRes
          else
            seif_103_5_einoBenYomo pot query
        enforceDirtyLchatchilaBan pot companion query base
    | .meat | .dairy =>
      if !pot.absorbed.conflictsBasarBeChalav companion then
        .notApplicable .basarBeChalav
          ⟨"SA YD 95", "Utensil flavor does not conflict with companion food"⟩
      else
        match seif_95_1_dirtyPotResidue pot companion cookedWithCompanion vols with
        | some v => v
        | none =>
          let effRes := if pot.hasActualResidueBein then vols.residueVol else 0
          let base :=
            if pot.benYomo then
              if isCharif then
                seif_96_1_and_95_2_charif true query cookedWithCompanion vols effRes
              else
                seif_95_2_natBarNatDHeteira query
            else if isCharif && charifRule.rejuvenatesStaleTaste then
              seif_96_1_and_95_2_charif false query cookedWithCompanion vols effRes
            else
              seif_103_5_einoBenYomo pot query
          enforceDirtyLchatchilaBan pot companion query base

/-- Map a `ShitaNatBarNat` bundle to a dispute valuation `String → Bool`. -/
def ShitaNatBarNat.toValuation (s : ShitaNatBarNat) (id : String) : Bool :=
  if id == disputeNatBarNatLchatchila.id then s.natBarNatLchatchila.permitsLchatchila
  else if id == disputeCharifEinoBenYomo.id then s.charifEinoBenYomo.rejuvenatesStaleTaste
  else false

/-- Trace-guided `DisputeTree` evaluator for the multi-hop utensil pipeline.
Queries ONLY the single dispute axis actually reached by control flow (0 branches on
settled paths, at most 1 branch on contested paths — zero `allCfgs` enumeration!). -/
def evalEatCookedPareveWithTree
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (query : UtensilQuery)
    (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) : DisputeTree ScopedVerdict :=
  match companion with
  | .nonKosherIssur _ =>
    .leaf (letI : NatBarNatLchatchilaRule := ⟨true⟩
           letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
           evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)
  | .pareve | .meat | .dairy =>
    match pot.absorbed with
    | .pareve =>
      .leaf (letI : NatBarNatLchatchilaRule := ⟨true⟩
             letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
             evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)
    | .nonKosherIssur _ =>
      if (seif_95_1_dirtyPotResidue pot companion cookedWithCompanion vols).isNone &&
         !pot.benYomo && isCharif then do
        let rej ← DisputeTree.ask disputeCharifEinoBenYomo
        letI : NatBarNatLchatchilaRule := ⟨true⟩
        letI : CharifRejuvenatesEinoBenYomoRule := ⟨rej⟩
        pure (evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)
      else
        .leaf (letI : NatBarNatLchatchilaRule := ⟨true⟩
               letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
               evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)
    | .meat | .dairy =>
      if pot.absorbed.conflictsBasarBeChalav companion &&
         (seif_95_1_dirtyPotResidue pot companion cookedWithCompanion vols).isNone then
        if !pot.benYomo && isCharif then do
          let rej ← DisputeTree.ask disputeCharifEinoBenYomo
          letI : NatBarNatLchatchilaRule := ⟨true⟩
          letI : CharifRejuvenatesEinoBenYomoRule := ⟨rej⟩
          pure (evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)
        else if pot.benYomo &&
                ((!isCharif && (query == .cookLchatchilaInPot || query == .eatAlreadyCookedFood .lchatchila)) ||
                 (isCharif && query == .eatAlreadyCookedFood .lchatchila &&
                  hasSixtyFold vols.foodVol ((if pot.hasActualResidueBein then vols.residueVol else 0) + vols.absorbedPotVol))) then do
          let perm ← DisputeTree.ask disputeNatBarNatLchatchila
          letI : NatBarNatLchatchilaRule := ⟨perm⟩
          letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
          pure (evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)
        else
          .leaf (letI : NatBarNatLchatchilaRule := ⟨true⟩
                 letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
                 evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)
      else
        .leaf (letI : NatBarNatLchatchilaRule := ⟨true⟩
               letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
               evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols)

/-- **Exact Trace Equivalence Theorem (`NatBarNat`):**
Evaluating `evalEatCookedPareveWithTree` under ANY valuation `v` yields the
exact same `ScopedVerdict` as `evalEatCookedPareveWith` under those two rules. -/
theorem evalEatCookedPareveWithTree_eval
    (pot : Utensil) (isCharif : Bool) (companion : FlavorKind)
    (query : UtensilQuery) (cookedWithCompanion : Bool) (vols : UtensilCookingVols)
    (v : String → Bool) :
    (evalEatCookedPareveWithTree pot isCharif companion query cookedWithCompanion vols).eval v =
      (letI : NatBarNatLchatchilaRule := ⟨v disputeNatBarNatLchatchila.id⟩
       letI : CharifRejuvenatesEinoBenYomoRule := ⟨v disputeCharifEinoBenYomo.id⟩
       evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols) := by
  rcases pot with ⟨abs, byo, dirty⟩
  cases companion with
  | nonKosherIssur iss =>
    simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith]
  | pareve | meat | dairy =>
    cases abs with
    | pareve =>
      simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith]
    | nonKosherIssur iss =>
      cases dirty
      · cases byo
        · cases isCharif
          · simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue]
          · cases h_cr : v disputeCharifEinoBenYomo.id <;>
              simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                    Bind.bind, Pure.pure, h_cr]
        · simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue]
      · cases h_res : hasSixtyFold vols.foodVol vols.residueVol
        · simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue, h_res]
        · cases byo
          · cases isCharif
            · simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue, h_res]
            · cases h_cr : v disputeCharifEinoBenYomo.id <;>
                simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                      Bind.bind, Pure.pure, h_res, h_cr]
          · simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue, h_res]
    | meat | dairy =>
      first
      | (simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, FlavorKind.conflictsBasarBeChalav]; done)
      | (cases dirty
         · cases byo
           · cases isCharif
             · simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                     FlavorKind.conflictsBasarBeChalav]
             · cases h_cr : v disputeCharifEinoBenYomo.id <;>
                 simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                       seif_96_1_and_95_2_charif, FlavorKind.conflictsBasarBeChalav,
                       Bind.bind, Pure.pure, h_cr]
           · cases isCharif
             · cases query with
               | cookLchatchilaInPot =>
                 cases h_nr : v disputeNatBarNatLchatchila.id <;>
                   simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                         seif_95_2_natBarNatDHeteira, FlavorKind.conflictsBasarBeChalav,
                         Bind.bind, Pure.pure, h_nr]
               | eatAlreadyCookedFood ctx =>
                 cases ctx <;> cases h_nr : v disputeNatBarNatLchatchila.id <;>
                   simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                         seif_95_2_natBarNatDHeteira, FlavorKind.conflictsBasarBeChalav,
                         Bind.bind, Pure.pure, h_nr]
             · cases query with
               | cookLchatchilaInPot =>
                 cases h_sf0 : hasSixtyFold vols.foodVol vols.absorbedPotVol <;>
                   simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                         seif_96_1_and_95_2_charif, FlavorKind.conflictsBasarBeChalav, h_sf0]
               | eatAlreadyCookedFood ctx =>
                 cases ctx
                 · cases h_sf0 : hasSixtyFold vols.foodVol vols.absorbedPotVol <;>
                     cases h_nr : v disputeNatBarNatLchatchila.id <;>
                     simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                           seif_96_1_and_95_2_charif, FlavorKind.conflictsBasarBeChalav,
                           Bind.bind, Pure.pure, h_sf0, h_nr]
                 · cases h_sf0 : hasSixtyFold vols.foodVol vols.absorbedPotVol <;>
                     simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                           seif_96_1_and_95_2_charif, FlavorKind.conflictsBasarBeChalav, h_sf0]
         · cases h_res : hasSixtyFold vols.foodVol vols.residueVol
           · simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                   FlavorKind.conflictsBasarBeChalav, h_res]
           · cases byo
             · cases isCharif
               · simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                       FlavorKind.conflictsBasarBeChalav, h_res]
               · cases h_cr : v disputeCharifEinoBenYomo.id <;>
                   simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                         seif_96_1_and_95_2_charif, FlavorKind.conflictsBasarBeChalav,
                         Bind.bind, Pure.pure, h_res, h_cr]
             · cases isCharif
               · cases query with
                 | cookLchatchilaInPot =>
                   cases h_nr : v disputeNatBarNatLchatchila.id <;>
                     simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                           seif_95_2_natBarNatDHeteira, FlavorKind.conflictsBasarBeChalav,
                           Bind.bind, Pure.pure, h_res, h_nr]
                 | eatAlreadyCookedFood ctx =>
                   cases ctx <;> cases h_nr : v disputeNatBarNatLchatchila.id <;>
                     simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                           seif_95_2_natBarNatDHeteira, FlavorKind.conflictsBasarBeChalav,
                           Bind.bind, Pure.pure, h_res, h_nr]
               · cases query with
                 | cookLchatchilaInPot =>
                   cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol) <;>
                     simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                           seif_96_1_and_95_2_charif, FlavorKind.conflictsBasarBeChalav, h_res, h_sf]
                 | eatAlreadyCookedFood ctx =>
                   cases ctx
                   · cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol) <;>
                       cases h_nr : v disputeNatBarNatLchatchila.id <;>
                       simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                             seif_96_1_and_95_2_charif, FlavorKind.conflictsBasarBeChalav,
                             Bind.bind, Pure.pure, h_res, h_sf, h_nr]
                   · cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol) <;>
                       simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, seif_95_1_dirtyPotResidue,
                             seif_96_1_and_95_2_charif, FlavorKind.conflictsBasarBeChalav, h_res, h_sf])

/-- Primary dispute-driven `HalachicResolution` for the multi-hop utensil pipeline
(trace-guided via `DisputeTree`: zero `allCfgs` enumeration!). -/
def evalNatBarNatResolution
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (query : UtensilQuery)
    (cookedWithCompanion : Bool := false)
    (vols : UtensilCookingVols := {}) : HalachicResolution :=
  (combineVerdictTrees
    [evalEatCookedPareveWithTree pot isCharif companion query cookedWithCompanion vols]).toResolution

/-- **Non-Empty Receipts Theorem (`NatBarNat`):**
Every position returned by `evalNatBarNatResolution` carries at least one citation receipt. -/
theorem evalNatBarNatResolution_nonempty_receipts
    (pot : Utensil) (isCharif : Bool) (companion : FlavorKind)
    (query : UtensilQuery) (cookedWithCompanion : Bool) (vols : UtensilCookingVols)
    (pos : HalachicPosition)
    (h_mem : pos ∈ (evalNatBarNatResolution pot isCharif companion query cookedWithCompanion vols).positions) :
    pos.result.receipts ≠ [] := by
  exact combineVerdictTrees_nonempty_receipts
    [evalEatCookedPareveWithTree pot isCharif companion query cookedWithCompanion vols]
    (by simp) pos h_mem

/-- **Universal *L'Kuli Alma* Outcome Theorem (`NatBarNat`):**
Whenever `evalNatBarNatResolution` is *L'Kuli Alma*, BOTH `ruling` and
`posekBoundaries` are mathematically guaranteed identical across EVERY
`s1, s2 : ShitaNatBarNat`! -/
theorem evalNatBarNatResolution_kuliAlma_universal_outcome
    (pot : Utensil) (isCharif : Bool) (companion : FlavorKind)
    (query : UtensilQuery) (cookedWithCompanion : Bool) (vols : UtensilCookingVols)
    (h_kuli : (evalNatBarNatResolution pot isCharif companion query cookedWithCompanion vols).isKuliAlma = true)
    (s1 s2 : ShitaNatBarNat) :
    (letI := s1.natBarNatLchatchila; letI := s1.charifEinoBenYomo
     combineVerdicts [evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols]).outcomeKey =
    (letI := s2.natBarNatLchatchila; letI := s2.charifEinoBenYomo
     combineVerdicts [evalEatCookedPareveWith pot isCharif companion query cookedWithCompanion vols]).outcomeKey := by
  have h1 := combineVerdictTrees_eval_outcomeKey s1.toValuation
    [evalEatCookedPareveWithTree pot isCharif companion query cookedWithCompanion vols]
  have h2 := combineVerdictTrees_eval_outcomeKey s2.toValuation
    [evalEatCookedPareveWithTree pot isCharif companion query cookedWithCompanion vols]
  have hu := DisputeTree.toResolution_kuliAlma_universal_outcome
    (combineVerdictTrees [evalEatCookedPareveWithTree pot isCharif companion query cookedWithCompanion vols])
    h_kuli s1.toValuation s2.toValuation
  simp only [List.map_cons, List.map_nil, evalEatCookedPareveWithTree_eval] at h1 h2
  have hv1a : s1.toValuation disputeNatBarNatLchatchila.id = s1.natBarNatLchatchila.permitsLchatchila := by
    simp [ShitaNatBarNat.toValuation]
  have hv1b : s1.toValuation disputeCharifEinoBenYomo.id = s1.charifEinoBenYomo.rejuvenatesStaleTaste := by
    simp [ShitaNatBarNat.toValuation, disputeNatBarNatLchatchila, disputeCharifEinoBenYomo]
  have hv2a : s2.toValuation disputeNatBarNatLchatchila.id = s2.natBarNatLchatchila.permitsLchatchila := by
    simp [ShitaNatBarNat.toValuation]
  have hv2b : s2.toValuation disputeCharifEinoBenYomo.id = s2.charifEinoBenYomo.rejuvenatesStaleTaste := by
    simp [ShitaNatBarNat.toValuation, disputeNatBarNatLchatchila, disputeCharifEinoBenYomo]
  rw [hv1a, hv1b] at h1
  rw [hv2a, hv2b] at h2
  rw [← h1, ← h2]
  exact hu

/-! ## 5. Proved Universal, Monotonicity, 60× & *Machlokes* Theorems -/

private theorem hasSixtyFold_mono_forb (perm f1 f2 : Nat) (h_le : f1 ≤ f2)
    (h : hasSixtyFold perm f2 = true) :
    hasSixtyFold perm f1 = true := by
  unfold hasSixtyFold at *
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  rcases h with h0 | hge
  · left; omega
  · right; omega

private theorem enforceDirtyLchatchilaBan_ge_self
    (pot : Utensil) (companion : FlavorKind) (query : UtensilQuery) (v : ScopedVerdict) :
    v.floorRuling.severity ≤
      (enforceDirtyLchatchilaBan pot companion query v).floorRuling.severity := by
  unfold enforceDirtyLchatchilaBan
  rcases pot with ⟨abs, byo, dirty⟩
  cases dirty
  · exact Nat.le_refl _
  · cases query
    · cases v with
      | notApplicable _ _ =>
        cases abs with
        | pareve => simp
        | nonKosherIssur _ => simp [ScopedVerdict.floorRuling, Ruling.severity]
        | meat | dairy =>
          cases FlavorKind.conflictsBasarBeChalav _ companion <;>
            simp [ScopedVerdict.floorRuling, Ruling.severity]
      | applies _ _ _ => exact Nat.le_refl _
      | needsPosek _ _ _ _ => exact Nat.le_refl _
    · exact Nat.le_refl _

private theorem enforceDirtyLchatchilaBan_never_doraisa
    (pot : Utensil) (companion : FlavorKind) (query : UtensilQuery) (v : ScopedVerdict)
    (h : v.floorRuling ≠ .assur .doraisa) :
    (enforceDirtyLchatchilaBan pot companion query v).floorRuling ≠ .assur .doraisa := by
  unfold enforceDirtyLchatchilaBan
  rcases pot with ⟨abs, byo, dirty⟩
  cases dirty
  · exact h
  · cases query
    · cases v with
      | notApplicable _ _ =>
        cases abs with
        | pareve => exact h
        | nonKosherIssur _ => simp [ScopedVerdict.floorRuling]
        | meat | dairy =>
          cases FlavorKind.conflictsBasarBeChalav _ companion <;> simp [ScopedVerdict.floorRuling]
      | applies _ _ _ => exact h
      | needsPosek _ _ _ _ => exact h
    · exact h

/-- **Adversarial Safety Invariant:** Eating ANY food alongside or cooked with a
non-kosher companion (`companion = .nonKosherIssur iss`) ALWAYS evaluates to
`ASSUR (D'Oraisa)` — regardless of pot cleanliness, `benYomo`, `isCharif`, volumes, or *shita*! -/
theorem non_kosher_companion_always_assur
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (isCharif : Bool) (iss : IssurId) (query : UtensilQuery)
    (cookedWithCompanion : Bool) (vols : UtensilCookingVols) :
    (evalEatCookedPareveWith pot isCharif (.nonKosherIssur iss) query cookedWithCompanion vols).floorRuling =
      .assur .doraisa := by
  rfl

/-- **Tier-Ceiling Invariant (SA YD 87:1):**
When BOTH the pot and the companion are kosher (`pareve | meat | dairy`) and
they are NOT cooked together (`cookedWithCompanion = false`), `evalEatCookedPareveWith`
NEVER returns `.assur .doraisa`! -/
theorem uncooked_meat_dairy_companion_never_doraisa
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (isCharif : Bool) (companion : FlavorKind) (query : UtensilQuery)
    (vols : UtensilCookingVols)
    (h_pot_kosher : ∀ iss, pot.absorbed ≠ .nonKosherIssur iss)
    (h_comp_kosher : ∀ iss, companion ≠ .nonKosherIssur iss) :
    (evalEatCookedPareveWith pot isCharif companion query false vols).floorRuling ≠
      .assur .doraisa := by
  rcases pot with ⟨abs, byo, dirty⟩
  cases abs with
  | nonKosherIssur iss => exact False.elim (h_pot_kosher iss rfl)
  | pareve =>
    cases companion with
    | nonKosherIssur iss => exact False.elim (h_comp_kosher iss rfl)
    | pareve | meat | dairy =>
      simp [evalEatCookedPareveWith, ScopedVerdict.floorRuling]
  | meat | dairy =>
    cases companion with
    | nonKosherIssur iss => exact False.elim (h_comp_kosher iss rfl)
    | pareve | meat | dairy =>
      first
      | (simp [evalEatCookedPareveWith, FlavorKind.conflictsBasarBeChalav, ScopedVerdict.floorRuling]; done)
      | (simp only [evalEatCookedPareveWith, FlavorKind.conflictsBasarBeChalav, Bool.not_true,
                    Bool.false_eq_true, ↓reduceIte]
         cases h_dirty : seif_95_1_dirtyPotResidue ⟨_, byo, dirty⟩ _ false vols with
         | some v =>
           simp only [seif_95_1_dirtyPotResidue, FlavorKind.conflictsBasarBeChalav,
                      Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h_dirty
           cases dirty
           · simp at h_dirty
           · cases h_res : hasSixtyFold vols.foodVol vols.residueVol <;> simp [h_res] at h_dirty
             subst h_dirty
             simp [ScopedVerdict.floorRuling]
         | none =>
           apply enforceDirtyLchatchilaBan_never_doraisa
           cases byo
           · cases isCharif
             · simp [seif_103_5_einoBenYomo, ScopedVerdict.floorRuling]
             · cases ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste
               · simp [seif_103_5_einoBenYomo, ScopedVerdict.floorRuling]
               · simp only [Bool.and_true, ↓reduceIte, seif_96_1_and_95_2_charif]
                 cases h_sf : hasSixtyFold vols.foodVol ((if dirty then vols.residueVol else 0) + vols.absorbedPotVol)
                 · simp [ScopedVerdict.floorRuling]
                 · cases query with
                   | cookLchatchilaInPot => simp [ScopedVerdict.floorRuling]
                   | eatAlreadyCookedFood ctx => cases ctx <;> simp [ScopedVerdict.floorRuling]
           · cases isCharif
             · cases query with
               | cookLchatchilaInPot =>
                 cases h_nr : ‹NatBarNatLchatchilaRule›.permitsLchatchila <;>
                   simp [seif_95_2_natBarNatDHeteira, ScopedVerdict.floorRuling, h_nr]
               | eatAlreadyCookedFood ctx =>
                 cases ctx <;> cases h_nr : ‹NatBarNatLchatchilaRule›.permitsLchatchila <;>
                   simp [seif_95_2_natBarNatDHeteira, ScopedVerdict.floorRuling, h_nr]
             · simp only [↓reduceIte, seif_96_1_and_95_2_charif]
               cases h_sf : hasSixtyFold vols.foodVol ((if dirty then vols.residueVol else 0) + vols.absorbedPotVol)
               · simp [ScopedVerdict.floorRuling]
               · cases query with
                 | cookLchatchilaInPot => simp [ScopedVerdict.floorRuling]
                 | eatAlreadyCookedFood ctx =>
                   cases ctx
                   · cases ‹NatBarNatLchatchilaRule›.permitsLchatchila <;>
                       simp [ScopedVerdict.floorRuling]
                   · simp [ScopedVerdict.floorRuling])

/-- **Systemic No-Downgrade Invariant (*Davar Charif*):**
Making a food pungent/sharp (`isCharif := true`) can NEVER weaken the ruling severity —
for ANY volumes, pot state, query, or *shita*! -/
theorem charif_never_weakens_ruling
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (companion : FlavorKind) (query : UtensilQuery)
    (cooked : Bool) (vols : UtensilCookingVols) :
    (evalEatCookedPareveWith pot false companion query cooked vols).floorRuling.severity ≤
    (evalEatCookedPareveWith pot true companion query cooked vols).floorRuling.severity := by
  cases companion with
  | nonKosherIssur _ => exact Nat.le_refl _
  | pareve | meat | dairy =>
    rcases pot with ⟨abs, byo, dirty⟩
    cases abs with
    | pareve => exact Nat.le_refl _
    | nonKosherIssur iss =>
      simp only [evalEatCookedPareveWith]
      cases seif_95_1_dirtyPotResidue ⟨.nonKosherIssur iss, byo, dirty⟩ _ cooked vols with
      | some _ => exact Nat.le_refl _
      | none =>
        cases byo
        · cases ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste
          · exact Nat.le_refl _
          · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                       seif_103_5_einoBenYomo, seif_103_6_charifInEinoBenYomoTreif]
            cases h_sf : hasSixtyFold vols.foodVol ((if dirty then vols.residueVol else 0) + vols.absorbedPotVol) <;>
              cases query <;> cases dirty <;>
              simp [enforceDirtyLchatchilaBan, ScopedVerdict.floorRuling, Ruling.severity]
        · exact Nat.le_refl _
    | meat | dairy =>
      first
      | (simp [evalEatCookedPareveWith, FlavorKind.conflictsBasarBeChalav]; done)
      | (simp only [evalEatCookedPareveWith, FlavorKind.conflictsBasarBeChalav, Bool.not_true,
                    Bool.false_eq_true, ↓reduceIte]
         cases seif_95_1_dirtyPotResidue ⟨_, byo, dirty⟩ _ cooked vols with
         | some _ => exact Nat.le_refl _
         | none =>
           cases byo
           · cases ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste
             · exact Nat.le_refl _
             · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                          seif_103_5_einoBenYomo, seif_96_1_and_95_2_charif]
               cases h_sf : hasSixtyFold vols.foodVol ((if dirty then vols.residueVol else 0) + vols.absorbedPotVol) <;>
                 cases dirty <;> cases query with
                 | cookLchatchilaInPot =>
                   simp [enforceDirtyLchatchilaBan, FlavorKind.conflictsBasarBeChalav,
                         ScopedVerdict.floorRuling, Ruling.severity]
                 | eatAlreadyCookedFood ctx =>
                   cases ctx <;>
                     simp [enforceDirtyLchatchilaBan, ScopedVerdict.floorRuling, Ruling.severity]
           · simp only [↓reduceIte, seif_95_2_natBarNatDHeteira, seif_96_1_and_95_2_charif]
             cases h_sf : hasSixtyFold vols.foodVol ((if dirty then vols.residueVol else 0) + vols.absorbedPotVol) <;>
               cases dirty <;> cases query with
               | cookLchatchilaInPot =>
                 cases cooked <;> cases ‹NatBarNatLchatchilaRule›.permitsLchatchila <;>
                   simp [enforceDirtyLchatchilaBan, FlavorKind.conflictsBasarBeChalav,
                         ScopedVerdict.floorRuling, Ruling.severity]
               | eatAlreadyCookedFood ctx =>
                 cases ctx <;> cases cooked <;> cases ‹NatBarNatLchatchilaRule›.permitsLchatchila <;>
                   simp [enforceDirtyLchatchilaBan, ScopedVerdict.floorRuling, Ruling.severity])

/-- **Systemic No-Downgrade Invariant (Dirty Pot *B'Ein*):**
Having actual residue in the pot (`hasActualResidueBein := true`) can NEVER weaken
the ruling severity — for ANY volumes, `isCharif`, query, or *shita*! -/
theorem dirty_pot_never_weakens_ruling
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (abs : FlavorKind) (byo isCharif : Bool) (companion : FlavorKind)
    (query : UtensilQuery) (cooked : Bool) (vols : UtensilCookingVols) :
    (evalEatCookedPareveWith ⟨abs, byo, false⟩ isCharif companion query cooked vols).floorRuling.severity ≤
    (evalEatCookedPareveWith ⟨abs, byo, true⟩ isCharif companion query cooked vols).floorRuling.severity := by
  have h_imp : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol) = true →
      hasSixtyFold vols.foodVol vols.absorbedPotVol = true :=
    hasSixtyFold_mono_forb vols.foodVol vols.absorbedPotVol (vols.residueVol + vols.absorbedPotVol) (by omega)
  have h_le2 : ∀ r : Ruling, r.severity ≤ 2 := by
    intro r; cases r with
    | mutar => decide
    | assur t => cases t <;> decide
  have h_nd_gen :
      (∀ iss, abs ≠ .nonKosherIssur iss) →
      (∀ iss, companion ≠ .nonKosherIssur iss) →
      (evalEatCookedPareveWith ⟨abs, byo, false⟩ isCharif companion query false vols).floorRuling ≠
        .assur .doraisa :=
    fun hp hc => uncooked_meat_dairy_companion_never_doraisa ⟨abs, byo, false⟩ isCharif companion query vols hp hc
  cases companion with
  | nonKosherIssur _ => exact Nat.le_refl _
  | pareve | meat | dairy =>
    cases abs with
    | pareve => exact Nat.le_refl _
    | nonKosherIssur iss =>
      simp only [evalEatCookedPareveWith, seif_95_1_dirtyPotResidue, Bool.not_false, Bool.not_true,
                 ↓reduceIte, Bool.false_eq_true]
      cases h_res : hasSixtyFold vols.foodVol vols.residueVol
      · -- Dirty pot has unnullified non-kosher residue -> D'Oraisa (severity 2, maximum!)
        simp only [Bool.false_eq_true, ↓reduceIte, ScopedVerdict.floorRuling, Ruling.severity]
        exact h_le2 _
      · -- Dirty pot residue is nullified in 60x -> falls through to absorbed bliyos + enforceDirtyLchatchilaBan
        simp only [↓reduceIte]
        refine Nat.le_trans ?_ (enforceDirtyLchatchilaBan_ge_self ⟨.nonKosherIssur iss, byo, true⟩ _ query _)
        simp only [enforceDirtyLchatchilaBan, Bool.not_false, ↓reduceIte]
        cases byo
        · cases isCharif
          · cases query <;> simp [seif_103_5_einoBenYomo, ScopedVerdict.floorRuling, Ruling.severity]
          · cases ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste
            · cases query <;> simp [seif_103_5_einoBenYomo, ScopedVerdict.floorRuling, Ruling.severity]
            · simp only [Bool.and_true, ↓reduceIte, seif_103_6_charifInEinoBenYomoTreif, Nat.zero_add]
              cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol)
              · cases hasSixtyFold vols.foodVol vols.absorbedPotVol <;> cases query <;>
                  simp [ScopedVerdict.floorRuling, Ruling.severity]
              · have h_sf0 := h_imp h_sf
                simp [h_sf0]
        · simp only [↓reduceIte, seif_95_1_natBarNatDIssura, Nat.zero_add]
          cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol)
          · cases hasSixtyFold vols.foodVol vols.absorbedPotVol <;> cases query <;>
              simp [ScopedVerdict.floorRuling, Ruling.severity]
          · have h_sf0 := h_imp h_sf
            simp [h_sf0]
    | meat | dairy =>
      first
      | (simp [evalEatCookedPareveWith, FlavorKind.conflictsBasarBeChalav]; done)
      | (have h_nd := h_nd_gen (fun _ h => by cases h) (fun _ h => by cases h)
         cases cooked
         · -- Cold: check residue
           cases h_res : hasSixtyFold vols.foodVol vols.residueVol
           · -- Unnullified meat/dairy residue eaten cold -> D'Rabbanan (severity 1)
             -- Clean kosher meat/dairy pot is never D'Oraisa (severity ≤ 1)!
             have h_r_le1 :
                 ∀ r : Ruling, r ≠ .assur .doraisa → r.severity ≤ 1 := by
               intro r hr; cases r with
               | mutar => decide
               | assur t => cases t with | doraisa => exact absurd rfl hr | derabanan => decide
             simp only [evalEatCookedPareveWith, FlavorKind.conflictsBasarBeChalav,
                        seif_95_1_dirtyPotResidue, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h_res,
                        ScopedVerdict.floorRuling, Ruling.severity]
             exact h_r_le1 _ (by
               simpa [evalEatCookedPareveWith, FlavorKind.conflictsBasarBeChalav,
                      seif_95_1_dirtyPotResidue, ScopedVerdict.floorRuling] using h_nd)
           · simp only [evalEatCookedPareveWith, FlavorKind.conflictsBasarBeChalav,
                        seif_95_1_dirtyPotResidue, Bool.not_false, Bool.not_true, ↓reduceIte,
                        Bool.false_eq_true, h_res]
             refine Nat.le_trans ?_ (enforceDirtyLchatchilaBan_ge_self _ _ query _)
             simp only [enforceDirtyLchatchilaBan, Bool.not_false, ↓reduceIte]
             cases byo
             · cases isCharif
               · simp [seif_103_5_einoBenYomo, ScopedVerdict.floorRuling, Ruling.severity]
               · cases ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste
                 · simp [seif_103_5_einoBenYomo, ScopedVerdict.floorRuling, Ruling.severity]
                 · simp only [Bool.and_true, ↓reduceIte, seif_96_1_and_95_2_charif, Nat.zero_add]
                   cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol)
                   · cases hasSixtyFold vols.foodVol vols.absorbedPotVol <;> cases query with
                     | cookLchatchilaInPot => simp [ScopedVerdict.floorRuling, Ruling.severity]
                     | eatAlreadyCookedFood ctx => cases ctx <;> simp [ScopedVerdict.floorRuling, Ruling.severity]
                   · have h_sf0 := h_imp h_sf
                     simp [h_sf0]
             · cases isCharif
               · exact Nat.le_refl _
               · simp only [↓reduceIte, seif_96_1_and_95_2_charif, Nat.zero_add]
                 cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol)
                 · cases hasSixtyFold vols.foodVol vols.absorbedPotVol <;> cases query with
                   | cookLchatchilaInPot =>
                     cases ‹NatBarNatLchatchilaRule›.permitsLchatchila <;>
                       simp [ScopedVerdict.floorRuling, Ruling.severity]
                   | eatAlreadyCookedFood ctx =>
                     cases ctx <;> cases ‹NatBarNatLchatchilaRule›.permitsLchatchila <;>
                       simp [ScopedVerdict.floorRuling, Ruling.severity]
                 · have h_sf0 := h_imp h_sf
                   simp [h_sf0]
         · -- Cooked: check residue
           simp only [evalEatCookedPareveWith, FlavorKind.conflictsBasarBeChalav,
                      seif_95_1_dirtyPotResidue, Bool.not_false, Bool.not_true, ↓reduceIte,
                      Bool.false_eq_true]
           cases h_res : hasSixtyFold vols.foodVol vols.residueVol
           · simp only [Bool.false_eq_true, ↓reduceIte, ScopedVerdict.floorRuling, Ruling.severity]
             exact h_le2 _
           · simp only [↓reduceIte]
             refine Nat.le_trans ?_ (enforceDirtyLchatchilaBan_ge_self _ _ query _)
             simp only [enforceDirtyLchatchilaBan, Bool.not_false, ↓reduceIte]
             cases byo
             · cases isCharif
               · simp [seif_103_5_einoBenYomo, ScopedVerdict.floorRuling, Ruling.severity]
               · cases ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste
                 · simp [seif_103_5_einoBenYomo, ScopedVerdict.floorRuling, Ruling.severity]
                 · simp only [Bool.and_true, ↓reduceIte, seif_96_1_and_95_2_charif, Nat.zero_add]
                   cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol)
                   · cases hasSixtyFold vols.foodVol vols.absorbedPotVol <;> cases query with
                     | cookLchatchilaInPot => simp [ScopedVerdict.floorRuling, Ruling.severity]
                     | eatAlreadyCookedFood ctx => cases ctx <;> simp [ScopedVerdict.floorRuling, Ruling.severity]
                   · have h_sf0 := h_imp h_sf
                     simp [h_sf0]
             · cases isCharif
               · exact Nat.le_refl _
               · simp only [↓reduceIte, seif_96_1_and_95_2_charif, Nat.zero_add]
                 cases h_sf : hasSixtyFold vols.foodVol (vols.residueVol + vols.absorbedPotVol)
                 · cases hasSixtyFold vols.foodVol vols.absorbedPotVol <;> cases query with
                   | cookLchatchilaInPot =>
                     cases ‹NatBarNatLchatchilaRule›.permitsLchatchila <;>
                       simp [ScopedVerdict.floorRuling, Ruling.severity]
                   | eatAlreadyCookedFood ctx =>
                     cases ctx <;> cases ‹NatBarNatLchatchilaRule›.permitsLchatchila <;>
                       simp [ScopedVerdict.floorRuling, Ruling.severity]
                 · have h_sf0 := h_imp h_sf
                   simp [h_sf0])

/-- **Theorem 1 (SA YD 103:5 — Already-Cooked Food in Clean *Eino Ben Yomo* Treif Pot is `MUTAR`):**
Even when `eatWithCompanionCtx = .lchatchila`, food **already cooked** in a clean *Eino Ben Yomo*
non-kosher pot (non-charif) is `MUTAR` *L'Kuli Alma* (`התבשיל מותר`, SA YD 103:5), while asking
*l'chatchila* BEFORE cooking (`cookLchatchilaInPot`) is `ASSUR (D'Rabbanan)` (*gezeirah atu ben yomo*)! -/
theorem sa_103_5_already_cooked_eino_ben_yomo_treif_mutar
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (iss : IssurId) (ctx : RulingContext) (cooked : Bool) (vols : UtensilCookingVols) :
    (evalEatCookedPareveWith ⟨.nonKosherIssur iss, false, false⟩ false .pareve (.eatAlreadyCookedFood ctx) cooked vols).floorRuling =
      .mutar ∧
    (evalEatCookedPareveWith ⟨.nonKosherIssur iss, false, false⟩ false .pareve .cookLchatchilaInPot cooked vols).floorRuling =
      .assur .derabanan := by
  constructor <;> rfl

/-- **Theorem 2 (Rema YD 103:5 — Dirty *Eino Ben Yomo* Treif Pot with 60× Against Residue is `MUTAR`):**
When already-cooked non-charif food has ≥ 60× against the tangible residue in an *Eino Ben Yomo*
non-kosher pot (`foodVol ≥ 60 * residueVol`), it is `MUTAR` *L'Kuli Alma* (Rema YD 103:5:
*"ואם יש ס' נגד מה שדבוק עליו לכולי עלמא שרי מאחר דהקדירה אינה בת יומא"*). -/
theorem rema_103_5_dirty_eino_ben_yomo_with_60x_mutar
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (iss : IssurId) (ctx : RulingContext) (cooked : Bool) (vols : UtensilCookingVols)
    (h_60 : hasSixtyFold vols.foodVol vols.residueVol = true) :
    (evalEatCookedPareveWith ⟨.nonKosherIssur iss, false, true⟩ false .pareve (.eatAlreadyCookedFood ctx) cooked vols).floorRuling =
      .mutar := by
  simp [evalEatCookedPareveWith, seif_95_1_dirtyPotResidue, seif_103_5_einoBenYomo,
        enforceDirtyLchatchilaBan, ScopedVerdict.floorRuling, h_60]

/-- **Theorem 3 (SA YD 95:1 — Dirty *Ben Yomo* Dairy Pot with 60× Against Residue Restores *Nat bar Nat*):**
If food cooked in a dirty `benYomo` dairy pot has ≥ 60× against `residueVol`, the residue is
nullified (SA YD 95:1) and *b'dieved* with meat it is `MUTAR` *L'Kuli Alma*! -/
theorem sa_95_1_dirty_dairy_pot_with_60x_restores_nat_bar_nat
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (cooked : Bool) (vols : UtensilCookingVols)
    (h_60 : hasSixtyFold vols.foodVol vols.residueVol = true) :
    (evalEatCookedPareveWith ⟨.dairy, true, true⟩ false .meat (.eatAlreadyCookedFood .bdieved) cooked vols).floorRuling =
      .mutar := by
  simp [evalEatCookedPareveWith, seif_95_1_dirtyPotResidue, seif_95_2_natBarNatDHeteira,
        enforceDirtyLchatchilaBan, FlavorKind.conflictsBasarBeChalav, ScopedVerdict.floorRuling, h_60]

/-- **Theorem 4 (Rema YD 95:2 / SA YD 96:1 — *Davar Charif* with 60× Against Absorbed Taste is `MUTAR` *B'Dieved*):**
When *Davar Charif* cooked in a clean `benYomo` dairy pot has ≥ 60× against `absorbedPotVol`,
it is `MUTAR` *b'dieved* with meat *L'Kuli Alma* (*"עד דאיכא ששים נגד הבשר הבלוע בהם"*);
when `< 60×`, it is `ASSUR` *L'Kuli Alma* (`D'Rabbanan` cold, `D'Oraisa` cooked)! -/
theorem rema_95_2_charif_60x_boundary
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (vols : UtensilCookingVols)
    (h_pos : 0 < vols.absorbedPotVol) :
    (hasSixtyFold vols.foodVol vols.absorbedPotVol = true →
      (evalEatCookedPareveWith ⟨.dairy, true, false⟩ true .meat (.eatAlreadyCookedFood .bdieved) true vols).floorRuling =
        .mutar) ∧
    (hasSixtyFold vols.foodVol vols.absorbedPotVol = false →
      (evalEatCookedPareveWith ⟨.dairy, true, false⟩ true .meat (.eatAlreadyCookedFood .bdieved) false vols).floorRuling =
        .assur .derabanan ∧
      (evalEatCookedPareveWith ⟨.dairy, true, false⟩ true .meat (.eatAlreadyCookedFood .bdieved) true vols).floorRuling =
        .assur .doraisa) := by
  have _ := h_pos
  constructor
  · intro h_60
    simp [evalEatCookedPareveWith, seif_95_1_dirtyPotResidue, seif_96_1_and_95_2_charif,
          enforceDirtyLchatchilaBan, FlavorKind.conflictsBasarBeChalav, ScopedVerdict.floorRuling, h_60]
  · intro h_no60
    constructor <;>
      simp [evalEatCookedPareveWith, seif_95_1_dirtyPotResidue, seif_96_1_and_95_2_charif,
            enforceDirtyLchatchilaBan, FlavorKind.conflictsBasarBeChalav, ScopedVerdict.floorRuling, h_no60]

/-- **Theorem 5 (*Nat bar Nat d'Issura* Without 60× is ALWAYS *Assur D'Oraisa L'Kuli Alma*, YD 95:1):**
Cooking pareve food in a `benYomo` non-kosher pot without 60× (default `vols = {}`) produces
forbidden food *D'Oraisa* *L'Kuli Alma*! -/
theorem nat_bar_nat_dissura_without_60x_always_assur_kuli_alma
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (iss : IssurId) (dirty isCharif : Bool) (companion : FlavorKind)
    (query : UtensilQuery) (cooked : Bool) :
    (evalEatCookedPareveWith ⟨.nonKosherIssur iss, true, dirty⟩ isCharif companion query cooked {}).floorRuling =
      .assur .doraisa := by
  cases companion <;> cases dirty <;> cases isCharif <;>
    simp [evalEatCookedPareveWith, seif_95_1_dirtyPotResidue, seif_95_1_natBarNatDIssura,
          enforceDirtyLchatchilaBan, hasSixtyFold, ScopedVerdict.floorRuling]

/-- **Theorem 6 (*Nat bar Nat d'Heteira B'Dieved* is *Mutar L'Kuli Alma*, YD 95:2):** -/
theorem nat_bar_nat_dheteira_bdieved_kuli_alma_mutar
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule] :
    (evalEatCookedPareveWith ⟨.dairy, true, false⟩ false .meat (.eatAlreadyCookedFood .bdieved)).floorRuling = .mutar ∧
    (evalNatBarNatResolution ⟨.dairy, true, false⟩ false .meat (.eatAlreadyCookedFood .bdieved)).isKuliAlma = true := by
  constructor
  · rfl
  · decide

/-- **Theorem 7 (*Nat bar Nat d'Heteira L'Chatchila* — Exact Mechaber vs. Rema Split, YD 95:1–2):** -/
theorem nat_bar_nat_lchatchila_exact_split :
    (letI : NatBarNatLchatchilaRule := ⟨true⟩
     letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
     (evalEatCookedPareveWith ⟨.dairy, true, false⟩ false .meat (.eatAlreadyCookedFood .lchatchila)).floorRuling = .mutar) ∧
    (letI : NatBarNatLchatchilaRule := ⟨false⟩
     letI : CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     (evalEatCookedPareveWith ⟨.dairy, true, false⟩ false .meat (.eatAlreadyCookedFood .lchatchila)).floorRuling = .assur .derabanan) ∧
    (evalNatBarNatResolution ⟨.dairy, true, false⟩ false .meat (.eatAlreadyCookedFood .lchatchila)).activeDisputes =
      [disputeNatBarNatLchatchila] := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- **Theorem 8 (*Charif* in Clean *Eino Ben Yomo* Dairy Pot Without 60× — Exact Split, YD 95:2 / 96:1 / 103:6):** -/
theorem charif_eino_ben_yomo_exact_split (query : UtensilQuery) :
    (evalNatBarNatResolution ⟨.dairy, false, false⟩ true .meat query).activeDisputes =
      [disputeCharifEinoBenYomo] := by
  cases query with
  | cookLchatchilaInPot => decide
  | eatAlreadyCookedFood ctx => cases ctx <;> decide

end HalachaLib.YorehDeah.NatBarNat
