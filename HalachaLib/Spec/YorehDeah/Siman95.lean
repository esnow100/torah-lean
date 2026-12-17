import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman95` — Shulchan Aruch Yoreh De'ah Siman 95 (Se'ifim 1–2)

Pure, human-auditable halachic specification for *Nosen Ta'am Bar Nosen Ta'am (Nat bar Nat)*
*d'Heteira* vs. *d'Issura*, direct tangible residue *b'ein* with exact 60× limits, and
Rema's *Davar Charif* exception (SA & Rema YD 95:1–2).

Structured strictly **1 se'if = 1 Lean namespace/function** (Rule 0) with verbatim Hebrew
*Shulchan Aruch* & *Rema* text directly above every se'if function:
- `Seif01`: `seif_95_1_dirtyPotResidue`, `seif_95_1_natBarNatDIssura`, `seif_95_1_dirtyPotLchatchilaBan`
- `Seif02`: `seif_95_2_natBarNatDHeteira`, `seif_95_2_charifInCleanPot`

Pure types, atomic *machlokes* typeclasses, and Rule A exhaustive rules ONLY—zero string
literals, zero citation prose (`Text/YorehDeah/Siman95.lean`), and zero proofs
(`Proofs/YorehDeah/Siman95.lean`).
-/

namespace HalachaLib.YorehDeah.Siman95

open HalachaLib

/-! ### Se'if 95:1 — Dirty Utensil Residue (*B'Ein*), 60× Nullification & *Nat bar Nat d'Issura* -/
namespace Seif01

/-- Pure halachic outcome when tangible residue *b'ein* on a dirty utensil is NOT nullified
in 60× (SA YD 95:1 & 87:1). -/
inductive DirtyResidueOutcome where
  | nonKosherIssur (iss : IssurId)
  | bbcCooked
  | bbcCold
  deriving DecidableEq, Repr

/-- Pure halachic outcome for *Nat bar Nat d'Issura* (clean or 60×-residue-nullified
*Ben Yomo* non-kosher utensil) with exact 60× check (SA YD 95:1, 98:4 & 99:5). -/
inductive NatBarNatDIssuraOutcome where
  | sixtyFoldCookLchatchila (iss : IssurId)
  | sixtyFoldAlreadyCooked (iss : IssurId)
  | belowSixtyFold (iss : IssurId)
  deriving DecidableEq, Repr

/-- Pure halachic outcome when deliberately cooking *l'chatchila* in a dirty utensil
with tangible residue (*Ein Mevatlin*, SA YD 95:1 & 99:5). -/
inductive DirtyLchatchilaBanOutcome where
  | banIssur (iss : IssurId)
  | banBbc
  deriving DecidableEq, Repr

/-- **SA YD 95:1 — Dirty Utensil with Tangible Residue (*Mamas / B'Ein*) & 60× Check:**

> **שולחן ערוך יורה דעה צה:א:**
> "דגים שנתבשלו או שנצלו בקדירה של בשר רחוצה יפה שאין שום שומן דבוק בה מותר לאכלם בכותח
> משום דהוי נותן טעם בר נותן טעם דהיתירא ואם לא היתה רחוצה יפה אם יש בממש שעל פני הקדירה
> יותר מאחד בששים בדגים אסור לאכלם בכותח:"

Returns `some outcome` when tangible residue is NOT nullified in 60×; returns `none` when
the pot is clean OR the food has ≥ 60× against `vols.residueVol` (restoring *Nat bar Nat* /
falling through to absorbed-flavor rules with `effectiveResidue = vols.residueVol`). -/
def seif_95_1_dirtyPotResidue
    (pot : Utensil)
    (companion : FlavorKind)
    (cookedWithCompanion : Bool)
    (vols : UtensilCookingVols := {}) : Option DirtyResidueOutcome :=
  if !pot.hasActualResidueBein then
    none
  else
    match pot.absorbed with
    | .pareve => none
    | .nonKosherIssur iss =>
      if hasSixtyFold vols.foodVol vols.residueVol then
        none
      else
        some (.nonKosherIssur iss)
    | .meat | .dairy =>
      if !pot.absorbed.conflictsBasarBeChalav companion then
        none
      else if hasSixtyFold vols.foodVol vols.residueVol then
        none
      else if cookedWithCompanion then
        some .bbcCooked
      else
        some .bbcCold

/-- **SA YD 95:1 & 98:4 — *Nat bar Nat d'Issura* (*Ben Yomo* Non-Kosher Utensil) with 60×:**

> **שולחן ערוך יורה דעה צה:א:**
> "דגים שנתבשלו או שנצלו בקדירה של בשר רחוצה יפה... מותר לאכלם בכותח משום דהוי נותן טעם
> בר נותן טעם דהיתירא..." (ודווקא דהיתירא, אבל באיסור — נ"ט בר נ"ט דאיסורא אסור עד שיש ששים
> כנגד הבלוע בקדירה, שו"ע יו"ד צח:ד). -/
def seif_95_1_natBarNatDIssura
    (iss : IssurId)
    (query : UtensilQuery)
    (vols : UtensilCookingVols := {})
    (effectiveResidue : Nat := 0) : NatBarNatDIssuraOutcome :=
  if hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) then
    match query with
    | .cookLchatchilaInPot => .sixtyFoldCookLchatchila iss
    | .eatAlreadyCookedFood .lchatchila
    | .eatAlreadyCookedFood .bdieved => .sixtyFoldAlreadyCooked iss
  else
    .belowSixtyFold iss

/-- **SA YD 95:1 & 99:5 — Deliberate *L'Chatchila* Cooking in a Dirty Utensil (*Ein Mevatlin*):**

> **שולחן ערוך יורה דעה צה:א:**
> "ואם לא היתה רחוצה יפה אם יש בממש שעל פני הקדירה יותר מאחד בששים בדגים אסור לאכלם בכותח:"
>
> **שולחן ערוך יורה דעה צט:ה:**
> "אין מבטלין איסור לכתחלה..."

Even when ≥ 60× would nullify tangible residue *b'dieved*, one may never deliberately cook
*l'chatchila* in a dirty pot (`hasActualResidueBein = true`) relying on 60× nullification. -/
def seif_95_1_dirtyPotLchatchilaBan
    (pot : Utensil)
    (companion : FlavorKind)
    (query : UtensilQuery) : Option DirtyLchatchilaBanOutcome :=
  if !pot.hasActualResidueBein then
    none
  else
    match query with
    | .eatAlreadyCookedFood .lchatchila
    | .eatAlreadyCookedFood .bdieved => none
    | .cookLchatchilaInPot =>
      match pot.absorbed with
      | .pareve => none
      | .nonKosherIssur iss => some (.banIssur iss)
      | .meat | .dairy =>
        if pot.absorbed.conflictsBasarBeChalav companion then some .banBbc else none

end Seif01

/-! ### Se'if 95:2 — *Nat bar Nat d'Heteira* (*L'Chatchila* vs. *B'Dieved*) & Rema's *Davar Charif* Rule -/
namespace Seif02

/-- Dispute F (SA YD 95:1–2 Mechaber vs. Rema): Is *Nat bar Nat d'Heteira*
permitted *l'chatchila* to eat with the opposite food type?
- `true`  (Mechaber / Sefard): Permitted even *l'chatchila*.
- `false` (Rema / Ashkenaz): Forbidden *l'chatchila*, permitted *b'dieved*. -/
class NatBarNatLchatchilaRule where
  permitsLchatchila : Bool

/-- Pure halachic outcome for conflicting *Nat bar Nat d'Heteira* (clean or 60×-residue-nullified
*Ben Yomo* meat/dairy pot, non-charif, SA & Rema YD 95:2). -/
inductive SecondDegreeOutcome where
  | dheteiraBdieved
  | dheteiraMechaberLchatchila
  | dheteiraRemaLchatchila
  deriving DecidableEq, Repr

/-- Pure halachic outcome for *Davar Charif* cooked in a meat/dairy pot with exact 60× check
(Rema YD 95:2 / SA YD 96:1). -/
inductive CharifPotOutcome where
  | sixtyFoldCookLchatchila (potBenYomo : Bool)
  | sixtyFoldRemaLchatchila
  | sixtyFoldPermittedLchatchila
  | sixtyFoldPermittedBdieved
  | benYomoCooked
  | benYomoCold
  | einoBenYomo
  deriving DecidableEq, Repr

/-- Pure ruling tier of a `CharifPotOutcome` (Rule A exhaustive). -/
def CharifPotOutcome.floorRuling : CharifPotOutcome → Ruling
  | .sixtyFoldCookLchatchila _  => .assur .derabanan
  | .sixtyFoldRemaLchatchila    => .assur .derabanan
  | .sixtyFoldPermittedLchatchila => .mutar
  | .sixtyFoldPermittedBdieved  => .mutar
  | .benYomoCooked              => .assur .doraisa
  | .benYomoCold                => .assur .derabanan
  | .einoBenYomo                => .assur .derabanan

/-- **SA & Rema YD 95:2 — *Nat bar Nat d'Heteira* (Non-Charif in Clean *Ben Yomo* Meat/Dairy Pot):**

> **שולחן ערוך יורה דעה צה:ב:**
> "ביצה שנתבשלה במים בקדירה חולבת מותר לתת אותה בתוך התרנגולת אפילו לכתחלה..."
>
> **רמ"א יורה דעה צה:ב:**
> "הגה: ויש מחמירים בצלייה ובישול לאסור נותן טעם בר נותן טעם... והמנהג לאסור לכתחילה
> ובדיעבד מותר בכל ענין... וכן אם היה הכלי שנתבשלו או נצלו בו לפגם שלא היה בן יומו
> נוהגין היתר לכתחילה לאכלן עם המין השני..." -/
def seif_95_2_natBarNatDHeteira
    [natRule : NatBarNatLchatchilaRule]
    (query : UtensilQuery) : SecondDegreeOutcome :=
  match query with
  | .eatAlreadyCookedFood .bdieved => .dheteiraBdieved
  | .eatAlreadyCookedFood .lchatchila
  | .cookLchatchilaInPot =>
    if natRule.permitsLchatchila then
      .dheteiraMechaberLchatchila
    else
      .dheteiraRemaLchatchila

/-- **Rema YD 95:2 — *Davar Charif* Cooked in a Meat/Dairy Pot with 60× Limit:**

> **רמ"א יורה דעה צה:ב:**
> "וכל זה כשהמאכל אינו דבר חריף אבל אם היה דבר חריף כגון שבשלו דברים חריפים בכלי של בשר
> אפילו אינו בן יומו... אם אכלו בחלב אוסר אפילו בדיעבד עד דאיכא ששים נגד הבשר הבלוע בהם:"

When `hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol)` holds:
- `cookLchatchilaInPot` → forbidden *D'Rabbanan* (*Ein Mevatlin*),
- `eatAlreadyCookedFood .lchatchila` in a *ben yomo* pot under Rema (`permitsLchatchila = false`)
  → still forbidden *D'Rabbanan* *l'chatchila* (Rema YD 95:2),
- otherwise → nullified (`sixtyFoldPermittedLchatchila` / `sixtyFoldPermittedBdieved`).
When `< 60×`: *ben yomo* cooked together → `D'Oraisa`; *ben yomo* cold or *eino ben yomo* → `D'Rabbanan`. -/
def seif_95_2_charifInCleanPot
    [natRule : NatBarNatLchatchilaRule]
    (potBenYomo : Bool)
    (query : UtensilQuery)
    (cookedWithCompanion : Bool)
    (vols : UtensilCookingVols := {})
    (effectiveResidue : Nat := 0) : CharifPotOutcome :=
  if hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) then
    match query with
    | .cookLchatchilaInPot => .sixtyFoldCookLchatchila potBenYomo
    | .eatAlreadyCookedFood .lchatchila =>
      if potBenYomo && !natRule.permitsLchatchila then
        .sixtyFoldRemaLchatchila
      else
        .sixtyFoldPermittedLchatchila
    | .eatAlreadyCookedFood .bdieved => .sixtyFoldPermittedBdieved
  else if potBenYomo then
    if cookedWithCompanion then .benYomoCooked else .benYomoCold
  else
    .einoBenYomo

end Seif02

export Seif01
  ( DirtyResidueOutcome
    NatBarNatDIssuraOutcome
    DirtyLchatchilaBanOutcome
    seif_95_1_dirtyPotResidue
    seif_95_1_natBarNatDIssura
    seif_95_1_dirtyPotLchatchilaBan )

export Seif02
  ( NatBarNatLchatchilaRule
    SecondDegreeOutcome
    CharifPotOutcome
    seif_95_2_natBarNatDHeteira
    seif_95_2_charifInCleanPot )

end HalachaLib.YorehDeah.Siman95
