import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Taaruvos` — Shulchan Aruch Yoreh De'ah Simanim 92, 98–101

Pure, human-auditable halachic specification for *Hilchos Ta'aruvos*, *Bitul b'Shishim*,
and *Chatichah Na'asis Neveilah (Chanan)* (SA & Rema YD 92:1–4, 98–101).

**Architectural Invariants:**
1. **One-Way Import Boundary**: Imports ONLY `HalachaLib.Core` and `HalachaLib.Ontology`
   — strictly ZERO imports from `HalachaLib.Proofs.*`, ZERO proof tactics, and ZERO
   `theorem` boilerplate.
2. **Isolated `SeifNN` Micro-Modules**:
   - `Seif92_1_4`: *Chatichah Na'asis Neveilah (Chanan)*, stirring/covering (*gi'es*/*kis'ah*),
     *Chanan b'She'ar Issurim* (`ChananOnOtherIssurimRule` + `disputeChananOnOtherIssurim`),
     and the Rema/Shach *Hefsed Merubah* `PosekBoundary`.
   - `Seif98_99`: 60× *Bitul b'Shishim* (`hasSixtyFold`), *Ein Mevatlin Issur L'Chatchila*
     (YD 99:5), and sole *Davar HaMa'amid* (YD 87:11 / 99).
   - `Seif100_101`: Non-nullifiable locks (*Beryah* YD 100:1, *Davar Chashuv* /
     *Chatichah Ha'Re'uyah L'Hiskabed* YD 101:1, and *Davar HaMa'amid*).
3. **Exhaustive Domain Matching (Rule A)**: Zero catch-all wildcards (`_ =>`) on any
   core domain sum type (`DropIssurKind`, `RulingContext`, `CookedPot`, `ChananDropScenario`).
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

def DropIssurKind.pretty : DropIssurKind → String
  | .milkOnMeat      => "milk drop on meat (Basar B'Chalav, YD 92:1–4)"
  | .otherTorahIssur => "other Torah prohibition drop (She'ar Issurim, YD 92:4)"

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

/-- Whether an ingredient is forbidden (`status = .forbidden _ _`). -/
def PotIngredient.isForbidden : PotIngredient → Bool
  | ⟨_, .forbidden _ _, _, _, _, _⟩ => true
  | ⟨_, .permitted, _, _, _, _⟩     => false

def IngredientStatus.pretty : IngredientStatus → String
  | .permitted => "permitted"
  | .forbidden iss .doraisa   => s!"forbidden ({iss.pretty}, D'Oraisa)"
  | .forbidden iss .derabanan => s!"forbidden ({iss.pretty}, D'Rabbanan)"

def PotIngredient.pretty (x : PotIngredient) : String :=
  let locks : List String :=
    (if x.isBeryah then ["Beryah"] else []) ++
    (if x.isDavarChashuv then ["Davar Chashuv"] else []) ++
    (if x.isSoleMaamid then ["Sole Ma'amid"] else [])
  let lockStr := if locks.isEmpty then "" else s!" [{String.intercalate ", " locks}]"
  s!"{x.name} ({x.volume} units; {x.status.pretty}{lockStr})"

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

/-- Primary `IssurId` among forbidden ingredients: picks the forbidden item with the
highest `ProhibitionSeverity.rank` (so `.dam` *Kares* ALWAYS beats `.maachalosAsuros` *Lav*
regardless of list order!). -/
def primaryForbiddenIssur (xs : List PotIngredient) : IssurId :=
  let best := xs.foldl (fun (acc : Option (IssurId × Nat)) x =>
    match x.status with
    | .permitted => acc
    | .forbidden iss tier =>
      let r := (issurSeverityForPot iss tier).rank
      match acc with
      | none => some (iss, r)
      | some (_, bestR) => if r > bestR then some (iss, r) else acc) none
  match best with
  | some (iss, _) => iss
  | none          => .custom "Taaruvos"

/-! ## Isolated Se'if Micro-Modules (SA & Rema YD 92, 98–101) -/

/-! ### Se'if 92:1–4 — *Chatichah Na'asis Neveilah (Chanan)*, Stirring/Covering & *She'ar Issurim* -/
namespace Seif92_1_4

/-!
**SA YD 92:1–2:** A drop of milk falling onto a protruding piece of kosher meat in a hot pot:
- If the pot was stirred (*gi'es*) or covered (*kis'ah*) before absorption completed, the drop
  disperses across the entire pot (`pieceVol + restOfPotVol ≥ 60 * dropVol` permits everything).
- If unstirred/uncovered and `pieceVol ≥ 60 * dropVol`, the drop is nullified locally in the piece.
- If unstirred/uncovered and `pieceVol < 60 * dropVol`, the hit piece itself is *Assur D'Oraisa*
  and undergoes *Chatichah Na'asis Neveilah (Chanan)*: the entire piece turns into forbidden
  volume (`pieceVol + dropVol`), requiring 60× against `pieceVol + dropVol` in `restOfPotVol`.

**SA & Rema YD 92:4:**
- **Mechaber (SA 92:4, Rambam/Rashba):** *Chanan* applies ONLY to *Basar B'Chalav*; for
  *She'ar Issurim*, measure 60× against `dropVol` alone.
- **Rema (YD 92:4, Tosafos/Rosh, Shach s.k. 19–21, Taz s.k. 12):** *Chanan* applies to ALL
  *issurim* (*D'Rabbanan* when `restOfPotVol ≥ 60 * dropVol`), with a *Hefsed Merubah*
  `PosekBoundary` to consult a *Posek* on relying on Mechaber / lenient *Rishonim*.
-/

def anchorZeroDrop : SourceAnchor :=
  { id := "SA.YD.92.1.zero_drop", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1"
    principle := "Zero forbidden drop volume produces no prohibition on hit piece or rest of pot" }

def anchorHitPieceLocal60 : SourceAnchor :=
  { id := "SA.YD.92.1.hit_piece_local_60", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1"
    principle := "Hit piece alone contains 60x against the drop -> drop is nullified locally, no Chanan" }

def anchorHitPieceAssur : SourceAnchor :=
  { id := "SA.YD.92.1.hit_piece_assur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1"
    principle := "Unstirred hit piece lacks 60x against the drop -> hit piece itself is Assur D'Oraisa" }

def anchorStirredCoveredOk : SourceAnchor :=
  { id := "SA.YD.92.1_2.stirred_covered_ok", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1–2"
    principle := "Pot was stirred/covered (gi'es/kis'ah) and whole pot >= 60x drop -> no Chanan, entire pot permitted" }

def anchorStirredCoveredBelow60 : SourceAnchor :=
  { id := "SA.YD.92.1_2.stirred_covered_below60", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1–2"
    principle := "Even with stirring/covering, whole pot < 60x drop -> entire pot is Assur D'Oraisa" }

def anchorChananBbcDoraisa : SourceAnchor :=
  { id := "SA.YD.92.4.chanan_bbc_doraisa", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:4"
    principle := "Chanan in Basar B'Chalav applies L'Kuli Alma: rest of pot < 60x (piece + drop) -> Assur D'Oraisa" }

def anchorChananBbcBitulOk : SourceAnchor :=
  { id := "SA.YD.92.4.chanan_bbc_bitul_ok", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1–4"
    principle := "Rest of pot >= 60x effective Chanan forbidden volume (piece + drop) -> rest of pot permitted" }

def anchorMechaberShearIssur : SourceAnchor :=
  { id := "SA.YD.92.4.mechaber_shear_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:4 (Mechaber)"
    principle := "Mechaber: Chanan does not apply to She'ar Issurim; rest of pot >= 60x drop alone is permitted" }

def anchorRemaChananShearIssur : SourceAnchor :=
  { id := "REMA.YD.92.4.chanan_shear_issur", corpus := .rema, division := "YD"
    ref := "Rema & Shach YD 92:4"
    principle := "Rema applies Chanan to She'ar Issurim (D'Rabbanan per Shach s.k. 19–21 when >= 60x drop but < 60x piece+drop)" }

def anchorHefsedMerubah : SourceAnchor :=
  { id := "REMA_SHACH.YD.92.4.hefsed_merubah", corpus := .noseiKeilim, division := "YD"
    ref := "Rema & Shach YD 92:4"
    principle := "Chanan b'She'ar Issurim under Hefsed Merubah boundary (60x exists against original drop)" }

def anchorBelowDrop60Doraisa : SourceAnchor :=
  { id := "SA.YD.92.4.below_drop_60_doraisa", corpus := .shulchanAruch, division := "YD"
    ref := "SA & Rema YD 92:4"
    principle := "Rest of pot < 60x original Torah drop -> Assur D'Oraisa L'Kuli Alma (even under Mechaber or Hefsed Merubah)" }

/-- Dispute E (SA YD 92:4 Mechaber vs. Rema): Does *Chatichah Na'asis Neveilah (Chanan)*
apply to *She'ar Issurim* (prohibitions other than *Basar B'Chalav*)?
- `false` (Mechaber / Sefard): *Chanan* applies ONLY to *Basar B'Chalav*.
- `true`  (Rema / Ashkenaz): *Chanan* applies to ALL *issurim* (*D'Rabbanan* per Shach YD 92:4)! -/
class ChananOnOtherIssurimRule where
  appliesToOtherIssurim : Bool

def disputeChananOnOtherIssurim : DisputeMeta :=
  { id           := "YD92:4.chananOnOtherIssurim"
    title        := "Chatichah Na'asis Neveilah (Chanan) on She'ar Issurim"
    source       := "SA & Rema YD 92:4"
    trueLabel    := "Chanan applies to all issurim (whole piece becomes forbidden volume; D'Rabbanan per Shach)"
    trueAnchors  := ["Rema (YD 92:4)", "Tosafos/Rosh", "Ashkenaz practice"]
    falseLabel   := "Chanan applies ONLY to Basar B'Chalav (measure 60x against drop alone)"
    falseAnchors := ["Mechaber (SA 92:4)", "Rambam/Rashba", "Sefard practice"] }

def hefsedMerubahQuestion : String :=
  "Rema YD 92:4 applies Chanan to She'ar Issurim (D'Rabbanan per Shach), forbidding the pot; however, 60x exists against the original drop and Hefsed Merubah is present — consult a Posek whether to rely on Mechaber/lenient views."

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

/-- Evaluate the **hit piece itself** in a YD 92:1–4 drop scenario. -/
def evalHitPiece (sc : ChananDropScenario) : ScopedVerdict :=
  let iss := sc.dropKind.issurId
  if sc.dropVol == 0 then
    .notApplicable iss anchorZeroDrop.toCitation
  else if sc.stirredOrCovered then
    let totalPerm := sc.pieceVol + sc.restOfPotVol
    if hasSixtyFold totalPerm sc.dropVol then
      .notApplicable iss
        ⟨anchorStirredCoveredOk.ref,
         s!"Pot stirred/covered and whole pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> hit piece is permitted"⟩
    else
      .applies iss .doraisa
        ⟨anchorStirredCoveredBelow60.ref,
         s!"Whole pot ({totalPerm}) < 60 * drop ({sc.dropVol}) -> hit piece is Assur D'Oraisa"⟩
  else if hasSixtyFold sc.pieceVol sc.dropVol then
    .notApplicable iss
      ⟨anchorHitPieceLocal60.ref,
       s!"Hit piece alone ({sc.pieceVol}) >= 60 * drop ({sc.dropVol}) -> permitted"⟩
  else
    .applies iss .doraisa
      ⟨anchorHitPieceAssur.ref,
       s!"Unstirred hit piece ({sc.pieceVol}) < 60 * drop ({sc.dropVol}) -> hit piece itself is Assur D'Oraisa"⟩

/-- Evaluate the **rest of the pot** (after removing the affected piece, if forbidden)
in a YD 92:1–4 *Chanan* drop scenario. -/
def evalRestOfPot
    [ChananOnOtherIssurimRule]
    (sc : ChananDropScenario) : ScopedVerdict :=
  let iss := sc.dropKind.issurId
  if sc.dropVol == 0 then
    .notApplicable iss anchorZeroDrop.toCitation
  else if sc.stirredOrCovered then
    let totalPerm := sc.pieceVol + sc.restOfPotVol
    if hasSixtyFold totalPerm sc.dropVol then
      .notApplicable iss
        ⟨anchorStirredCoveredOk.ref,
         s!"Pot was stirred/covered (gi'es/kis'ah): whole pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> permitted"⟩
    else
      .applies iss .doraisa
        ⟨anchorStirredCoveredBelow60.ref,
         s!"Even with stirring/covering, whole pot ({totalPerm}) < 60 * drop ({sc.dropVol}) -> Assur"⟩
  else if hasSixtyFold sc.pieceVol sc.dropVol then
    .notApplicable iss
      ⟨anchorHitPieceLocal60.ref,
       s!"Piece alone ({sc.pieceVol}) >= 60 * drop ({sc.dropVol}) -> drop is nullified locally, no Chanan"⟩
  else
    let chananFired := chananAppliesForKind sc.dropKind
    if !chananFired then
      let totalPerm := sc.pieceVol + sc.restOfPotVol
      if hasSixtyFold totalPerm sc.dropVol then
        .notApplicable iss
          ⟨anchorMechaberShearIssur.ref,
           s!"Mechaber (SA YD 92:4): no Chanan on She'ar Issurim; piece + rest of pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> rest of pot is permitted"⟩
      else
        .applies iss .doraisa
          ⟨anchorBelowDrop60Doraisa.ref,
           s!"Insufficient 60x in whole pot ({totalPerm}) against original drop ({sc.dropVol})"⟩
    else
      let effForb := effectiveForbiddenVol sc
      if hasSixtyFold sc.restOfPotVol effForb then
        .notApplicable iss
          ⟨anchorChananBbcBitulOk.ref,
           s!"Rest of pot ({sc.restOfPotVol}) >= 60 * effective forbidden volume ({effForb}) -> rest of pot is permitted"⟩
      else if sc.dropKind == .otherTorahIssur &&
              hasSixtyFold sc.restOfPotVol sc.dropVol then
        if sc.hefsedMerubah then
          .needsPosek iss (.assur .derabanan)
            hefsedMerubahQuestion
            anchorHefsedMerubah.toCitation
        else
          .applies iss .derabanan
            ⟨anchorRemaChananShearIssur.ref,
             s!"Chanan b'She'ar Issurim (D'Rabbanan): rest of pot ({sc.restOfPotVol}) >= 60 * drop ({sc.dropVol}) but < 60 * Chanan volume ({effForb})"⟩
      else
        .applies iss .doraisa
          ⟨if sc.dropKind == .milkOnMeat then anchorChananBbcDoraisa.ref else anchorBelowDrop60Doraisa.ref,
           s!"Insufficient 60x in rest of pot ({sc.restOfPotVol}) against effective forbidden volume ({effForb})"⟩

end Seif92_1_4

/-! ### Se'if 98–99 — 60× *Bitul b'Shishim*, *Ein Mevatlin Issur L'Chatchila* & *Ma'amid* -/
namespace Seif98_99

/-!
**SA YD 98:1:** Forbidden flavor in a cooked mixture is nullified *b'dieved* when
`totalPermittedVol ≥ 60 * totalForbiddenVol` (*Bitul b'Shishim*). Below 60×, the mixture
inherits the strictest active forbidden ingredient's `NormTier`.
**SA YD 99:5:** *Ein Mevatlin Issur L'Chatchila* — one may NOT intentionally nullify an
*issur* or proactively rely on 60× *bitul* *l'chatchila* (*D'Rabbanan* / *k'nas*).
Checked AFTER `< 60×` so a `< 60×` *D'Oraisa* mixture is never downgraded!
**SA YD 87:11 / 99:** An intrinsically forbidden sole *Davar HaMa'amid* is never nullified.
-/

def anchorNoIssur : SourceAnchor :=
  { id := "SA.YD.98.no_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 98:1"
    principle := "No forbidden ingredients present in the pot" }

def anchorBitulOk : SourceAnchor :=
  { id := "SA.YD.98.1.bitul_ok", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 98:1"
    principle := "Bitul b'Shishim: b'dieved with >= 60x permitted volume and no non-nullifiable lock -> nullified" }

def anchorBelow60 : SourceAnchor :=
  { id := "SA.YD.98.1.below_60", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 98:1"
    principle := "Insufficient volume for 60x bitul (totalPermittedVol < 60 * totalForbiddenVol) -> pot forbidden at strictest tier" }

def anchorEinMevatlin : SourceAnchor :=
  { id := "SA.YD.99.5.ein_mevatlin", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 99:5"
    principle := "Ein Mevatlin Issur L'Chatchila: cannot rely on 60x bitul l'chatchila or after intentional nullification (k'nas)" }

def anchorMaamidSole : SourceAnchor :=
  { id := "SA.YD.99.maamid_sole", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:11 / 99"
    principle := "An intrinsically forbidden sole coagulant (Davar HaMa'amid) is never nullified" }

/-- Evaluate 60× volume ratio and *Ein Mevatlin Issur L'Chatchila* (SA YD 98:1 & 99:5). -/
def evalRatioAndEinMevatlin
    (iss : IssurId) (tier : NormTier) (permV forbV : Nat)
    (intentional : Bool) (ctx : RulingContext) : ScopedVerdict :=
  if !hasSixtyFold permV forbV then
    .applies iss tier
      ⟨anchorBelow60.ref,
       s!"Insufficient volume for 60x bitul: permitted volume {permV} < 60 * forbidden volume {forbV}"⟩
  else if intentional || ctx == .lchatchila then
    .applies iss .derabanan anchorEinMevatlin.toCitation
  else
    .notApplicable iss
      ⟨anchorBitulOk.ref,
       s!"Nullified in 60x (Bitul b'Shishim): permitted volume {permV} >= 60 * forbidden volume {forbV}"⟩

end Seif98_99

/-! ### Se'if 100–101 — Non-Nullifiable Locks (*Beryah*, *Davar Chashuv*, *Davar HaMa'amid*) -/
namespace Seif100_101

/-!
**SA YD 100:1:** *Beryah Lo Batlah* (`בריה אינה בטלה אפילו באלף`) — a whole, intact
forbidden creature (`isBeryah = true`) is NEVER nullified at any volume.
**SA YD 101:1:** *Chatichah Ha'Re'uyah L'Hiskabed* (`דבר חשוב`, `isDavarChashuv = true`) —
a dignified forbidden piece is not nullified in a mixture.
**SA YD 87:11 / 99:** *Davar HaMa'amid* (`isSoleMaamid = true`) — an intrinsically
forbidden sole coagulant/leavening agent is never nullified.
-/

def anchorBeryah : SourceAnchor :=
  { id := "SA.YD.100.1.beryah", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 100:1"
    principle := "A whole forbidden creature (Beryah) is never nullified even in 1000x" }

def anchorDavarChashuv : SourceAnchor :=
  { id := "SA.YD.101.1.davar_chashuv", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 101:1"
    principle := "A dignified forbidden piece (Chatichah Ha'Re'uyah L'Hiskabed) is not nullified" }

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

/-- Verdict emitted when a non-nullifiable lock prevents *Bitul b'Shishim*. -/
def evalLockVerdict (iss : IssurId) (tier : NormTier) : NonNullifiableLock → ScopedVerdict
  | .beryah       => .applies iss tier anchorBeryah.toCitation
  | .davarChashuv => .applies iss tier anchorDavarChashuv.toCitation
  | .soleMaamid   => .applies iss tier Seif98_99.anchorMaamidSole.toCitation

end Seif100_101

/-! ## Compose Layer — Wiring `Seif92_1_4`, `Seif98_99`, `Seif100_101` & Public API -/

export Seif92_1_4 (ChananOnOtherIssurimRule disputeChananOnOtherIssurim)

-- Canonical `anchorYD*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD92_1_zero_drop              := Seif92_1_4.anchorZeroDrop
abbrev anchorYD92_1_hit_piece_local_60     := Seif92_1_4.anchorHitPieceLocal60
abbrev anchorYD92_1_hit_piece_assur        := Seif92_1_4.anchorHitPieceAssur
abbrev anchorYD92_1_2_stirred_covered_ok   := Seif92_1_4.anchorStirredCoveredOk
abbrev anchorYD92_1_2_stirred_covered_below60 := Seif92_1_4.anchorStirredCoveredBelow60
abbrev anchorYD92_4_chanan_bbc_doraisa     := Seif92_1_4.anchorChananBbcDoraisa
abbrev anchorYD92_4_chanan_bbc_bitul_ok    := Seif92_1_4.anchorChananBbcBitulOk
abbrev anchorYD92_4_mechaber_shear_issur   := Seif92_1_4.anchorMechaberShearIssur
abbrev anchorYD92_4_rema_chanan_shear_issur := Seif92_1_4.anchorRemaChananShearIssur
abbrev anchorYD92_4_hefsed_merubah         := Seif92_1_4.anchorHefsedMerubah
abbrev anchorYD92_4_below_drop_60_doraisa  := Seif92_1_4.anchorBelowDrop60Doraisa

abbrev anchorYD98_no_issur                 := Seif98_99.anchorNoIssur
abbrev anchorYD98_1_bitul_ok               := Seif98_99.anchorBitulOk
abbrev anchorYD98_1_below_60               := Seif98_99.anchorBelow60
abbrev anchorYD99_5_ein_mevatlin           := Seif98_99.anchorEinMevatlin
abbrev anchorYD99_maamid_sole              := Seif98_99.anchorMaamidSole
abbrev anchorYD100_1_beryah                := Seif100_101.anchorBeryah
abbrev anchorYD101_1_davar_chashuv         := Seif100_101.anchorDavarChashuv

/-- Filter positive-volume forbidden items strictly to those carrying the active non-nullifiable lock. -/
def lockedItems (forbItems : List PotIngredient) : Seif100_101.NonNullifiableLock → List PotIngredient
  | .beryah       => forbItems.filter (fun x => x.isBeryah)
  | .davarChashuv => forbItems.filter (fun x => x.isDavarChashuv)
  | .soleMaamid   => forbItems.filter (fun x => x.isSoleMaamid)

/-- Render a multi-ingredient pot scenario into deterministic `PsakReceipt.scenarioFacts`.
Suppresses the misleading `(60x threshold = ...)` annotation when a non-nullifiable lock
overrides 60× nullification (`L1`). -/
def potToScenarioFacts
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) :
    List (String × String) :=
  let permV := totalPermittedVol pot
  let forbV := totalForbiddenVol pot
  let forbItems := pot.filter (fun x => x.isForbidden && x.volume > 0)
  let forbVolStr :=
    match Seif100_101.detectLock forbItems with
    | some _ =>
      if hasSixtyFold permV forbV then
        s!"{forbV} units (non-nullifiable lock active)"
      else
        s!"{forbV} units (60x threshold = {60 * forbV}; non-nullifiable lock also active)"
    | none =>
      s!"{forbV} units (60x threshold = {60 * forbV})"
  [ ("Pot Ingredients", String.intercalate "; " (pot.map PotIngredient.pretty))
  , ("Total Permitted Volume", s!"{permV} units")
  , ("Total Forbidden Volume", forbVolStr)
  , ("Context", ctx.pretty)
  , ("Intentional Nullification (Ein Mevatlin)", if intentional then "Yes" else "No") ]

/-- Render a *Chanan* drop scenario into deterministic `PsakReceipt.scenarioFacts`,
explicitly surfacing the hit piece's own YD 92:1 status (`L2`). -/
def ChananDropScenario.toScenarioFacts (sc : ChananDropScenario) : List (String × String) :=
  let hitPieceStatus :=
    match Seif92_1_4.evalHitPiece sc with
    | .applies _ .doraisa _   => "ASSUR (D'Oraisa — must be removed)"
    | .applies _ .derabanan _ => "ASSUR (D'Rabbanan)"
    | .notApplicable _ _      => "MUTAR"
    | .needsPosek _ _ _ _     => "POSEK BOUNDARY"
  [ ("Drop Kind", sc.dropKind.pretty)
  , ("Drop Volume", s!"{sc.dropVol} units (60x drop = {60 * sc.dropVol})")
  , ("Hit Piece Volume", s!"{sc.pieceVol} units (60x Chanan piece+drop = {60 * (sc.pieceVol + sc.dropVol)})")
  , ("Hit Piece Status (YD 92:1)", hitPieceStatus)
  , ("Rest of Pot Volume", s!"{sc.restOfPotVol} units (whole pot = {sc.pieceVol + sc.restOfPotVol})")
  , ("Pot Stirred or Covered (Gi'es / Kis'ah)", if sc.stirredOrCovered then "Yes" else "No")
  , ("Hefsed Merubah (Substantial Loss)", if sc.hefsedMerubah then "Yes" else "No") ]

/-- Evaluate a multi-ingredient `CookedPot` under *Bitul b'Shishim* (SA YD 98–101).
Checks `< 60×` first (when all forbidden items fail to nullify), and when `≥ 60×` attributes
any non-nullifiable lock (`Seif100_101`) strictly to the locked subset (`lockedItems`), never
misattributing a Rabbinic lock to nullified *D'Oraisa* items! -/
def evalCookedPotBitul (pot : CookedPot) : ScopedVerdict :=
  let forbItems := pot.ingredients.filter (fun x => x.isForbidden && x.volume > 0)
  if forbItems.isEmpty then
    .notApplicable (.custom "Taaruvos") anchorYD98_no_issur.toCitation
  else
    let permV := totalPermittedVol pot.ingredients
    let forbV := totalForbiddenVol pot.ingredients
    let iss := primaryForbiddenIssur forbItems
    let tier := strictestForbiddenTier forbItems
    if !hasSixtyFold permV forbV then
      Seif98_99.evalRatioAndEinMevatlin iss tier permV forbV pot.intentionalNullification pot.ctx
    else
      match Seif100_101.detectLock forbItems with
      | some lock =>
        let locked := lockedItems forbItems lock
        let lockIss := primaryForbiddenIssur locked
        let lockTier := strictestForbiddenTier locked
        Seif100_101.evalLockVerdict lockIss lockTier lock
      | none =>
        Seif98_99.evalRatioAndEinMevatlin iss tier permV forbV pot.intentionalNullification pot.ctx

/-- Functional entrypoint for multi-ingredient pot *Bitul b'Shishim* (SA YD 98–101). -/
def evalPotBitul
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) : ScopedVerdict :=
  evalCookedPotBitul ⟨pot, intentional, ctx⟩

/-- Effective forbidden volume for the rest of the pot in a YD 92:1–4 *Chanan* drop scenario. -/
def effectiveForbiddenVolForPot
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : Nat :=
  Seif92_1_4.effectiveForbiddenVol sc

/-- Evaluate the **hit piece itself** in a YD 92:1–4 drop scenario. -/
def evalChananHitPiece (sc : ChananDropScenario) : ScopedVerdict :=
  Seif92_1_4.evalHitPiece sc

/-- Evaluate the **rest of the pot** in a YD 92:1–4 *Chanan* drop scenario. -/
def evalChananRestOfPot
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : ScopedVerdict :=
  Seif92_1_4.evalRestOfPot sc

/-- Alias for `evalChananRestOfPot` evaluating a YD 92:1–4 *Chanan* drop scenario. -/
def evalChananDrop
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : ScopedVerdict :=
  evalChananRestOfPot sc

/-- Trace-guided `DisputeTree` evaluator for a YD 92:1–4 *Chanan* drop scenario.
Only queries `disputeChananOnOtherIssurim` when `dropVol > 0`, unstirred,
`pieceVol < 60 * dropVol`, AND `dropKind = .otherTorahIssur`; on all other
paths (zero drop, stirred/covered, local 60×, or `.milkOnMeat`), it returns
a `.leaf` directly with O(1) zero branching! -/
def evalChananRestOfPotTree (sc : ChananDropScenario) : DisputeTree ScopedVerdict :=
  if sc.dropVol == 0 || sc.stirredOrCovered || hasSixtyFold sc.pieceVol sc.dropVol then
    .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananRestOfPot sc)
  else
    match sc.dropKind with
    | .milkOnMeat =>
      .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananRestOfPot sc)
    | .otherTorahIssur => do
      let applies ← DisputeTree.ask disputeChananOnOtherIssurim
      letI : ChananOnOtherIssurimRule := ⟨applies⟩
      pure (evalChananRestOfPot sc)

/-- Alias for `evalChananRestOfPotTree`. -/
def evalChananDropTree (sc : ChananDropScenario) : DisputeTree ScopedVerdict :=
  evalChananRestOfPotTree sc

/-- Dispute-driven `HalachicResolution` for a YD 92:1–4 *Chanan* drop scenario
(trace-guided via `DisputeTree`: zero `allConfigs` enumeration!). -/
def evalChananResolution (sc : ChananDropScenario) : HalachicResolution :=
  (combineVerdictTrees [evalChananRestOfPotTree sc]).toResolution

end HalachaLib.YorehDeah.Taaruvos
