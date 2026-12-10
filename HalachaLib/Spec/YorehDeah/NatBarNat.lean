import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.NatBarNat` — Shulchan Aruch Yoreh De'ah Simanim 95–96, 103

Pure, human-auditable halachic specification for utensil-mediated flavor absorption (*Bliyos*),
*Nosen Ta'am Bar Nosen Ta'am (Nat bar Nat)*, *Davar Charif*, and *Eino Ben Yomo* (*Nat Lifgam*)
(SA & Rema YD 95:1–2, 96:1–4, 103:5–6).

**Architectural Invariants:**
1. **One-Way Import Boundary**: Imports ONLY `HalachaLib.Core` and `HalachaLib.Ontology`
   — strictly ZERO imports from `HalachaLib.Proofs.*`, ZERO proof tactics, and ZERO
   `theorem` boilerplate.
2. **Isolated `SeifNN` Micro-Modules**:
   - `Seif95_1_2`: *Nat bar Nat d'Heteira* vs. *d'Issura*, dirty residue *B'Ein*,
     `NatBarNatLchatchilaRule`, and `disputeNatBarNatLchatchila`.
   - `Seif96`: *Davar Charif* breaking *Nat bar Nat* in *Ben Yomo* utensils and
     rejuvenating *Eino Ben Yomo* (*achulei m'chalyah l'shvach*),
     `CharifRejuvenatesEinoBenYomoRule`, and `disputeCharifEinoBenYomo` /
     `disputeCharifRejuvenatesEinoBenYomo`.
   - `Seif103_5_6`: *Eino Ben Yomo* / *Nat Lifgam* 24-hour rule & dirty utensil
     residue transfer (`classifyUtensilTransfer`, `evalLifgamIssur`).
3. **Exhaustive Domain Matching (Rule A)**: Zero catch-all wildcards (`_ =>`) on
   `FlavorKind` / `FlavorStatus` or `RulingContext`.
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

def FlavorKind.pretty : FlavorKind → String
  | .pareve             => "pareve"
  | .meat               => "meat (fleishig)"
  | .dairy              => "dairy (milchig)"
  | .nonKosherIssur iss => s!"non-kosher ({iss.pretty})"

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

def Utensil.pretty (u : Utensil) : String :=
  let recency := if u.benYomo then "Ben Yomo (<=24h)" else "Eino Ben Yomo (>24h)"
  let cleanliness := if u.hasActualResidueBein then "dirty (actual residue b'ein)" else "clean"
  s!"{u.absorbed.pretty} utensil ({cleanliness}, {recency})"

/-- Effective flavor state acquired by a pareve food after being cooked hot in a `Utensil`. -/
inductive TransferredFlavor where
  | none                                         -- completely pareve
  | directResidue (kind : FlavorKind)            -- actual *b'ein* residue (NOT Nat bar Nat!)
  | fullDegreeFromCharif (kind : FlavorKind)     -- YD 96: *charif* upgrades transfer to full taste
  | secondDegreeNatBarNat (kind : FlavorKind)    -- YD 95: clean *benYomo* pot → pareve food (*Nat bar Nat*)
  | lifgamStale (kind : FlavorKind)              -- YD 103:5: *Eino Ben Yomo* (*Nat Lifgam*)
  deriving DecidableEq, Repr

def TransferredFlavor.pretty : TransferredFlavor → String
  | .none                         => "none (completely pareve)"
  | .directResidue k              => s!"direct actual residue b'ein ({k.pretty})"
  | .fullDegreeFromCharif k       => s!"full-degree flavor via Davar Charif ({k.pretty})"
  | .secondDegreeNatBarNat k      => s!"second-degree Nat bar Nat ({k.pretty})"
  | .lifgamStale k                => s!"stale Nat Lifgam ({k.pretty})"

/-- Render a *Nat bar Nat* utensil scenario into deterministic `PsakReceipt.scenarioFacts`. -/
def natBarNatScenarioFacts
    (u : Utensil) (isCharif : Bool) (companion : FlavorStatus)
    (ctx : RulingContext) (cookedWithCompanion : Bool := false) :
    List (String × String) :=
  [ ("Utensil", u.pretty)
  , ("Cooked Food Pungent / Sharp (Davar Charif)", if isCharif then "Yes" else "No")
  , ("Companion Food", companion.pretty)
  , ("Cooked Together With Companion", if cookedWithCompanion then "Yes" else "No (eaten alongside)")
  , ("Context", ctx.pretty) ]

/-! ## Isolated Se'if Micro-Modules (SA & Rema YD 95–96, 103) -/

/-! ### Se'if 95:1–2 — *Nat bar Nat d'Heteira* vs. *d'Issura* & Direct Residue *B'Ein* -/
namespace Seif95_1_2

/-!
**SA YD 95:1:**
- A dirty utensil with tangible residue (*mamashus b'ein*) transfers direct substance (NOT
  *Nat bar Nat*): non-kosher residue is *Assur D'Oraisa*; meat/dairy residue is *Assur D'Oraisa*
  if cooked with the opposite food and *Assur D'Rabbanan* if eaten cold alongside it (SA YD 87:1).
- *Nat bar Nat d'Issura* (clean *ben yomo* non-kosher utensil) is *Assur D'Oraisa* *L'Kuli Alma*
  (assuming `< 60×`); the *Nat bar Nat* leniency applies ONLY to *d'Heteira*.

**SA & Rema YD 95:1–2:**
- **Mechaber (SA 95:1–2, Rambam/Rashba):** Non-charif pareve food cooked in a clean *ben yomo*
  meat/dairy utensil (*Nat bar Nat d'Heteira*) may be eaten with the opposite food even *l'chatchila*.
- **Rema (YD 95:2, Tosafos/Rosh, Shach s.k. 3–6, Taz s.k. 3–4):** Forbidden *l'chatchila*
  (*D'Rabbanan*), permitted *b'dieved* *L'Kuli Alma*.
-/

def anchorParevePot : SourceAnchor :=
  { id := "SA.YD.95.pareve_pot", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1–2"
    principle := "Pareve food cooked in a pareve utensil (or whose absorbed flavor does not conflict with companion) has no Basar B'Chalav prohibition" }

def anchorDirectResidueIssur : SourceAnchor :=
  { id := "SA.YD.95.1.direct_residue_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 / 98"
    principle := "Utensil had actual non-kosher residue (b'ein) -> direct transfer (not Nat bar Nat), Assur D'Oraisa" }

def anchorDirectResidueBbcCooked : SourceAnchor :=
  { id := "SA.YD.95.1.direct_residue_bbc_cooked", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 & 87:1"
    principle := "Actual meat/dairy residue (b'ein) transferred to food and cooked with opposite food -> Assur D'Oraisa" }

def anchorDirectResidueBbcCold : SourceAnchor :=
  { id := "SA.YD.95.1.direct_residue_bbc_cold", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 & 87:1"
    principle := "Actual meat/dairy residue (b'ein) transferred to food and eaten cold with opposite food -> Assur D'Rabbanan" }

def anchorDissura : SourceAnchor :=
  { id := "SA.YD.95.1.dissura", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1"
    principle := "Nat bar Nat d'Issura (clean Ben Yomo non-kosher pot) is forbidden D'Oraisa — leniency applies only to d'Heteira (assuming < 60x)" }

def anchorDheteiraMechaber : SourceAnchor :=
  { id := "SA.YD.95.1_2.dheteira_mechaber", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1–2 (Mechaber)"
    principle := "Nat bar Nat d'Heteira is permitted even l'chatchila to eat with the opposite food type" }

def anchorDheteiraRemaLchatchila : SourceAnchor :=
  { id := "REMA.YD.95.2.dheteira_lchatchila", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2"
    principle := "Ashkenaz practice forbids eating Nat bar Nat d'Heteira with the opposite type l'chatchila (D'Rabbanan; permitted b'dieved)" }

def anchorDheteiraBdieved : SourceAnchor :=
  { id := "SA_REMA.YD.95.2.dheteira_bdieved", corpus := .shulchanAruch, division := "YD"
    ref := "SA & Rema YD 95:2"
    principle := "Nat bar Nat d'Heteira is permitted b'dieved L'Kuli Alma" }

def anchorNonKosherCompanion : SourceAnchor :=
  { id := "SA.YD.79.1", corpus := .shulchanAruch, division := "YD"
    ref := "Vayikra 11 / SA YD 79"
    principle := "Consuming food alongside or cooked with a non-kosher companion is Assur D'Oraisa" }

def anchorTransferDirectResidue : SourceAnchor :=
  { id := "SA.YD.95.1.transfer_direct_residue", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1"
    principle := "Dirty utensil with tangible residue (be'ein) transfers direct flavor regardless of 24-hour age" }

def anchorTransferBenYomoNatBarNat : SourceAnchor :=
  { id := "SA.YD.95.1.transfer_ben_yomo_nat_bar_nat", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1–2"
    principle := "Clean ben-yomo utensil transfers second-degree flavor (Nat bar Nat) to mild pareve food" }

/-- Dispute F (SA YD 95:1–2 Mechaber vs. Rema): Is *Nat bar Nat d'Heteira*
permitted *l'chatchila* to eat with the opposite food type (e.g., pareve fish
cooked in a clean `benYomo` dairy pot eaten with meat)?
- `true`  (Mechaber / Sefard): Permitted even *l'chatchila*!
- `false` (Rema / Ashkenaz): Forbidden *l'chatchila*, permitted *b'dieved*. -/
class NatBarNatLchatchilaRule where
  permitsLchatchila : Bool

def disputeNatBarNatLchatchila : DisputeMeta :=
  { id           := "YD95:2.natBarNatLchatchila"
    title        := "Nat bar Nat d'Heteira L'Chatchila (Clean Ben Yomo Pot)"
    source       := "SA & Rema YD 95:1–2"
    trueLabel    := "Permitted even l'chatchila to eat with the opposite food type"
    trueAnchors  := ["Mechaber (SA 95:1–2)", "Rambam/Rashba", "Sefard practice"]
    falseLabel   := "Forbidden l'chatchila (permitted b'dieved if already mixed)"
    falseAnchors := ["Rema (YD 95:2)", "Tosafos/Rosh", "Ashkenaz practice"] }

/-- Evaluate direct meat/dairy residue *b'ein* conflicting with companion food (SA YD 95:1 & 87:1). -/
def evalDirectResidueBbcConflict (cookedWithCompanion : Bool) : ScopedVerdict :=
  if cookedWithCompanion then
    .applies .basarBeChalav .doraisa anchorDirectResidueBbcCooked.toCitation
  else
    .applies .basarBeChalav .derabanan anchorDirectResidueBbcCold.toCitation

/-- Evaluate conflicting *Nat bar Nat d'Heteira* (clean *Ben Yomo* meat/dairy pot, non-charif). -/
def evalSecondDegreeConflict
    [natRule : NatBarNatLchatchilaRule] (ctx : RulingContext) : ScopedVerdict :=
  match ctx with
  | .bdieved =>
    .notApplicable .basarBeChalav anchorDheteiraBdieved.toCitation
  | .lchatchila =>
    if natRule.permitsLchatchila then
      .notApplicable .basarBeChalav anchorDheteiraMechaber.toCitation
    else
      .applies .basarBeChalav .derabanan anchorDheteiraRemaLchatchila.toCitation

end Seif95_1_2

/-! ### Se'if 96 — *Davar Charif* (Sharp/Pungent Food Breaking *Nat bar Nat* & Rejuvenating *Eino Ben Yomo*) -/
namespace Seif96

/-!
**SA & Rema YD 96:1–4 (with Rema YD 95:2 & 103:6):**
- A sharp/pungent food (*Davar Charif*, e.g., onion, garlic, radish) cooked in a *Ben Yomo*
  meat/dairy pot acquires full meat/dairy status (breaks *Nat bar Nat* *L'Kuli Alma*):
  cooking with the opposite food is *Assur D'Oraisa*, eating cold alongside is *Assur D'Rabbanan*.
- In a clean *Eino Ben Yomo* (>24h) utensil:
  - **Rema (YD 96 & 103:6, Shach 96:18, Taz 96:11):** *Charif* rejuvenates stale *bliyos* back
    to favorable taste (*achulei m'chalyah l'shvach*), forbidding meat/dairy (*D'Rabbanan*) or
    non-kosher (*D'Oraisa* in model).
  - **Mechaber (SA 96 & 103:6):** *Eino Ben Yomo* remains *Nat Lifgam* absent *duchka d'sakina*.
-/

def anchorCharifBenYomoCooked : SourceAnchor :=
  { id := "REMA.YD.95.2_96.4.charif_ben_yomo_cooked", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2 / YD 96:4"
    principle := "Davar Charif cooked in a Ben Yomo pot acquires full meat/dairy status; cooking with opposite food -> Assur D'Oraisa" }

def anchorCharifBenYomoCold : SourceAnchor :=
  { id := "REMA.YD.95.2_96.4.charif_ben_yomo_cold", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2 / YD 96:4"
    principle := "Davar Charif cooked in a Ben Yomo pot acquires full meat/dairy status (no Nat bar Nat); eating cold with opposite food -> Assur D'Rabbanan" }

def anchorCharifIssur : SourceAnchor :=
  { id := "SA.YD.96.1_4.charif_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 96:1–4 / 103:6"
    principle := "Sharp food (Davar Charif) cooked in a non-kosher pot absorbed full non-kosher flavor -> Assur D'Oraisa" }

def anchorCharifEinoBenYomo : SourceAnchor :=
  { id := "REMA.YD.96.charif_eino_ben_yomo", corpus := .rema, division := "YD"
    ref := "Rema YD 96 / 103:6"
    principle := "Davar Charif rejuvenates Eino Ben Yomo bliyos back to favorable taste (achulei m'chalyah l'shvach)" }

def anchorCharifEinoBenYomoMechaber : SourceAnchor :=
  { id := "SA.YD.96.charif_eino_ben_yomo_mechaber", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 96 & 103:6 (Mechaber)"
    principle := "Mechaber: Eino Ben Yomo pot remains Nat Lifgam even with Davar Charif (outside duchka d'sakina)" }

def anchorTransferBenYomoCharif : SourceAnchor :=
  { id := "SA.YD.96.1.transfer_ben_yomo_charif", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 96:1–4"
    principle := "Sharp food (Davar Charif) cooked in a ben-yomo utensil absorbs full direct flavor (breaks Nat bar Nat)" }

/-- Dispute G (SA YD 96 & 103:6): Does a sharp/pungent food (*Davar Charif*,
e.g., onion, garlic, lemon) rejuvenate the stale absorbed taste of an
*Eino Ben Yomo* (>24h) utensil back to full favorable taste (*l'shvach*)?
- `true`  (Rema / Ashkenaz): Yes — *achulei m'chalyah l'shvach*!
- `false` (Mechaber / Sefard): No — *Eino Ben Yomo* remains *Nat Lifgam*. -/
class CharifRejuvenatesEinoBenYomoRule where
  rejuvenatesStaleTaste : Bool

def disputeCharifEinoBenYomo : DisputeMeta :=
  { id           := "YD96.charifRejuvenatesEinoBenYomo"
    title        := "Davar Charif Cooked in an Eino Ben Yomo Utensil"
    source       := "SA & Rema YD 96 / 103:6"
    trueLabel    := "Charif rejuvenates stale bliyos back to favorable taste (l'shvach)"
    trueAnchors  := ["Rema (YD 96 & 103:6)", "Ashkenaz practice"]
    falseLabel   := "Eino Ben Yomo remains Nat Lifgam even with Charif"
    falseAnchors := ["Mechaber (SA 96 & 103:6)", "Sefard practice"] }

/-- Alias matching canonical name `disputeCharifRejuvenatesEinoBenYomo`. -/
abbrev disputeCharifRejuvenatesEinoBenYomo := disputeCharifEinoBenYomo

/-- Evaluate a *Davar Charif* meat/dairy flavor conflict (Rema YD 95:2 / YD 96:4 / YD 103:6). -/
def evalCharifMeatDairyConflict (benYomo cookedWithCompanion : Bool) : ScopedVerdict :=
  if benYomo then
    if cookedWithCompanion then
      .applies .basarBeChalav .doraisa anchorCharifBenYomoCooked.toCitation
    else
      .applies .basarBeChalav .derabanan anchorCharifBenYomoCold.toCitation
  else
    .applies .basarBeChalav .derabanan anchorCharifEinoBenYomo.toCitation

end Seif96

/-! ### Se'if 103:5–6 — *Eino Ben Yomo* (*Nat Lifgam*) 24-Hour Rule & Dirty Residue *B'Ein* -/
namespace Seif103_5_6

/-!
**SA YD 103:5:** A clean *Eino Ben Yomo* (>24 hours since last hot use) utensil imparts
detrimental/stale taste (*Nosen Ta'am Lifgam*):
- Non-kosher *Eino Ben Yomo* utensil: permitted *b'dieved* *L'Kuli Alma* (non-charif), but
  using it *l'chatchila* is forbidden *D'Rabbanan* (*gezeirah atu Ben Yomo*, YD 103:5 / 93:1).
- Meat/dairy *Eino Ben Yomo* utensil: non-charif pareve food may be eaten with the opposite
  food type *L'Kuli Alma*.
**Rema YD 103:6:** Cross-references YD 96 *Davar Charif* rejuvenation (*achulei m'chalyah l'shvach*).
-/

def anchorEinoBenYomoIssurBdieved : SourceAnchor :=
  { id := "SA.YD.103.5.eino_ben_yomo_issur_bdieved", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:5"
    principle := "Clean Eino Ben Yomo non-kosher pot imparts stale flavor (Nat Lifgam) -> permitted b'dieved" }

def anchorEinoBenYomoIssurLchatchila : SourceAnchor :=
  { id := "SA.YD.103.5.eino_ben_yomo_issur_lchatchila", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:5 / 93:1"
    principle := "Cooking l'chatchila in an Eino Ben Yomo non-kosher pot is forbidden D'Rabbanan (gezeirah atu Ben Yomo)" }

def anchorEinoBenYomoBbc : SourceAnchor :=
  { id := "SA.YD.103.5.eino_ben_yomo_bbc", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:2 & 103:5"
    principle := "Clean Eino Ben Yomo meat/dairy pot imparts stale taste (Nat Lifgam) -> pareve food may be eaten with opposite type" }

def anchorCharifRejuvenation : SourceAnchor :=
  { id := "REMA.YD.103.6.charif_rejuvenation", corpus := .rema, division := "YD"
    ref := "Rema YD 103:6 & YD 96"
    principle := "Sharp/pungent food (Davar Charif) rejuvenates stale Eino Ben Yomo bliyos back to favorable taste (achulei m'chalyah l'shvach)" }

def anchorTransferEinoBenYomoLifgam : SourceAnchor :=
  { id := "SA.YD.103.5.transfer_eino_ben_yomo_lifgam", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:5"
    principle := "Clean eino ben-yomo utensil (>24h) imparts stale/impaired flavor (Nat Lifgam)" }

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

/-- Evaluate stale *Nat Lifgam* flavor from an *Eino Ben Yomo* non-kosher utensil (SA YD 103:5). -/
def evalLifgamIssur (iss : IssurId) (ctx : RulingContext) : ScopedVerdict :=
  match ctx with
  | .bdieved    => .notApplicable iss anchorEinoBenYomoIssurBdieved.toCitation
  | .lchatchila => .applies iss .derabanan anchorEinoBenYomoIssurLchatchila.toCitation

end Seif103_5_6

/-! ## Compose Layer — Wiring `Seif95_1_2`, `Seif96`, `Seif103_5_6` & Public API -/

export Seif95_1_2 (NatBarNatLchatchilaRule disputeNatBarNatLchatchila)
export Seif96 (CharifRejuvenatesEinoBenYomoRule disputeCharifEinoBenYomo disputeCharifRejuvenatesEinoBenYomo)

-- Canonical `anchorYD*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD95_pareve_pot               := Seif95_1_2.anchorParevePot
abbrev anchorYD95_1_direct_residue_issur   := Seif95_1_2.anchorDirectResidueIssur
abbrev anchorYD95_1_direct_residue_bbc_cooked := Seif95_1_2.anchorDirectResidueBbcCooked
abbrev anchorYD95_1_direct_residue_bbc_cold := Seif95_1_2.anchorDirectResidueBbcCold
abbrev anchorYD95_1_dissura                := Seif95_1_2.anchorDissura
abbrev anchorYD95_1_2_dheteira_mechaber    := Seif95_1_2.anchorDheteiraMechaber
abbrev anchorYD95_2_dheteira_lchatchila    := Seif95_1_2.anchorDheteiraRemaLchatchila
abbrev anchorYD95_2_dheteira_bdieved       := Seif95_1_2.anchorDheteiraBdieved
abbrev anchorYD79_1_non_kosher_companion   := Seif95_1_2.anchorNonKosherCompanion

abbrev anchorYD96_4_charif_ben_yomo_cooked := Seif96.anchorCharifBenYomoCooked
abbrev anchorYD96_4_charif_ben_yomo_cold   := Seif96.anchorCharifBenYomoCold
abbrev anchorYD96_1_4_charif_issur         := Seif96.anchorCharifIssur
abbrev anchorYD96_charif_eino_ben_yomo     := Seif96.anchorCharifEinoBenYomo
abbrev anchorYD96_charif_eino_ben_yomo_mechaber := Seif96.anchorCharifEinoBenYomoMechaber

abbrev anchorYD103_5_eino_ben_yomo_issur_bdieved    := Seif103_5_6.anchorEinoBenYomoIssurBdieved
abbrev anchorYD103_5_eino_ben_yomo_issur_lchatchila := Seif103_5_6.anchorEinoBenYomoIssurLchatchila
abbrev anchorYD103_5_eino_ben_yomo_bbc              := Seif103_5_6.anchorEinoBenYomoBbc
abbrev anchorYD103_6_charif_rejuvenation            := Seif103_5_6.anchorCharifRejuvenation

abbrev anchorYD95_1_transfer_direct_residue         := Seif95_1_2.anchorTransferDirectResidue
abbrev anchorYD95_1_transfer_ben_yomo_nat_bar_nat   := Seif95_1_2.anchorTransferBenYomoNatBarNat
abbrev anchorYD96_1_transfer_ben_yomo_charif        := Seif96.anchorTransferBenYomoCharif
abbrev anchorYD103_5_transfer_eino_ben_yomo_lifgam  := Seif103_5_6.anchorTransferEinoBenYomoLifgam

/-- Bundled configuration for the two Nat-bar-Nat / Charif disputes. -/
structure ShitaNatBarNat where
  natBarNatLchatchila : NatBarNatLchatchilaRule
  charifEinoBenYomo   : CharifRejuvenatesEinoBenYomoRule

/-- Map a `ShitaNatBarNat` bundle to a dispute valuation `String → Bool`. -/
def ShitaNatBarNat.toValuation (s : ShitaNatBarNat) (id : String) : Bool :=
  if id == disputeNatBarNatLchatchila.id then s.natBarNatLchatchila.permitsLchatchila
  else if id == disputeCharifEinoBenYomo.id then s.charifEinoBenYomo.rejuvenatesStaleTaste
  else false

/-- Step 1 of the kitchen pipeline: Compute the `TransferredFlavor` absorbed by a
pareve food (`isCharif`) when cooked hot inside `pot : Utensil`. -/
def cookPareveInUtensil
    [CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (isCharif : Bool) : TransferredFlavor :=
  Seif103_5_6.classifyUtensilTransfer pot isCharif

/-- Step 2 of the kitchen pipeline: Evaluate consuming that cooked pareve food
alongside (`cookedWithCompanion = false`) or cooked together with
(`cookedWithCompanion = true`) a `companion : FlavorKind` in context
`ctx : RulingContext` (`lchatchila | bdieved`). Exhaustive over all constructors (zero wildcards). -/
def evalEatCookedPareveWith
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (ctx : RulingContext)
    (cookedWithCompanion : Bool := false) : ScopedVerdict :=
  match companion with
  | .nonKosherIssur iss =>
    .applies iss .doraisa anchorYD79_1_non_kosher_companion.toCitation
  | .pareve | .meat | .dairy =>
    match cookPareveInUtensil pot isCharif with
    | .none =>
      .notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation
    | .directResidue (.nonKosherIssur iss) =>
      .applies iss .doraisa anchorYD95_1_direct_residue_issur.toCitation
    | .directResidue .pareve =>
      .notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation
    | .directResidue .meat =>
      if FlavorKind.conflictsBasarBeChalav .meat companion then
        Seif95_1_2.evalDirectResidueBbcConflict cookedWithCompanion
      else
        .notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation
    | .directResidue .dairy =>
      if FlavorKind.conflictsBasarBeChalav .dairy companion then
        Seif95_1_2.evalDirectResidueBbcConflict cookedWithCompanion
      else
        .notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation
    | .fullDegreeFromCharif (.nonKosherIssur iss) =>
      .applies iss .doraisa anchorYD96_1_4_charif_issur.toCitation
    | .fullDegreeFromCharif .pareve =>
      .notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation
    | .fullDegreeFromCharif .meat =>
      if FlavorKind.conflictsBasarBeChalav .meat companion then
        Seif96.evalCharifMeatDairyConflict pot.benYomo cookedWithCompanion
      else
        .notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation
    | .fullDegreeFromCharif .dairy =>
      if FlavorKind.conflictsBasarBeChalav .dairy companion then
        Seif96.evalCharifMeatDairyConflict pot.benYomo cookedWithCompanion
      else
        .notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation
    | .secondDegreeNatBarNat (.nonKosherIssur iss) =>
      .applies iss .doraisa anchorYD95_1_dissura.toCitation
    | .secondDegreeNatBarNat .pareve =>
      .notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation
    | .secondDegreeNatBarNat .meat =>
      if FlavorKind.conflictsBasarBeChalav .meat companion then
        Seif95_1_2.evalSecondDegreeConflict ctx
      else
        .notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation
    | .secondDegreeNatBarNat .dairy =>
      if FlavorKind.conflictsBasarBeChalav .dairy companion then
        Seif95_1_2.evalSecondDegreeConflict ctx
      else
        .notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation
    | .lifgamStale (.nonKosherIssur iss) =>
      Seif103_5_6.evalLifgamIssur iss ctx
    | .lifgamStale .pareve =>
      .notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation
    | .lifgamStale .meat =>
      if FlavorKind.conflictsBasarBeChalav .meat companion then
        .notApplicable .basarBeChalav anchorYD103_5_eino_ben_yomo_bbc.toCitation
      else
        .notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation
    | .lifgamStale .dairy =>
      if FlavorKind.conflictsBasarBeChalav .dairy companion then
        .notApplicable .basarBeChalav anchorYD103_5_eino_ben_yomo_bbc.toCitation
      else
        .notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation

/-- Alias for `evalEatCookedPareveWith`. -/
def evalCookAndEat
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (ctx : RulingContext) (cookedWithCompanion : Bool := false) : ScopedVerdict :=
  evalEatCookedPareveWith u isCharif eatenWith ctx cookedWithCompanion

/-- Trace-guided `DisputeTree` evaluator for the multi-hop utensil pipeline.
Uses exhaustive matching over `FlavorKind` and queries ONLY the single dispute
axis actually reached by control flow (0 disputes on settled paths, at most 1
dispute on contested paths). -/
def evalEatCookedPareveWithTree
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (ctx : RulingContext)
    (cookedWithCompanion : Bool := false) : DisputeTree ScopedVerdict :=
  match companion with
  | .nonKosherIssur _ =>
    .leaf (letI : NatBarNatLchatchilaRule := ⟨true⟩
           letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
           evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion)
  | .pareve | .meat | .dairy =>
    match pot.absorbed with
    | .pareve =>
      .leaf (letI : NatBarNatLchatchilaRule := ⟨true⟩
             letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
             evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion)
    | .nonKosherIssur _ =>
      if !pot.hasActualResidueBein && !pot.benYomo && isCharif then do
        let rej ← DisputeTree.ask disputeCharifEinoBenYomo
        letI : NatBarNatLchatchilaRule := ⟨true⟩
        letI : CharifRejuvenatesEinoBenYomoRule := ⟨rej⟩
        pure (evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion)
      else
        .leaf (letI : NatBarNatLchatchilaRule := ⟨true⟩
               letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
               evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion)
    | .meat | .dairy =>
      if !pot.hasActualResidueBein && !pot.benYomo && isCharif then do
        let rej ← DisputeTree.ask disputeCharifEinoBenYomo
        letI : NatBarNatLchatchilaRule := ⟨true⟩
        letI : CharifRejuvenatesEinoBenYomoRule := ⟨rej⟩
        pure (evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion)
      else if !pot.hasActualResidueBein && pot.benYomo && !isCharif &&
              pot.absorbed.conflictsBasarBeChalav companion && ctx == .lchatchila then do
        let perm ← DisputeTree.ask disputeNatBarNatLchatchila
        letI : NatBarNatLchatchilaRule := ⟨perm⟩
        letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
        pure (evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion)
      else
        .leaf (letI : NatBarNatLchatchilaRule := ⟨true⟩
               letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
               evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion)

/-- Alias for `evalEatCookedPareveWithTree`. -/
def evalCookAndEatTree
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (ctx : RulingContext) (cookedWithCompanion : Bool := false) : DisputeTree ScopedVerdict :=
  evalEatCookedPareveWithTree u isCharif eatenWith ctx cookedWithCompanion

/-- Primary dispute-driven `HalachicResolution` for the multi-hop utensil pipeline
(trace-guided via `DisputeTree`: zero `allCfgs` enumeration!). -/
def evalNatBarNatResolution
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (ctx : RulingContext)
    (cookedWithCompanion : Bool := false) : HalachicResolution :=
  (combineVerdictTrees
    [evalEatCookedPareveWithTree pot isCharif companion ctx cookedWithCompanion]).toResolution

end HalachaLib.YorehDeah.NatBarNat
