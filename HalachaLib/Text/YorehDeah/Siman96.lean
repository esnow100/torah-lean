import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman96

/-!
# `HalachaLib.Text.YorehDeah.Siman96` — Dispute Labels, Primary-Source Anchors & Scope Cards (YD 96:1 & 96:3)

All human-readable prose, dispute metadata (`DisputeMeta`), citation cards (`SourceAnchor`),
receipt scope boundaries, and thin `ScopedVerdict` adapters for SA & Rema YD 96:1 & 96:3 (*Davar Charif*).
Strictly separated from `Spec/YorehDeah/Siman96.lean` and `Proofs/YorehDeah/Siman96.lean` for fast
text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman96

open HalachaLib

/-! ## 1. Display Helpers (Rule A Exhaustive) -/

def Seif01.CharifBbcOutcome.pretty : CharifBbcOutcome → String
  | .sixtyFoldCookLchatchila true  => "Cannot deliberately cook Davar Charif in Ben Yomo meat/dairy pot relying on 60x (Assur D'Rabbanan)"
  | .sixtyFoldCookLchatchila false => "Cannot deliberately cook Davar Charif in Eino Ben Yomo meat/dairy pot relying on 60x (Assur D'Rabbanan)"
  | .sixtyFoldRemaLchatchila       => "Even with 60x, Rema forbids Ben Yomo pot food with opposite type l'chatchila (Assur D'Rabbanan)"
  | .sixtyFoldPermittedLchatchila  => "Davar Charif has >= 60x against absorbed meat/dairy bliyos -> nullified (Mutar)"
  | .sixtyFoldPermittedBdieved     => "Davar Charif cooked in meat/dairy pot has >= 60x -> permitted b'dieved (Mutar)"
  | .benYomoCooked                 => "Davar Charif in Ben Yomo pot without 60x cooked with opposite type (Assur D'Oraisa)"
  | .benYomoCold                   => "Davar Charif in Ben Yomo pot without 60x eaten cold with opposite type (Assur D'Rabbanan)"
  | .einoBenYomo                   => "Davar Charif rejuvenating Eino Ben Yomo bliyos without 60x with opposite type (Assur D'Rabbanan)"

/-! ## 2. Active *Machlokes* Display Metadata (`DisputeMeta`, PR #5 Audit #10) -/

def Seif01.disputeCharifRejuvenatesEinoBenYomo : DisputeMeta :=
  { id           := "YD96.charifRejuvenatesEinoBenYomo"
    title        := "Davar Charif Cooked in an Eino Ben Yomo Utensil"
    source       := "SA YD 103:6 & Rema YD 95:2 / 96:1"
    trueLabel    := "Charif rejuvenates stale bliyos back to favorable taste (l'shvach)"
    trueAnchors  := ["Mechaber (SA 103:6 — own hachra'ah in BY)", "Rema (YD 95:2 & 96:1)", "Ashkenaz practice"]
    falseLabel   := "Eino Ben Yomo remains Nat Lifgam (lenient non-knife opinions)"
    falseAnchors := ["Lenient Rishonim (Maharam/Rashba view)", "Sefardic poskim lenient on heter non-knife charif"] }

/-- Alias for `Seif01.disputeCharifRejuvenatesEinoBenYomo`. -/
abbrev Seif01.disputeCharifEinoBenYomo := Seif01.disputeCharifRejuvenatesEinoBenYomo

export Seif01 (disputeCharifRejuvenatesEinoBenYomo disputeCharifEinoBenYomo)

/-! ## 3. Primary-Source Citation Anchors (`SourceAnchor`) -/

/-! ### Se'if 96:1 Anchors -/

def Seif01.anchorTransferBenYomoCharif : SourceAnchor :=
  { id := "SA.YD.96.1.transfer_ben_yomo_charif", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 96:1"
    principle := "Sharp food (Davar Charif) cooked in a ben-yomo utensil absorbs full direct flavor (breaks Nat bar Nat)" }

def Seif01.anchorCharifIssur : SourceAnchor :=
  { id := "SA.YD.96.1_4.charif_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 96:1 & 103:6"
    principle := "Sharp food (Davar Charif) cooked in a non-kosher pot without 60x absorbed full non-kosher flavor -> Assur D'Oraisa" }

def Seif01.anchorCharifSixtyFoldCookLchatchilaEinoBenYomo : SourceAnchor :=
  { id := "SA.YD.96.1.charif_60x_cook_lchatchila_eino_ben_yomo", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:6 / Rema YD 95:2"
    principle := "Cannot deliberately cook Davar Charif in an Eino Ben Yomo meat/dairy pot to rely on 60x nullification l'chatchila" }

def Seif01.anchorCharifEinoBenYomo : SourceAnchor :=
  { id := "REMA.YD.96.charif_eino_ben_yomo", corpus := .rema, division := "YD"
    ref := "SA YD 103:6 / Rema YD 95:2 & 96:1"
    principle := "Davar Charif rejuvenates Eino Ben Yomo bliyos back to favorable taste (achulei m'chalyah l'shvach) without 60x -> Assur D'Rabbanan" }

def Seif01.anchorCharifEinoBenYomoMechaber : SourceAnchor :=
  { id := "SA.YD.96.charif_eino_ben_yomo_mechaber", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 96 & 103:6 (Lenient Non-Knife View)"
    principle := "Lenient Rishonim / Sefardic poskim on heter non-knife charif: Eino Ben Yomo pot remains Nat Lifgam even with Davar Charif" }

/-! ### Se'if 96:3 Anchors -/

def Seif03.anchorCharifUtensilRejuvenation : SourceAnchor :=
  { id := "REMA.YD.96.3.charif_utensil_rejuvenation", corpus := .rema, division := "YD"
    ref := "SA & Rema YD 96:3"
    principle := "Spices or sharp food processed in a non-knife meat/dairy utensil absorb full taste (ben yomo L'Kuli Alma; eino ben yomo per Yesh Omrim / Rema)" }

-- Canonical `anchorYD96_*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD96_1_transfer_ben_yomo_charif                 := Seif01.anchorTransferBenYomoCharif
abbrev anchorYD96_1_4_charif_issur                           := Seif01.anchorCharifIssur
abbrev anchorYD96_1_charif_60x_cook_lchatchila_eino_ben_yomo := Seif01.anchorCharifSixtyFoldCookLchatchilaEinoBenYomo
abbrev anchorYD96_charif_eino_ben_yomo                       := Seif01.anchorCharifEinoBenYomo
abbrev anchorYD96_charif_eino_ben_yomo_mechaber              := Seif01.anchorCharifEinoBenYomoMechaber
abbrev anchorYD96_3_charif_utensil_rejuvenation              := Seif03.anchorCharifUtensilRejuvenation

/-! ## 4. Scope Cards (TCB Domain Boundaries) & Citation Adapter -/

def siman96CheckedDomains : List String :=
  [ "Davar Charif Breaking Nat bar Nat (with 60x) & Rejuvenating Eino Ben Yomo (SA & Rema YD 96:1 & 96:3)" ]

def siman96UncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–11)"
  , "Mild Nat bar Nat d'Heteira & Direct Residue b'ein (SA & Rema YD 95:1–2)"
  , "Eino Ben Yomo / Nat Lifgam 24-Hour Rule (SA YD 103:5–6)"
  , "Duchka d'Sakina Cold Knife Pressure & Netilas Makom (SA YD 96:1)" ]

def siman96AssumedMetzius : List String :=
  [ "Davar Charif classification (sharp/pungent vs. bland) reflects halachic food properties (YD 96:1–3)."
  , "Utensil 24-hour Ben Yomo recency, cleanliness, and 60x volume ratios reflect verified metzius." ]

/-- Attach canonical citations to a pure `CharifBbcOutcome`, accepting the YD 95:2 anchors
from the caller so `Text/YorehDeah/Siman96.lean` stays strictly isolated from `Text/YorehDeah/Siman95.lean`. -/
def Seif01.CharifBbcOutcome.toScopedVerdict
    (sixtyCookBenYomoAnchor sixtyRemaLchatchilaAnchor
     sixtyPermittedLchatchilaAnchor sixtyPermittedBdievedAnchor
     benYomoCookedAnchor benYomoColdAnchor : SourceAnchor) :
    CharifBbcOutcome → ScopedVerdict
  | .sixtyFoldCookLchatchila true  => .applies .basarBeChalav .derabanan sixtyCookBenYomoAnchor.toCitation
  | .sixtyFoldCookLchatchila false => .applies .basarBeChalav .derabanan anchorYD96_1_charif_60x_cook_lchatchila_eino_ben_yomo.toCitation
  | .sixtyFoldRemaLchatchila       => .applies .basarBeChalav .derabanan sixtyRemaLchatchilaAnchor.toCitation
  | .sixtyFoldPermittedLchatchila  => .notApplicable .basarBeChalav sixtyPermittedLchatchilaAnchor.toCitation
  | .sixtyFoldPermittedBdieved     => .notApplicable .basarBeChalav sixtyPermittedBdievedAnchor.toCitation
  | .benYomoCooked                 => .applies .basarBeChalav .doraisa benYomoCookedAnchor.toCitation
  | .benYomoCold                   => .applies .basarBeChalav .derabanan benYomoColdAnchor.toCitation
  | .einoBenYomo                   => .applies .basarBeChalav .derabanan anchorYD96_charif_eino_ben_yomo.toCitation

end HalachaLib.YorehDeah.Siman96
