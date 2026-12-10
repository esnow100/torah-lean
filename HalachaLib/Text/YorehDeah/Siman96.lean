import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman96

/-!
# `HalachaLib.Text.YorehDeah.Siman96` — Dispute Labels, Primary-Source Anchors & Scope Cards (YD 96:1–4)

All human-readable prose, dispute metadata (`DisputeMeta`), citation cards (`SourceAnchor`),
receipt scope boundaries, and thin `ScopedVerdict` adapters for SA & Rema YD 96:1–4 (*Davar Charif*).
Strictly separated from `Spec/YorehDeah/Siman96.lean` and `Proofs/YorehDeah/Siman96.lean` for fast
text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman96

open HalachaLib

/-! ## 1. Display Helpers (Rule A Exhaustive) -/

def Seif01_04.CharifBbcOutcome.pretty : CharifBbcOutcome → String
  | .benYomoCooked => "Davar Charif in Ben Yomo pot cooked with opposite type (Assur D'Oraisa)"
  | .benYomoCold   => "Davar Charif in Ben Yomo pot eaten cold with opposite type (Assur D'Rabbanan)"
  | .einoBenYomo   => "Davar Charif rejuvenating Eino Ben Yomo bliyos with opposite type (Assur D'Rabbanan)"

/-! ## 2. Active *Machlokes* Display Metadata (`DisputeMeta`) -/

def Seif01_04.disputeCharifRejuvenatesEinoBenYomo : DisputeMeta :=
  { id           := "YD96.charifRejuvenatesEinoBenYomo"
    title        := "Davar Charif Cooked in an Eino Ben Yomo Utensil"
    source       := "SA & Rema YD 96 / 103:6"
    trueLabel    := "Charif rejuvenates stale bliyos back to favorable taste (l'shvach)"
    trueAnchors  := ["Rema (YD 96 & 103:6)", "Ashkenaz practice"]
    falseLabel   := "Eino Ben Yomo remains Nat Lifgam even with Charif"
    falseAnchors := ["Mechaber (SA 96 & 103:6)", "Sefard practice"] }

/-- Alias for `Seif01_04.disputeCharifRejuvenatesEinoBenYomo`. -/
abbrev Seif01_04.disputeCharifEinoBenYomo := Seif01_04.disputeCharifRejuvenatesEinoBenYomo

export Seif01_04 (disputeCharifRejuvenatesEinoBenYomo disputeCharifEinoBenYomo)

/-! ## 3. Primary-Source Citation Anchors (`SourceAnchor`, 4 Cards) -/

def Seif01_04.anchorTransferBenYomoCharif : SourceAnchor :=
  { id := "SA.YD.96.1.transfer_ben_yomo_charif", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 96:1–4"
    principle := "Sharp food (Davar Charif) cooked in a ben-yomo utensil absorbs full direct flavor (breaks Nat bar Nat)" }

def Seif01_04.anchorCharifIssur : SourceAnchor :=
  { id := "SA.YD.96.1_4.charif_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 96:1–4 / 103:6"
    principle := "Sharp food (Davar Charif) cooked in a non-kosher pot absorbed full non-kosher flavor -> Assur D'Oraisa" }

def Seif01_04.anchorCharifEinoBenYomo : SourceAnchor :=
  { id := "REMA.YD.96.charif_eino_ben_yomo", corpus := .rema, division := "YD"
    ref := "Rema YD 96 / 103:6"
    principle := "Davar Charif rejuvenates Eino Ben Yomo bliyos back to favorable taste (achulei m'chalyah l'shvach)" }

def Seif01_04.anchorCharifEinoBenYomoMechaber : SourceAnchor :=
  { id := "SA.YD.96.charif_eino_ben_yomo_mechaber", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 96 & 103:6 (Mechaber)"
    principle := "Mechaber: Eino Ben Yomo pot remains Nat Lifgam even with Davar Charif (outside duchka d'sakina)" }

-- Canonical `anchorYD96_*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD96_1_transfer_ben_yomo_charif    := Seif01_04.anchorTransferBenYomoCharif
abbrev anchorYD96_1_4_charif_issur              := Seif01_04.anchorCharifIssur
abbrev anchorYD96_charif_eino_ben_yomo          := Seif01_04.anchorCharifEinoBenYomo
abbrev anchorYD96_charif_eino_ben_yomo_mechaber := Seif01_04.anchorCharifEinoBenYomoMechaber

/-! ## 4. Scope Cards (TCB Domain Boundaries) & Citation Adapter -/

def siman96CheckedDomains : List String :=
  [ "Davar Charif Breaking Nat bar Nat & Rejuvenating Eino Ben Yomo (SA & Rema YD 96:1–4)" ]

def siman96UncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–11)"
  , "Mild Nat bar Nat d'Heteira & Direct Residue b'ein (SA & Rema YD 95:1–2)"
  , "Eino Ben Yomo / Nat Lifgam 24-Hour Rule (SA YD 103:5–6)"
  , "Duchka d'Sakina Cold Knife Pressure (SA YD 96:1)" ]

def siman96AssumedMetzius : List String :=
  [ "Davar Charif classification (sharp/pungent vs. bland) reflects halachic food properties (YD 96)."
  , "Utensil 24-hour Ben Yomo recency and cleanliness reflect verified metzius." ]

/-- Attach canonical citations to a pure `CharifBbcOutcome`, accepting the YD 95:2/96:4 Ben Yomo
anchors from the caller so `Text/YorehDeah/Siman96.lean` stays strictly isolated from Siman 95. -/
def Seif01_04.CharifBbcOutcome.toScopedVerdict
    (benYomoCookedAnchor benYomoColdAnchor : SourceAnchor) :
    CharifBbcOutcome → ScopedVerdict
  | .benYomoCooked => .applies .basarBeChalav .doraisa benYomoCookedAnchor.toCitation
  | .benYomoCold   => .applies .basarBeChalav .derabanan benYomoColdAnchor.toCitation
  | .einoBenYomo   => .applies .basarBeChalav .derabanan anchorYD96_charif_eino_ben_yomo.toCitation

end HalachaLib.YorehDeah.Siman96
