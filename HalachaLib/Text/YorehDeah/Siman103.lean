import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman103

/-!
# `HalachaLib.Text.YorehDeah.Siman103` — Primary-Source Anchors, Scope Cards & Citation Adapters (YD 103:5–6)

All human-readable prose, citation cards (`SourceAnchor`), receipt scope boundaries, and thin
`ScopedVerdict` adapters for SA & Rema YD 103:5–6 (*Eino Ben Yomo* / *Nat Lifgam* and *Charif*
rejuvenation). Strictly separated from `Spec/YorehDeah/Siman103.lean` and
`Proofs/YorehDeah/Siman103.lean` for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman103

open HalachaLib

/-! ## 1. Primary-Source Citation Anchors (`SourceAnchor`, 5 Cards) -/

def Seif05_06.anchorTransferEinoBenYomoLifgam : SourceAnchor :=
  { id := "SA.YD.103.5.transfer_eino_ben_yomo_lifgam", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:5"
    principle := "Clean eino ben-yomo utensil (>24h) imparts stale/impaired flavor (Nat Lifgam)" }

def Seif05_06.anchorEinoBenYomoIssurBdieved : SourceAnchor :=
  { id := "SA.YD.103.5.eino_ben_yomo_issur_bdieved", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:5"
    principle := "Clean Eino Ben Yomo non-kosher pot imparts stale flavor (Nat Lifgam) -> permitted b'dieved" }

def Seif05_06.anchorEinoBenYomoIssurLchatchila : SourceAnchor :=
  { id := "SA.YD.103.5.eino_ben_yomo_issur_lchatchila", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:5 / 93:1"
    principle := "Cooking l'chatchila in an Eino Ben Yomo non-kosher pot is forbidden D'Rabbanan (gezeirah atu Ben Yomo)" }

def Seif05_06.anchorEinoBenYomoBbc : SourceAnchor :=
  { id := "SA.YD.103.5.eino_ben_yomo_bbc", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:2 & 103:5"
    principle := "Clean Eino Ben Yomo meat/dairy pot imparts stale taste (Nat Lifgam) -> pareve food may be eaten with opposite type" }

def Seif05_06.anchorCharifRejuvenation : SourceAnchor :=
  { id := "REMA.YD.103.6.charif_rejuvenation", corpus := .rema, division := "YD"
    ref := "Rema YD 103:6 & YD 96"
    principle := "Sharp/pungent food (Davar Charif) rejuvenates stale Eino Ben Yomo bliyos back to favorable taste (achulei m'chalyah l'shvach)" }

-- Canonical `anchorYD103_*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD103_5_transfer_eino_ben_yomo_lifgam  := Seif05_06.anchorTransferEinoBenYomoLifgam
abbrev anchorYD103_5_eino_ben_yomo_issur_bdieved    := Seif05_06.anchorEinoBenYomoIssurBdieved
abbrev anchorYD103_5_eino_ben_yomo_issur_lchatchila := Seif05_06.anchorEinoBenYomoIssurLchatchila
abbrev anchorYD103_5_eino_ben_yomo_bbc              := Seif05_06.anchorEinoBenYomoBbc
abbrev anchorYD103_6_charif_rejuvenation            := Seif05_06.anchorCharifRejuvenation

/-! ## 2. Scope Cards (TCB Domain Boundaries) -/

def siman103CheckedDomains : List String :=
  [ "Eino Ben Yomo (Nat Lifgam) 24-Hour Rule & Charif Rejuvenation (SA & Rema YD 103:5–6)" ]

def siman103UncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–11)"
  , "Ben Yomo Nat bar Nat d'Heteira vs. d'Issura (SA & Rema YD 95:1–2)"
  , "Davar Charif Meat/Dairy Conflict Severity (SA & Rema YD 96:1–4)"
  , "Ta'aruvos & Bitul b'Shishim (SA YD 92, 98–101)" ]

def siman103AssumedMetzius : List String :=
  [ "Utensil 24-hour recency (me'es l'es) and cleanliness (absence of tangible residue b'ein) reflect verified metzius."
  , "Davar Charif classification reflects halachic food properties (YD 96 & 103:6)." ]

/-! ## 3. Thin Citation-Bearing `ScopedVerdict` Adapters -/

/-- Attach canonical YD 103:5 citations to a pure `LifgamIssurOutcome`. -/
def Seif05_06.LifgamIssurOutcome.toScopedVerdict : LifgamIssurOutcome → ScopedVerdict
  | .bdieved iss    => .notApplicable iss anchorYD103_5_eino_ben_yomo_issur_bdieved.toCitation
  | .lchatchila iss => .applies iss .derabanan anchorYD103_5_eino_ben_yomo_issur_lchatchila.toCitation

def Seif05_06.evalLifgamIssur (iss : IssurId) (ctx : RulingContext) : ScopedVerdict :=
  (Seif05_06.evalLifgamIssurOutcome iss ctx).toScopedVerdict

end HalachaLib.YorehDeah.Siman103
