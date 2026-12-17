import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman103
import HalachaLib.Text.YorehDeah.Siman96

/-!
# `HalachaLib.Text.YorehDeah.Siman103` — Primary-Source Anchors, Scope Cards & Citation Adapters (YD 103:5–6)

All human-readable prose, citation cards (`SourceAnchor`), receipt scope boundaries, and thin
`ScopedVerdict` adapters for SA & Rema YD 103:5 (`Seif05`) and SA YD 103:6 (`Seif06`).
Strictly separated from `Spec/YorehDeah/Siman103.lean` and `Proofs/YorehDeah/Siman103.lean`
for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman103

open HalachaLib

/-- Re-export canonical `DisputeMeta` for *Davar Charif* in an *Eino Ben Yomo* utensil
(PR #5 Audit #10: Mechaber SA 103:6 own *hachra'ah* in BY & Rema YD 95:2 / 96:1 vs. lenient non-knife views). -/
abbrev disputeCharifEinoBenYomo := Siman96.disputeCharifEinoBenYomo

/-! ## 1. Primary-Source Citation Anchors (`SourceAnchor`) -/

/-! ### Se'if 103:5 Anchors -/

def Seif05.anchorTransferEinoBenYomoLifgam : SourceAnchor :=
  { id := "SA.YD.103.5.transfer_eino_ben_yomo_lifgam", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:5"
    principle := "Clean eino ben-yomo utensil (>24h) imparts stale/impaired flavor (Nat Lifgam)" }

def Seif05.anchorEinoBenYomoIssurAlreadyCooked : SourceAnchor :=
  { id := "SA.YD.103.5.eino_ben_yomo_issur_bdieved", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:5"
    principle := "Food already cooked in a clean Eino Ben Yomo non-kosher pot imparts stale flavor (Nat Lifgam) -> התבשיל מותר (SA 103:5)" }

def Seif05.anchorEinoBenYomoIssurDirtySixtyFold : SourceAnchor :=
  { id := "REMA.YD.103.5.eino_ben_yomo_issur_dirty_60x", corpus := .rema, division := "YD"
    ref := "Rema YD 103:5"
    principle := "Eino Ben Yomo non-kosher pot with >= 60x against tangible residue -> permitted L'Kuli Alma (Rema 103:5)" }

def Seif05.anchorEinoBenYomoIssurCookLchatchila : SourceAnchor :=
  { id := "SA.YD.103.5.eino_ben_yomo_issur_lchatchila", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:5 / 93:1"
    principle := "Cooking l'chatchila in an Eino Ben Yomo non-kosher pot is forbidden D'Rabbanan (gezeirah atu Ben Yomo)" }

def Seif05.anchorEinoBenYomoBbc : SourceAnchor :=
  { id := "SA.YD.103.5.eino_ben_yomo_bbc", corpus := .shulchanAruch, division := "YD"
    ref := "SA & Rema YD 95:2 & 103:5"
    principle := "Clean Eino Ben Yomo meat/dairy pot imparts stale taste (Nat Lifgam) -> pareve food permitted even l'chatchila with opposite type" }

def Seif05.anchorEinoBenYomoBbcDirtySixtyFold : SourceAnchor :=
  { id := "REMA.YD.103.5.eino_ben_yomo_bbc_dirty_60x", corpus := .rema, division := "YD"
    ref := "Rema YD 103:5 & 95:2"
    principle := "Eino Ben Yomo meat/dairy pot with >= 60x against residue imparts stale taste (Nat Lifgam) -> permitted" }

def Seif05.anchorPareveNoConflict : SourceAnchor :=
  { id := "SA.YD.103.5.pareve_no_conflict", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:2"
    principle := "Pareve utensil has no flavor conflict" }

/-! ### Se'if 103:6 Anchors -/

def Seif06.anchorCharifRejuvenation : SourceAnchor :=
  { id := "REMA.YD.103.6.charif_rejuvenation", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:6 (Mechaber BY) & Rema YD 95:2 / 96:1"
    principle := "Sharp/pungent food (Davar Charif) rejuvenates stale Eino Ben Yomo bliyos back to favorable taste (achulei m'chalyah l'shvach)" }

def Seif06.anchorCharifTreifSixtyFoldCookLchatchila : SourceAnchor :=
  { id := "SA.YD.103.6.charif_treif_60x_cook_lchatchila", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:5–6 / 99:5"
    principle := "Cannot deliberately cook Davar Charif l'chatchila in an Eino Ben Yomo non-kosher pot (gezeirah atu Ben Yomo / Ein Mevatlin)" }

def Seif06.anchorCharifTreifSixtyFoldAlreadyCooked : SourceAnchor :=
  { id := "SA.YD.103.6.charif_treif_60x_already_cooked", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:6 & 98:4"
    principle := "Davar Charif already cooked in an Eino Ben Yomo non-kosher pot has >= 60x against absorbed bliyos -> batel b'shishim" }

def Seif06.anchorCharifTreifBelowSixtyFold : SourceAnchor :=
  { id := "SA.YD.103.6.charif_treif_below_60x", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:6"
    principle := "Davar Charif in an Eino Ben Yomo non-kosher pot rejuvenates stale bliyos (achulei m'chalyah l'shvach) without 60x -> Assur D'Oraisa (Mechaber BY & Rema)" }

-- Canonical `anchorYD103_*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD103_5_transfer_eino_ben_yomo_lifgam     := Seif05.anchorTransferEinoBenYomoLifgam
abbrev anchorYD103_5_eino_ben_yomo_issur_bdieved       := Seif05.anchorEinoBenYomoIssurAlreadyCooked
abbrev anchorYD103_5_eino_ben_yomo_issur_dirty_60x     := Seif05.anchorEinoBenYomoIssurDirtySixtyFold
abbrev anchorYD103_5_eino_ben_yomo_issur_lchatchila    := Seif05.anchorEinoBenYomoIssurCookLchatchila
abbrev anchorYD103_5_eino_ben_yomo_bbc                 := Seif05.anchorEinoBenYomoBbc
abbrev anchorYD103_5_eino_ben_yomo_bbc_dirty_60x       := Seif05.anchorEinoBenYomoBbcDirtySixtyFold
abbrev anchorYD103_5_pareve_no_conflict                := Seif05.anchorPareveNoConflict
abbrev anchorYD103_6_charif_rejuvenation               := Seif06.anchorCharifRejuvenation
abbrev anchorYD103_6_charif_treif_60x_cook_lchatchila  := Seif06.anchorCharifTreifSixtyFoldCookLchatchila
abbrev anchorYD103_6_charif_treif_60x_already_cooked   := Seif06.anchorCharifTreifSixtyFoldAlreadyCooked
abbrev anchorYD103_6_charif_treif_below_60x            := Seif06.anchorCharifTreifBelowSixtyFold

/-! ## 2. Scope Cards (TCB Domain Boundaries) -/

def siman103CheckedDomains : List String :=
  [ "Eino Ben Yomo (Nat Lifgam) 24-Hour Rule, Rema 60x Residue & Charif Rejuvenation (SA & Rema YD 103:5–6)" ]

def siman103UncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–11)"
  , "Ben Yomo Nat bar Nat d'Heteira vs. d'Issura (SA & Rema YD 95:1–2)"
  , "Davar Charif Meat/Dairy Conflict Severity (SA & Rema YD 96:1 & 96:3)"
  , "Ta'aruvos & Bitul b'Shishim (SA YD 92, 98–101)" ]

def siman103AssumedMetzius : List String :=
  [ "Utensil 24-hour recency (me'es l'es), cleanliness (tangible residue b'ein), and 60x volume ratios reflect verified metzius."
  , "Davar Charif classification reflects halachic food properties (YD 96 & 103:6)." ]

/-! ## 3. Thin Citation-Bearing `ScopedVerdict` Adapters -/

/-- Attach canonical SA & Rema YD 103:5 citations to a pure `EinoBenYomoOutcome`. -/
def Seif05.EinoBenYomoOutcome.toScopedVerdict : EinoBenYomoOutcome → ScopedVerdict
  | .issurCookLchatchila iss              => .applies iss .derabanan anchorYD103_5_eino_ben_yomo_issur_lchatchila.toCitation
  | .issurAlreadyCookedClean iss          => .notApplicable iss anchorYD103_5_eino_ben_yomo_issur_bdieved.toCitation
  | .issurAlreadyCookedDirtySixtyFold iss => .notApplicable iss anchorYD103_5_eino_ben_yomo_issur_dirty_60x.toCitation
  | .pareveNoConflict                     => .notApplicable .basarBeChalav anchorYD103_5_pareve_no_conflict.toCitation
  | .bbcCleanPermitted                    => .notApplicable .basarBeChalav anchorYD103_5_eino_ben_yomo_bbc.toCitation
  | .bbcDirtySixtyFoldPermitted           => .notApplicable .basarBeChalav anchorYD103_5_eino_ben_yomo_bbc_dirty_60x.toCitation

/-- Attach canonical SA YD 103:6 citations to a pure `CharifEinoBenYomoTreifOutcome`. -/
def Seif06.CharifEinoBenYomoTreifOutcome.toScopedVerdict : CharifEinoBenYomoTreifOutcome → ScopedVerdict
  | .sixtyFoldCookLchatchila iss => .applies iss .derabanan anchorYD103_6_charif_treif_60x_cook_lchatchila.toCitation
  | .sixtyFoldAlreadyCooked iss  => .notApplicable iss anchorYD103_6_charif_treif_60x_already_cooked.toCitation
  | .belowSixtyFold iss          => .applies iss .doraisa anchorYD103_6_charif_treif_below_60x.toCitation

def Seif05.evalEinoBenYomo (pot : Utensil) (query : UtensilQuery) : ScopedVerdict :=
  (Seif05.seif_103_5_einoBenYomo pot query).toScopedVerdict

def Seif06.evalCharifInEinoBenYomoTreif
    (iss : IssurId) (query : UtensilQuery)
    (vols : UtensilCookingVols := {}) (effectiveResidue : Nat := 0) : ScopedVerdict :=
  (Seif06.seif_103_6_charifInEinoBenYomoTreif iss query vols effectiveResidue).toScopedVerdict

end HalachaLib.YorehDeah.Siman103
