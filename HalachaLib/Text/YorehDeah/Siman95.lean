import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman95

/-!
# `HalachaLib.Text.YorehDeah.Siman95` — Dispute Labels, Primary-Source Anchors & Scope Cards (YD 95:1–2)

All human-readable prose, dispute metadata (`DisputeMeta`), citation cards (`SourceAnchor`),
receipt scope boundaries, and thin `ScopedVerdict` citation adapters for SA & Rema YD 95:1–2
(*Nat bar Nat d'Heteira* vs. *d'Issura* and direct tangible residue *b'ein*). Strictly separated
from `Spec/YorehDeah/Siman95.lean` and `Proofs/YorehDeah/Siman95.lean` for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman95

open HalachaLib

/-! ## 1. Active *Machlokes* Display Metadata (`DisputeMeta`) -/

def Seif01_02.disputeNatBarNatLchatchila : DisputeMeta :=
  { id           := "YD95:2.natBarNatLchatchila"
    title        := "Nat bar Nat d'Heteira L'Chatchila (Clean Ben Yomo Pot)"
    source       := "SA & Rema YD 95:1–2"
    trueLabel    := "Permitted even l'chatchila to eat with the opposite food type"
    trueAnchors  := ["Mechaber (SA 95:1–2)", "Rambam/Rashba", "Sefard practice"]
    falseLabel   := "Forbidden l'chatchila (permitted b'dieved if already mixed)"
    falseAnchors := ["Rema (YD 95:2)", "Tosafos/Rosh", "Ashkenaz practice"] }

export Seif01_02 (disputeNatBarNatLchatchila)

/-! ## 2. Primary-Source Citation Anchors (`SourceAnchor`, 12 Cards) -/

def Seif01_02.anchorParevePot : SourceAnchor :=
  { id := "SA.YD.95.pareve_pot", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1–2"
    principle := "Pareve food cooked in a pareve utensil (or whose absorbed flavor does not conflict with companion) has no Basar B'Chalav prohibition" }

def Seif01_02.anchorTransferDirectResidue : SourceAnchor :=
  { id := "SA.YD.95.1.transfer_direct_residue", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1"
    principle := "Dirty utensil with tangible residue (be'ein) transfers direct flavor regardless of 24-hour age" }

def Seif01_02.anchorTransferBenYomoNatBarNat : SourceAnchor :=
  { id := "SA.YD.95.1.transfer_ben_yomo_nat_bar_nat", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1–2"
    principle := "Clean ben-yomo utensil transfers second-degree flavor (Nat bar Nat) to mild pareve food" }

def Seif01_02.anchorDirectResidueIssur : SourceAnchor :=
  { id := "SA.YD.95.1.direct_residue_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 / 98"
    principle := "Utensil had actual non-kosher residue (b'ein) -> direct transfer (not Nat bar Nat), Assur D'Oraisa" }

def Seif01_02.anchorDirectResidueBbcCooked : SourceAnchor :=
  { id := "SA.YD.95.1.direct_residue_bbc_cooked", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 & 87:1"
    principle := "Actual meat/dairy residue (b'ein) transferred to food and cooked with opposite food -> Assur D'Oraisa" }

def Seif01_02.anchorDirectResidueBbcCold : SourceAnchor :=
  { id := "SA.YD.95.1.direct_residue_bbc_cold", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 & 87:1"
    principle := "Actual meat/dairy residue (b'ein) transferred to food and eaten cold with opposite food -> Assur D'Rabbanan" }

def Seif01_02.anchorDissura : SourceAnchor :=
  { id := "SA.YD.95.1.dissura", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1"
    principle := "Nat bar Nat d'Issura (clean Ben Yomo non-kosher pot) is forbidden D'Oraisa — leniency applies only to d'Heteira (assuming < 60x)" }

def Seif01_02.anchorDheteiraMechaber : SourceAnchor :=
  { id := "SA.YD.95.1_2.dheteira_mechaber", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1–2 (Mechaber)"
    principle := "Nat bar Nat d'Heteira is permitted even l'chatchila to eat with the opposite food type" }

def Seif01_02.anchorDheteiraRemaLchatchila : SourceAnchor :=
  { id := "REMA.YD.95.2.dheteira_lchatchila", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2"
    principle := "Ashkenaz practice forbids eating Nat bar Nat d'Heteira with the opposite type l'chatchila (D'Rabbanan; permitted b'dieved)" }

def Seif01_02.anchorDheteiraBdieved : SourceAnchor :=
  { id := "SA_REMA.YD.95.2.dheteira_bdieved", corpus := .shulchanAruch, division := "YD"
    ref := "SA & Rema YD 95:2"
    principle := "Nat bar Nat d'Heteira is permitted b'dieved L'Kuli Alma" }

def Seif01_02.anchorCharifBenYomoCooked : SourceAnchor :=
  { id := "REMA.YD.95.2_96.4.charif_ben_yomo_cooked", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2 / YD 96:4"
    principle := "Davar Charif cooked in a Ben Yomo pot acquires full meat/dairy status; cooking with opposite food -> Assur D'Oraisa" }

def Seif01_02.anchorCharifBenYomoCold : SourceAnchor :=
  { id := "REMA.YD.95.2_96.4.charif_ben_yomo_cold", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2 / YD 96:4"
    principle := "Davar Charif cooked in a Ben Yomo pot acquires full meat/dairy status (no Nat bar Nat); eating cold with opposite food -> Assur D'Rabbanan" }

-- Canonical `anchorYD95_*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD95_pareve_pot                      := Seif01_02.anchorParevePot
abbrev anchorYD95_1_transfer_direct_residue       := Seif01_02.anchorTransferDirectResidue
abbrev anchorYD95_1_transfer_ben_yomo_nat_bar_nat := Seif01_02.anchorTransferBenYomoNatBarNat
abbrev anchorYD95_1_direct_residue_issur          := Seif01_02.anchorDirectResidueIssur
abbrev anchorYD95_1_direct_residue_bbc_cooked     := Seif01_02.anchorDirectResidueBbcCooked
abbrev anchorYD95_1_direct_residue_bbc_cold       := Seif01_02.anchorDirectResidueBbcCold
abbrev anchorYD95_1_dissura                       := Seif01_02.anchorDissura
abbrev anchorYD95_1_2_dheteira_mechaber           := Seif01_02.anchorDheteiraMechaber
abbrev anchorYD95_2_dheteira_lchatchila           := Seif01_02.anchorDheteiraRemaLchatchila
abbrev anchorYD95_2_dheteira_bdieved              := Seif01_02.anchorDheteiraBdieved
abbrev anchorYD95_2_96_4_charif_ben_yomo_cooked   := Seif01_02.anchorCharifBenYomoCooked
abbrev anchorYD95_2_96_4_charif_ben_yomo_cold     := Seif01_02.anchorCharifBenYomoCold

/-! ## 3. Scope Cards (TCB Domain Boundaries) -/

def siman95CheckedDomains : List String :=
  [ "Nat bar Nat d'Heteira vs. d'Issura & Direct Residue b'ein (SA & Rema YD 95:1–2)" ]

def siman95UncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–11)"
  , "Davar Charif Rejuvenation of Eino Ben Yomo (SA & Rema YD 96)"
  , "Eino Ben Yomo / Nat Lifgam 24-Hour Rule (SA YD 103:5–6)"
  , "Ta'aruvos & Bitul b'Shishim (SA YD 92, 98–101)" ]

def siman95AssumedMetzius : List String :=
  [ "Utensil cleanliness (presence or absence of tangible residue b'ein) reflects verified metzius."
  , "For Nat bar Nat d'Issura, food volume is assumed < 60x against utensil walls (SA YD 95:1)." ]

/-! ## 4. Thin Citation-Bearing `ScopedVerdict` Adapters & Dispute Tree -/

/-- Attach canonical YD 95:1 citations to a pure `DirectResidueOutcome`. -/
def Seif01_02.DirectResidueOutcome.toScopedVerdict : DirectResidueOutcome → ScopedVerdict
  | .bbcCooked => .applies .basarBeChalav .doraisa anchorYD95_1_direct_residue_bbc_cooked.toCitation
  | .bbcCold   => .applies .basarBeChalav .derabanan anchorYD95_1_direct_residue_bbc_cold.toCitation

/-- Attach canonical YD 95:1–2 citations to a pure `SecondDegreeOutcome`. -/
def Seif01_02.SecondDegreeOutcome.toScopedVerdict : SecondDegreeOutcome → ScopedVerdict
  | .dheteiraBdieved           => .notApplicable .basarBeChalav anchorYD95_2_dheteira_bdieved.toCitation
  | .dheteiraMechaberLchatchila => .notApplicable .basarBeChalav anchorYD95_1_2_dheteira_mechaber.toCitation
  | .dheteiraRemaLchatchila     => .applies .basarBeChalav .derabanan anchorYD95_2_dheteira_lchatchila.toCitation

def Seif01_02.evalDirectResidueBbcConflict (cookedWithCompanion : Bool) : ScopedVerdict :=
  (Seif01_02.evalDirectResidueBbcConflictOutcome cookedWithCompanion).toScopedVerdict

def Seif01_02.evalSecondDegreeConflict
    [NatBarNatLchatchilaRule] (ctx : RulingContext) : ScopedVerdict :=
  (Seif01_02.evalSecondDegreeConflictOutcome ctx).toScopedVerdict

/-- Trace-guided `DisputeTree ScopedVerdict` for *Nat bar Nat d'Heteira* (SA & Rema YD 95:1–2).
Queries `disputeNatBarNatLchatchila` ONLY in `.lchatchila` context (zero branches *b'dieved*). -/
def Seif01_02.evalSecondDegreeConflictTree (ctx : RulingContext) : DisputeTree ScopedVerdict :=
  match ctx with
  | .bdieved =>
    .leaf (letI : NatBarNatLchatchilaRule := ⟨true⟩
           Seif01_02.evalSecondDegreeConflict .bdieved)
  | .lchatchila => do
    let perm ← DisputeTree.ask disputeNatBarNatLchatchila
    letI : NatBarNatLchatchilaRule := ⟨perm⟩
    pure (Seif01_02.evalSecondDegreeConflict .lchatchila)

end HalachaLib.YorehDeah.Siman95
