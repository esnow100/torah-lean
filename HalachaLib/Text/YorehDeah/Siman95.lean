import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman95

/-!
# `HalachaLib.Text.YorehDeah.Siman95` — Dispute Labels, Primary-Source Anchors & Scope Cards (YD 95:1–2)

All human-readable prose, dispute metadata (`DisputeMeta`), citation cards (`SourceAnchor`),
receipt scope boundaries, and thin `ScopedVerdict` citation adapters for SA & Rema YD 95:1–2
(*Nat bar Nat d'Heteira* vs. *d'Issura*, direct tangible residue *b'ein* with 60× limits, and
Rema's *Davar Charif* rule). Strictly separated from `Spec/YorehDeah/Siman95.lean` and
`Proofs/YorehDeah/Siman95.lean` for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman95

open HalachaLib

/-! ## 1. Active *Machlokes* Display Metadata (`DisputeMeta`) -/

def Seif02.disputeNatBarNatLchatchila : DisputeMeta :=
  { id           := "YD95:2.natBarNatLchatchila"
    title        := "Nat bar Nat d'Heteira L'Chatchila (Clean Ben Yomo Pot)"
    source       := "SA & Rema YD 95:1–2"
    trueLabel    := "Permitted even l'chatchila to eat with the opposite food type"
    trueAnchors  := ["Mechaber (SA 95:1–2)", "Rambam/Rashba", "Sefard practice"]
    falseLabel   := "Forbidden l'chatchila (permitted b'dieved if already mixed)"
    falseAnchors := ["Rema (YD 95:2)", "Tosafos/Rosh", "Ashkenaz practice"] }

export Seif02 (disputeNatBarNatLchatchila)

/-! ## 2. Primary-Source Citation Anchors (`SourceAnchor`) -/

/-! ### Se'if 95:1 Anchors -/

def Seif01.anchorParevePot : SourceAnchor :=
  { id := "SA.YD.95.pareve_pot", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1–2"
    principle := "Pareve food cooked in a pareve utensil (or whose absorbed flavor does not conflict with companion) has no Basar B'Chalav prohibition" }

def Seif01.anchorTransferDirectResidue : SourceAnchor :=
  { id := "SA.YD.95.1.transfer_direct_residue", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1"
    principle := "Dirty utensil with tangible residue (be'ein) transfers direct flavor regardless of 24-hour age" }

def Seif01.anchorTransferBenYomoNatBarNat : SourceAnchor :=
  { id := "SA.YD.95.1.transfer_ben_yomo_nat_bar_nat", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1–2"
    principle := "Clean ben-yomo utensil transfers second-degree flavor (Nat bar Nat) to mild pareve food" }

def Seif01.anchorDirectResidueIssur : SourceAnchor :=
  { id := "SA.YD.95.1.direct_residue_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 & 103:5"
    principle := "Utensil had actual non-kosher residue (b'ein) without 60x in the food -> direct transfer (not Nat bar Nat), Assur D'Oraisa" }

def Seif01.anchorDirectResidueBbcCooked : SourceAnchor :=
  { id := "SA.YD.95.1.direct_residue_bbc_cooked", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 & 87:1"
    principle := "Utensil had actual meat/dairy residue (b'ein) without 60x cooked with opposite food -> Assur D'Oraisa" }

def Seif01.anchorDirectResidueBbcCold : SourceAnchor :=
  { id := "SA.YD.95.1.direct_residue_bbc_cold", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 & 87:1 (Cold Eating)"
    principle := "Utensil had actual meat/dairy residue (b'ein) without 60x eaten cold with opposite food -> Assur D'Rabbanan" }

def Seif01.anchorDissura : SourceAnchor :=
  { id := "SA.YD.95.1.dissura", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1"
    principle := "Nat bar Nat d'Issura (Ben Yomo non-kosher pot without 60x) is forbidden D'Oraisa — leniency applies only to d'Heteira" }

def Seif01.anchorDissuraSixtyFoldCookLchatchila : SourceAnchor :=
  { id := "SA.YD.95.1.dissura_60x_cook_lchatchila", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 & 99:5"
    principle := "Cannot deliberately cook l'chatchila in a Ben Yomo non-kosher pot to nullify its flavor (Ein Mevatlin Issur L'Chatchila)" }

def Seif01.anchorDissuraSixtyFoldAlreadyCooked : SourceAnchor :=
  { id := "SA.YD.95.1.dissura_60x_already_cooked", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 & 98:4"
    principle := "Food already cooked in a Ben Yomo non-kosher pot has >= 60x against absorbed bliyos (and any residue) -> batel b'shishim" }

def Seif01.anchorDirtyLchatchilaBanIssur : SourceAnchor :=
  { id := "SA.YD.95.1.dirty_lchatchila_ban_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 & 99:5"
    principle := "Cannot deliberately cook l'chatchila in a dirty non-kosher pot to nullify residue (Ein Mevatlin)" }

def Seif01.anchorDirtyLchatchilaBanBbc : SourceAnchor :=
  { id := "SA.YD.95.1.dirty_lchatchila_ban_bbc", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 & 99:5"
    principle := "Cannot deliberately cook l'chatchila in a dirty meat/dairy pot to nullify conflicting residue (Ein Mevatlin)" }

/-! ### Se'if 95:2 Anchors -/

def Seif02.anchorDheteiraMechaber : SourceAnchor :=
  { id := "SA.YD.95.1_2.dheteira_mechaber", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1–2 (Mechaber)"
    principle := "Nat bar Nat d'Heteira is permitted even l'chatchila to eat with the opposite food type" }

def Seif02.anchorDheteiraRemaLchatchila : SourceAnchor :=
  { id := "REMA.YD.95.2.dheteira_lchatchila", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2"
    principle := "Ashkenaz practice forbids Nat bar Nat d'Heteira l'chatchila with the opposite food type (permitted b'dieved)" }

def Seif02.anchorDheteiraBdieved : SourceAnchor :=
  { id := "SA_REMA.YD.95.2.dheteira_bdieved", corpus := .shulchanAruch, division := "YD"
    ref := "SA & Rema YD 95:2"
    principle := "Nat bar Nat d'Heteira is permitted b'dieved L'Kuli Alma" }

def Seif02.anchorCharifBenYomoCooked : SourceAnchor :=
  { id := "REMA.YD.95.2_96.4.charif_ben_yomo_cooked", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2 / SA YD 96:1"
    principle := "Davar Charif cooked in a Ben Yomo pot without 60x acquires full meat/dairy status; cooking with opposite food -> Assur D'Oraisa" }

def Seif02.anchorCharifBenYomoCold : SourceAnchor :=
  { id := "REMA.YD.95.2_96.4.charif_ben_yomo_cold", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2 / SA YD 96:1"
    principle := "Davar Charif cooked in a Ben Yomo pot without 60x acquires full meat/dairy status (no Nat bar Nat); eating cold with opposite food -> Assur D'Rabbanan" }

def Seif02.anchorCharifSixtyFoldCookLchatchilaBenYomo : SourceAnchor :=
  { id := "REMA.YD.95.2.charif_60x_cook_lchatchila", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2 / 99:5"
    principle := "Cannot deliberately cook Davar Charif in a Ben Yomo meat/dairy pot to rely on 60x nullification l'chatchila" }

def Seif02.anchorCharifSixtyFoldRemaLchatchila : SourceAnchor :=
  { id := "REMA.YD.95.2.charif_60x_rema_lchatchila", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2"
    principle := "Even with 60x against absorbed bliyos, Rema forbids eating Ben Yomo pot food with the opposite type l'chatchila" }

def Seif02.anchorCharifSixtyFoldPermittedLchatchila : SourceAnchor :=
  { id := "REMA.YD.95.2.charif_60x_permitted_lchatchila", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2 / SA YD 96:1"
    principle := "Davar Charif has >= 60x against absorbed meat/dairy bliyos (and any residue) -> nullified" }

def Seif02.anchorCharifSixtyFoldPermittedBdieved : SourceAnchor :=
  { id := "REMA.YD.95.2.charif_60x_permitted_bdieved", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2 / SA YD 96:1"
    principle := "Davar Charif cooked in meat/dairy pot has >= 60x against absorbed bliyos (and any residue) -> permitted b'dieved" }

-- Canonical `anchorYD95_*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD95_pareve_pot                         := Seif01.anchorParevePot
abbrev anchorYD95_1_transfer_direct_residue          := Seif01.anchorTransferDirectResidue
abbrev anchorYD95_1_transfer_ben_yomo_nat_bar_nat    := Seif01.anchorTransferBenYomoNatBarNat
abbrev anchorYD95_1_direct_residue_issur             := Seif01.anchorDirectResidueIssur
abbrev anchorYD95_1_direct_residue_bbc_cooked        := Seif01.anchorDirectResidueBbcCooked
abbrev anchorYD95_1_direct_residue_bbc_cold          := Seif01.anchorDirectResidueBbcCold
abbrev anchorYD95_1_dissura                          := Seif01.anchorDissura
abbrev anchorYD95_1_dissura_60x_cook_lchatchila      := Seif01.anchorDissuraSixtyFoldCookLchatchila
abbrev anchorYD95_1_dissura_60x_already_cooked       := Seif01.anchorDissuraSixtyFoldAlreadyCooked
abbrev anchorYD95_1_dirty_lchatchila_ban_issur       := Seif01.anchorDirtyLchatchilaBanIssur
abbrev anchorYD95_1_dirty_lchatchila_ban_bbc         := Seif01.anchorDirtyLchatchilaBanBbc
abbrev anchorYD95_1_2_dheteira_mechaber              := Seif02.anchorDheteiraMechaber
abbrev anchorYD95_2_dheteira_lchatchila              := Seif02.anchorDheteiraRemaLchatchila
abbrev anchorYD95_2_dheteira_bdieved                 := Seif02.anchorDheteiraBdieved
abbrev anchorYD95_2_96_4_charif_ben_yomo_cooked      := Seif02.anchorCharifBenYomoCooked
abbrev anchorYD95_2_96_4_charif_ben_yomo_cold        := Seif02.anchorCharifBenYomoCold
abbrev anchorYD95_2_charif_60x_cook_lchatchila       := Seif02.anchorCharifSixtyFoldCookLchatchilaBenYomo
abbrev anchorYD95_2_charif_60x_rema_lchatchila       := Seif02.anchorCharifSixtyFoldRemaLchatchila
abbrev anchorYD95_2_charif_60x_permitted_lchatchila  := Seif02.anchorCharifSixtyFoldPermittedLchatchila
abbrev anchorYD95_2_charif_60x_permitted_bdieved     := Seif02.anchorCharifSixtyFoldPermittedBdieved

/-! ## 3. Scope Cards (TCB Domain Boundaries) -/

def siman95CheckedDomains : List String :=
  [ "Nat bar Nat d'Heteira vs. d'Issura & Direct Residue b'ein with 60x Limits (SA & Rema YD 95:1–2)" ]

def siman95UncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–11)"
  , "Davar Charif Rejuvenation of Eino Ben Yomo (SA & Rema YD 96)"
  , "Eino Ben Yomo / Nat Lifgam 24-Hour Rule (SA YD 103:5–6)"
  , "Ta'aruvos & Bitul b'Shishim (SA YD 92, 98–101)" ]

def siman95AssumedMetzius : List String :=
  [ "Utensil cleanliness (presence or absence of tangible residue b'ein) and volume ratios reflect verified metzius."
  , "Where exact volumes are not measured, default UtensilCookingVols (foodVol=10 < 60x) conservatively assumes < 60x." ]

/-! ## 4. Thin Citation-Bearing `ScopedVerdict` Adapters & Dispute Tree -/

/-- Attach canonical YD 95:1 citations to a pure `DirtyResidueOutcome`. -/
def Seif01.DirtyResidueOutcome.toScopedVerdict : DirtyResidueOutcome → ScopedVerdict
  | .nonKosherIssur iss => .applies iss .doraisa anchorYD95_1_direct_residue_issur.toCitation
  | .bbcCooked          => .applies .basarBeChalav .doraisa anchorYD95_1_direct_residue_bbc_cooked.toCitation
  | .bbcCold            => .applies .basarBeChalav .derabanan anchorYD95_1_direct_residue_bbc_cold.toCitation

/-- Attach canonical YD 95:1 citations to a pure `NatBarNatDIssuraOutcome`. -/
def Seif01.NatBarNatDIssuraOutcome.toScopedVerdict : NatBarNatDIssuraOutcome → ScopedVerdict
  | .sixtyFoldCookLchatchila iss => .applies iss .derabanan anchorYD95_1_dissura_60x_cook_lchatchila.toCitation
  | .sixtyFoldAlreadyCooked iss  => .notApplicable iss anchorYD95_1_dissura_60x_already_cooked.toCitation
  | .belowSixtyFold iss          => .applies iss .doraisa anchorYD95_1_dissura.toCitation

/-- Attach canonical YD 95:1 & 99:5 citations to a pure `DirtyLchatchilaBanOutcome`. -/
def Seif01.DirtyLchatchilaBanOutcome.toScopedVerdict : DirtyLchatchilaBanOutcome → ScopedVerdict
  | .banIssur iss => .applies iss .derabanan anchorYD95_1_dirty_lchatchila_ban_issur.toCitation
  | .banBbc       => .applies .basarBeChalav .derabanan anchorYD95_1_dirty_lchatchila_ban_bbc.toCitation

/-- Attach canonical YD 95:1–2 citations to a pure `SecondDegreeOutcome`. -/
def Seif02.SecondDegreeOutcome.toScopedVerdict : SecondDegreeOutcome → ScopedVerdict
  | .dheteiraBdieved            => .notApplicable .basarBeChalav anchorYD95_2_dheteira_bdieved.toCitation
  | .dheteiraMechaberLchatchila => .notApplicable .basarBeChalav anchorYD95_1_2_dheteira_mechaber.toCitation
  | .dheteiraRemaLchatchila     => .applies .basarBeChalav .derabanan anchorYD95_2_dheteira_lchatchila.toCitation

def Seif01.evalDirtyPotResidue
    (pot : Utensil) (companion : FlavorKind) (cookedWithCompanion : Bool)
    (vols : UtensilCookingVols := {}) : Option ScopedVerdict :=
  (Seif01.seif_95_1_dirtyPotResidue pot companion cookedWithCompanion vols).map
    Seif01.DirtyResidueOutcome.toScopedVerdict

def Seif01.evalNatBarNatDIssura
    (iss : IssurId) (query : UtensilQuery)
    (vols : UtensilCookingVols := {}) (effectiveResidue : Nat := 0) : ScopedVerdict :=
  (Seif01.seif_95_1_natBarNatDIssura iss query vols effectiveResidue).toScopedVerdict

def Seif02.evalNatBarNatDHeteira
    [NatBarNatLchatchilaRule] (query : UtensilQuery) : ScopedVerdict :=
  (Seif02.seif_95_2_natBarNatDHeteira query).toScopedVerdict

/-- Trace-guided `DisputeTree ScopedVerdict` for *Nat bar Nat d'Heteira* (SA & Rema YD 95:2).
Queries `disputeNatBarNatLchatchila` ONLY when *l'chatchila* (`cookLchatchilaInPot` or
`eatAlreadyCookedFood .lchatchila`); zero branches *b'dieved*. -/
def Seif02.evalNatBarNatDHeteiraTree (query : UtensilQuery) : DisputeTree ScopedVerdict :=
  match query with
  | .eatAlreadyCookedFood .bdieved =>
    .leaf (letI : NatBarNatLchatchilaRule := ⟨true⟩
           Seif02.evalNatBarNatDHeteira (.eatAlreadyCookedFood .bdieved))
  | .eatAlreadyCookedFood .lchatchila => do
    let perm ← DisputeTree.ask disputeNatBarNatLchatchila
    letI : NatBarNatLchatchilaRule := ⟨perm⟩
    pure (Seif02.evalNatBarNatDHeteira (.eatAlreadyCookedFood .lchatchila))
  | .cookLchatchilaInPot => do
    let perm ← DisputeTree.ask disputeNatBarNatLchatchila
    letI : NatBarNatLchatchilaRule := ⟨perm⟩
    pure (Seif02.evalNatBarNatDHeteira .cookLchatchilaInPot)

end HalachaLib.YorehDeah.Siman95
