import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.NatBarNat

/-!
# `HalachaLib.Text.YorehDeah.NatBarNat` — Display Helpers, Dispute Labels, Primary-Source Anchors & Scope Cards

All human-readable prose, `.pretty` formatters, `natBarNatScenarioFacts`, citation cards
(`SourceAnchor`), dispute metadata (`DisputeMeta`), receipt scope boundaries, and thin
`ScopedVerdict` citation adapters for SA & Rema YD 95–96, 103 (*Nat bar Nat*, *Davar Charif*,
and *Eino Ben Yomo*). Strictly separated from `Spec/YorehDeah/NatBarNat.lean` and
`Proofs/YorehDeah/NatBarNat.lean` for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.NatBarNat

open HalachaLib

/-! ## 1. Display Helpers -/

def FlavorKind.pretty : FlavorKind → String
  | .pareve             => "pareve"
  | .meat               => "meat (fleishig)"
  | .dairy              => "dairy (milchig)"
  | .nonKosherIssur iss => s!"non-kosher ({iss.pretty})"

def Utensil.pretty (u : Utensil) : String :=
  let recency := if u.benYomo then "Ben Yomo (<=24h)" else "Eino Ben Yomo (>24h)"
  let cleanliness := if u.hasActualResidueBein then "dirty (actual residue b'ein)" else "clean"
  s!"{u.absorbed.pretty} utensil ({cleanliness}, {recency})"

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

/-! ## 2. Active *Machlokes* Display Metadata (`DisputeMeta`, 2 Axes) -/

def Seif95_1_2.disputeNatBarNatLchatchila : DisputeMeta :=
  { id           := "YD95:2.natBarNatLchatchila"
    title        := "Nat bar Nat d'Heteira L'Chatchila (Clean Ben Yomo Pot)"
    source       := "SA & Rema YD 95:1–2"
    trueLabel    := "Permitted even l'chatchila to eat with the opposite food type"
    trueAnchors  := ["Mechaber (SA 95:1–2)", "Rambam/Rashba", "Sefard practice"]
    falseLabel   := "Forbidden l'chatchila (permitted b'dieved if already mixed)"
    falseAnchors := ["Rema (YD 95:2)", "Tosafos/Rosh", "Ashkenaz practice"] }

def Seif96.disputeCharifEinoBenYomo : DisputeMeta :=
  { id           := "YD96.charifRejuvenatesEinoBenYomo"
    title        := "Davar Charif Cooked in an Eino Ben Yomo Utensil"
    source       := "SA & Rema YD 96 / 103:6"
    trueLabel    := "Charif rejuvenates stale bliyos back to favorable taste (l'shvach)"
    trueAnchors  := ["Rema (YD 96 & 103:6)", "Ashkenaz practice"]
    falseLabel   := "Eino Ben Yomo remains Nat Lifgam even with Charif"
    falseAnchors := ["Mechaber (SA 96 & 103:6)", "Sefard practice"] }

/-- Alias matching canonical name `disputeCharifRejuvenatesEinoBenYomo`. -/
abbrev Seif96.disputeCharifRejuvenatesEinoBenYomo := Seif96.disputeCharifEinoBenYomo

export Seif95_1_2 (disputeNatBarNatLchatchila)
export Seif96 (disputeCharifEinoBenYomo disputeCharifRejuvenatesEinoBenYomo)

/-- Map a `ShitaNatBarNat` bundle to a dispute valuation `String → Bool`. -/
def ShitaNatBarNat.toValuation (s : ShitaNatBarNat) (id : String) : Bool :=
  if id == disputeNatBarNatLchatchila.id then s.natBarNatLchatchila.permitsLchatchila
  else if id == disputeCharifEinoBenYomo.id then s.charifEinoBenYomo.rejuvenatesStaleTaste
  else false

/-! ## 3. Primary-Source Citation Anchors (`SourceAnchor`, 22 Cards by Se'if) -/

def Seif95_1_2.anchorParevePot : SourceAnchor :=
  { id := "SA.YD.95.pareve_pot", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1–2"
    principle := "Pareve food cooked in a pareve utensil (or whose absorbed flavor does not conflict with companion) has no Basar B'Chalav prohibition" }

def Seif95_1_2.anchorDirectResidueIssur : SourceAnchor :=
  { id := "SA.YD.95.1.direct_residue_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 / 98"
    principle := "Utensil had actual non-kosher residue (b'ein) -> direct transfer (not Nat bar Nat), Assur D'Oraisa" }

def Seif95_1_2.anchorDirectResidueBbcCooked : SourceAnchor :=
  { id := "SA.YD.95.1.direct_residue_bbc_cooked", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 & 87:1"
    principle := "Actual meat/dairy residue (b'ein) transferred to food and cooked with opposite food -> Assur D'Oraisa" }

def Seif95_1_2.anchorDirectResidueBbcCold : SourceAnchor :=
  { id := "SA.YD.95.1.direct_residue_bbc_cold", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1 & 87:1"
    principle := "Actual meat/dairy residue (b'ein) transferred to food and eaten cold with opposite food -> Assur D'Rabbanan" }

def Seif95_1_2.anchorDissura : SourceAnchor :=
  { id := "SA.YD.95.1.dissura", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1"
    principle := "Nat bar Nat d'Issura (clean Ben Yomo non-kosher pot) is forbidden D'Oraisa — leniency applies only to d'Heteira (assuming < 60x)" }

def Seif95_1_2.anchorDheteiraMechaber : SourceAnchor :=
  { id := "SA.YD.95.1_2.dheteira_mechaber", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1–2 (Mechaber)"
    principle := "Nat bar Nat d'Heteira is permitted even l'chatchila to eat with the opposite food type" }

def Seif95_1_2.anchorDheteiraRemaLchatchila : SourceAnchor :=
  { id := "REMA.YD.95.2.dheteira_lchatchila", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2"
    principle := "Ashkenaz practice forbids eating Nat bar Nat d'Heteira with the opposite type l'chatchila (D'Rabbanan; permitted b'dieved)" }

def Seif95_1_2.anchorDheteiraBdieved : SourceAnchor :=
  { id := "SA_REMA.YD.95.2.dheteira_bdieved", corpus := .shulchanAruch, division := "YD"
    ref := "SA & Rema YD 95:2"
    principle := "Nat bar Nat d'Heteira is permitted b'dieved L'Kuli Alma" }

def Seif95_1_2.anchorNonKosherCompanion : SourceAnchor :=
  { id := "SA.YD.79.1", corpus := .shulchanAruch, division := "YD"
    ref := "Vayikra 11 / SA YD 79"
    principle := "Consuming food alongside or cooked with a non-kosher companion is Assur D'Oraisa" }

def Seif95_1_2.anchorTransferDirectResidue : SourceAnchor :=
  { id := "SA.YD.95.1.transfer_direct_residue", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1"
    principle := "Dirty utensil with tangible residue (be'ein) transfers direct flavor regardless of 24-hour age" }

def Seif95_1_2.anchorTransferBenYomoNatBarNat : SourceAnchor :=
  { id := "SA.YD.95.1.transfer_ben_yomo_nat_bar_nat", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:1–2"
    principle := "Clean ben-yomo utensil transfers second-degree flavor (Nat bar Nat) to mild pareve food" }

def Seif96.anchorCharifBenYomoCooked : SourceAnchor :=
  { id := "REMA.YD.95.2_96.4.charif_ben_yomo_cooked", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2 / YD 96:4"
    principle := "Davar Charif cooked in a Ben Yomo pot acquires full meat/dairy status; cooking with opposite food -> Assur D'Oraisa" }

def Seif96.anchorCharifBenYomoCold : SourceAnchor :=
  { id := "REMA.YD.95.2_96.4.charif_ben_yomo_cold", corpus := .rema, division := "YD"
    ref := "Rema YD 95:2 / YD 96:4"
    principle := "Davar Charif cooked in a Ben Yomo pot acquires full meat/dairy status (no Nat bar Nat); eating cold with opposite food -> Assur D'Rabbanan" }

def Seif96.anchorCharifIssur : SourceAnchor :=
  { id := "SA.YD.96.1_4.charif_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 96:1–4 / 103:6"
    principle := "Sharp food (Davar Charif) cooked in a non-kosher pot absorbed full non-kosher flavor -> Assur D'Oraisa" }

def Seif96.anchorCharifEinoBenYomo : SourceAnchor :=
  { id := "REMA.YD.96.charif_eino_ben_yomo", corpus := .rema, division := "YD"
    ref := "Rema YD 96 / 103:6"
    principle := "Davar Charif rejuvenates Eino Ben Yomo bliyos back to favorable taste (achulei m'chalyah l'shvach)" }

def Seif96.anchorCharifEinoBenYomoMechaber : SourceAnchor :=
  { id := "SA.YD.96.charif_eino_ben_yomo_mechaber", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 96 & 103:6 (Mechaber)"
    principle := "Mechaber: Eino Ben Yomo pot remains Nat Lifgam even with Davar Charif (outside duchka d'sakina)" }

def Seif96.anchorTransferBenYomoCharif : SourceAnchor :=
  { id := "SA.YD.96.1.transfer_ben_yomo_charif", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 96:1–4"
    principle := "Sharp food (Davar Charif) cooked in a ben-yomo utensil absorbs full direct flavor (breaks Nat bar Nat)" }

def Seif103_5_6.anchorEinoBenYomoIssurBdieved : SourceAnchor :=
  { id := "SA.YD.103.5.eino_ben_yomo_issur_bdieved", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:5"
    principle := "Clean Eino Ben Yomo non-kosher pot imparts stale flavor (Nat Lifgam) -> permitted b'dieved" }

def Seif103_5_6.anchorEinoBenYomoIssurLchatchila : SourceAnchor :=
  { id := "SA.YD.103.5.eino_ben_yomo_issur_lchatchila", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:5 / 93:1"
    principle := "Cooking l'chatchila in an Eino Ben Yomo non-kosher pot is forbidden D'Rabbanan (gezeirah atu Ben Yomo)" }

def Seif103_5_6.anchorEinoBenYomoBbc : SourceAnchor :=
  { id := "SA.YD.103.5.eino_ben_yomo_bbc", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 95:2 & 103:5"
    principle := "Clean Eino Ben Yomo meat/dairy pot imparts stale taste (Nat Lifgam) -> pareve food may be eaten with opposite type" }

def Seif103_5_6.anchorCharifRejuvenation : SourceAnchor :=
  { id := "REMA.YD.103.6.charif_rejuvenation", corpus := .rema, division := "YD"
    ref := "Rema YD 103:6 & YD 96"
    principle := "Sharp/pungent food (Davar Charif) rejuvenates stale Eino Ben Yomo bliyos back to favorable taste (achulei m'chalyah l'shvach)" }

def Seif103_5_6.anchorTransferEinoBenYomoLifgam : SourceAnchor :=
  { id := "SA.YD.103.5.transfer_eino_ben_yomo_lifgam", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 103:5"
    principle := "Clean eino ben-yomo utensil (>24h) imparts stale/impaired flavor (Nat Lifgam)" }

-- Canonical `anchorYD*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD95_pareve_pot                        := Seif95_1_2.anchorParevePot
abbrev anchorYD95_1_direct_residue_issur            := Seif95_1_2.anchorDirectResidueIssur
abbrev anchorYD95_1_direct_residue_bbc_cooked       := Seif95_1_2.anchorDirectResidueBbcCooked
abbrev anchorYD95_1_direct_residue_bbc_cold         := Seif95_1_2.anchorDirectResidueBbcCold
abbrev anchorYD95_1_dissura                         := Seif95_1_2.anchorDissura
abbrev anchorYD95_1_2_dheteira_mechaber             := Seif95_1_2.anchorDheteiraMechaber
abbrev anchorYD95_2_dheteira_lchatchila             := Seif95_1_2.anchorDheteiraRemaLchatchila
abbrev anchorYD95_2_dheteira_bdieved                := Seif95_1_2.anchorDheteiraBdieved
abbrev anchorYD79_1_non_kosher_companion            := Seif95_1_2.anchorNonKosherCompanion

abbrev anchorYD96_4_charif_ben_yomo_cooked          := Seif96.anchorCharifBenYomoCooked
abbrev anchorYD96_4_charif_ben_yomo_cold            := Seif96.anchorCharifBenYomoCold
abbrev anchorYD96_1_4_charif_issur                  := Seif96.anchorCharifIssur
abbrev anchorYD96_charif_eino_ben_yomo              := Seif96.anchorCharifEinoBenYomo
abbrev anchorYD96_charif_eino_ben_yomo_mechaber     := Seif96.anchorCharifEinoBenYomoMechaber

abbrev anchorYD103_5_eino_ben_yomo_issur_bdieved    := Seif103_5_6.anchorEinoBenYomoIssurBdieved
abbrev anchorYD103_5_eino_ben_yomo_issur_lchatchila := Seif103_5_6.anchorEinoBenYomoIssurLchatchila
abbrev anchorYD103_5_eino_ben_yomo_bbc              := Seif103_5_6.anchorEinoBenYomoBbc
abbrev anchorYD103_6_charif_rejuvenation            := Seif103_5_6.anchorCharifRejuvenation

abbrev anchorYD95_1_transfer_direct_residue         := Seif95_1_2.anchorTransferDirectResidue
abbrev anchorYD95_1_transfer_ben_yomo_nat_bar_nat   := Seif95_1_2.anchorTransferBenYomoNatBarNat
abbrev anchorYD96_1_transfer_ben_yomo_charif        := Seif96.anchorTransferBenYomoCharif
abbrev anchorYD103_5_transfer_eino_ben_yomo_lifgam  := Seif103_5_6.anchorTransferEinoBenYomoLifgam

/-! ## 4. Scope Cards (TCB Domain Boundaries) -/

def natBarNatCheckedDomains : List String :=
  [ "Utensil Bliyos & Nat bar Nat (SA YD 95–96, 103)" ]

def natBarNatUncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)"
  , "Waiting Times Between Meat & Dairy (SA YD 89)"
  , "Chanan — Chatichah Na'asis Neveilah (SA & Rema YD 92:1–4)"
  , "Ta'aruvos & Bitul b'Shishim in Multi-Ingredient Pots (SA YD 98–101)"
  , "Bishul Akum, Chalav Akum & Tevilas Keilim (SA YD 113–120)" ]

def natBarNatAssumedMetzius : List String :=
  [ "Utensil absorption status, 24-hour Ben Yomo recency, and cleanliness (b'ein residue) reflect verified metzius."
  , "Davar Charif classification (sharp/pungent vs. bland) reflects halachic food properties (YD 96)."
  , "For non-kosher Ben Yomo pots (Nat bar Nat d'Issura), food volume is assumed < 60x against utensil walls (YD 95:1)." ]

/-! ## 5. Thin Citation-Bearing `ScopedVerdict` Adapters & Dispute Trees -/

/-- Attach canonical citations to a pure `NatBarNatOutcome`. -/
def NatBarNatOutcome.toScopedVerdict : NatBarNatOutcome → ScopedVerdict
  | .nonKosherCompanion iss               => .applies iss .doraisa anchorYD79_1_non_kosher_companion.toCitation
  | .pareveNoConflict                     => .notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation
  | .directResidueIssur iss               => .applies iss .doraisa anchorYD95_1_direct_residue_issur.toCitation
  | .directResidueBbcCooked               => .applies .basarBeChalav .doraisa anchorYD95_1_direct_residue_bbc_cooked.toCitation
  | .directResidueBbcCold                 => .applies .basarBeChalav .derabanan anchorYD95_1_direct_residue_bbc_cold.toCitation
  | .charifIssur iss                      => .applies iss .doraisa anchorYD96_1_4_charif_issur.toCitation
  | .charifBenYomoBbcCooked               => .applies .basarBeChalav .doraisa anchorYD96_4_charif_ben_yomo_cooked.toCitation
  | .charifBenYomoBbcCold                 => .applies .basarBeChalav .derabanan anchorYD96_4_charif_ben_yomo_cold.toCitation
  | .charifEinoBenYomoBbc                 => .applies .basarBeChalav .derabanan anchorYD96_charif_eino_ben_yomo.toCitation
  | .secondDegreeDissura iss              => .applies iss .doraisa anchorYD95_1_dissura.toCitation
  | .secondDegreeDheteiraBdieved          => .notApplicable .basarBeChalav anchorYD95_2_dheteira_bdieved.toCitation
  | .secondDegreeDheteiraMechaberLchatchila => .notApplicable .basarBeChalav anchorYD95_1_2_dheteira_mechaber.toCitation
  | .secondDegreeDheteiraRemaLchatchila   => .applies .basarBeChalav .derabanan anchorYD95_2_dheteira_lchatchila.toCitation
  | .lifgamIssurBdieved iss               => .notApplicable iss anchorYD103_5_eino_ben_yomo_issur_bdieved.toCitation
  | .lifgamIssurLchatchila iss            => .applies iss .derabanan anchorYD103_5_eino_ben_yomo_issur_lchatchila.toCitation
  | .lifgamBbcPermitted                   => .notApplicable .basarBeChalav anchorYD103_5_eino_ben_yomo_bbc.toCitation

def Seif95_1_2.evalDirectResidueBbcConflict (cookedWithCompanion : Bool) : ScopedVerdict :=
  (Seif95_1_2.evalDirectResidueBbcConflictOutcome cookedWithCompanion).toScopedVerdict

def Seif95_1_2.evalSecondDegreeConflict
    [NatBarNatLchatchilaRule] (ctx : RulingContext) : ScopedVerdict :=
  (Seif95_1_2.evalSecondDegreeConflictOutcome ctx).toScopedVerdict

def Seif96.evalCharifMeatDairyConflict (benYomo cookedWithCompanion : Bool) : ScopedVerdict :=
  (Seif96.evalCharifMeatDairyConflictOutcome benYomo cookedWithCompanion).toScopedVerdict

def Seif103_5_6.evalLifgamIssur (iss : IssurId) (ctx : RulingContext) : ScopedVerdict :=
  (Seif103_5_6.evalLifgamIssurOutcome iss ctx).toScopedVerdict

/-- Citation-bearing Step 2 evaluator for consuming pareve food cooked in `pot` alongside or cooked with `companion`. -/
def evalEatCookedPareveWith
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (ctx : RulingContext)
    (cookedWithCompanion : Bool := false) : ScopedVerdict :=
  (evalEatCookedPareveWithOutcome pot isCharif companion ctx cookedWithCompanion).toScopedVerdict

/-- Alias for `evalEatCookedPareveWith`. -/
def evalCookAndEat
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (ctx : RulingContext) (cookedWithCompanion : Bool := false) : ScopedVerdict :=
  evalEatCookedPareveWith u isCharif eatenWith ctx cookedWithCompanion

/-- Trace-guided `DisputeTree` evaluator for the multi-hop utensil pipeline. -/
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

/-- Primary dispute-driven `HalachicResolution` for the multi-hop utensil pipeline. -/
def evalNatBarNatResolution
    (pot : Utensil)
    (isCharif : Bool)
    (companion : FlavorKind)
    (ctx : RulingContext)
    (cookedWithCompanion : Bool := false) : HalachicResolution :=
  (combineVerdictTrees
    [evalEatCookedPareveWithTree pot isCharif companion ctx cookedWithCompanion]).toResolution

end HalachaLib.YorehDeah.NatBarNat
