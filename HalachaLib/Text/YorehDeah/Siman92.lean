import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman92

/-!
# `HalachaLib.Text.YorehDeah.Siman92` — Display Helpers, Dispute Labels, Primary-Source Anchors & Scope Cards

All human-readable prose, `.pretty` formatters, `ChananDropScenario.toScenarioFacts`, citation cards
(`SourceAnchor`, split across `Seif02` and `Seif04`), dispute metadata (`DisputeMeta`), receipt scope
boundaries, thin `ScopedVerdict` citation adapters, and trace-guided `DisputeTree` evaluators for
BOTH rest-of-pot (`evalChananRestOfPotTree`) AND hit-piece (`evalChananHitPieceTree`) under SA & Rema
YD 92:2–4 (*Chatichah Na'asis Neveilah / Chanan*).
Strictly separated from `Spec/YorehDeah/Siman92.lean` and `Proofs/YorehDeah/Siman92.lean`
for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman92

open HalachaLib

/-! ## 1. Display Helpers -/

def DropIssurKind.pretty : DropIssurKind → String
  | .milkOnMeat      => "milk drop on meat (Basar B'Chalav, YD 92:2–4)"
  | .otherTorahIssur => "other Torah prohibition drop (She'ar Issurim, YD 92:4)"

/-! ## 2. Active *Machlokes* Display Metadata & *PosekBoundary* Prompt -/

def Seif04.disputeChananOnOtherIssurim : DisputeMeta :=
  { id           := "YD92:4.chananOnOtherIssurim"
    title        := "Chatichah Na'asis Neveilah (Chanan) on She'ar Issurim"
    source       := "SA & Rema YD 92:4"
    trueLabel    := "Chanan applies to all issurim when davuk/out of gravy (D'Rabbanan per Shach; hit piece forbidden even in gravy)"
    trueAnchors  := ["Rema (YD 92:4)", "Tosafos/Rosh", "Ashkenaz practice"]
    falseLabel   := "Chanan applies ONLY to Basar B'Chalav (measure 60x against drop; hit piece returns to permitted)"
    falseAnchors := ["Mechaber (SA 92:4)", "Rambam/Rashba", "Sefard practice"] }

export Seif04 (disputeChananOnOtherIssurim)

def Seif04.hefsedMerubahQuestion : String :=
  "Rema YD 92:4 applies Chanan to She'ar Issurim (D'Rabbanan per Shach), forbidding the pot; however, 60x exists against the original drop and Hefsed Merubah is present — consult a Posek whether to rely on Mechaber/lenient views."

/-! ## 3. Primary-Source Citation Anchors (`SourceAnchor`, Split Across `Seif02` & `Seif04`) -/

-- Se'if 92:2 anchors
def Seif02.anchorZeroDrop : SourceAnchor :=
  { id := "SA.YD.92.1.zero_drop", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:2"
    principle := "Zero forbidden drop volume produces no prohibition on hit piece or rest of pot" }

def Seif02.anchorHitPieceLocal60 : SourceAnchor :=
  { id := "SA.YD.92.1.hit_piece_local_60", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:2"
    principle := "Hit piece alone contains 60x against the drop -> drop is nullified locally, no Chanan" }

def Seif02.anchorHitPieceAssur : SourceAnchor :=
  { id := "SA.YD.92.1.hit_piece_assur", corpus := .shulchanAruch, division := "YD"
    ref := "SA & Rema YD 92:2–3"
    principle := "Hit piece lacks 60x against the drop without initial stirring -> hit piece itself is Assur D'Oraisa" }

def Seif02.anchorStirredCoveredOk : SourceAnchor :=
  { id := "SA.YD.92.1_2.stirred_covered_ok", corpus := .shulchanAruch, division := "YD"
    ref := "SA & Rema YD 92:2"
    principle := "Pot was stirred/covered initially (ni'er v'chisah m'techilah) and whole pot >= 60x drop -> no Chanan, entire pot permitted" }

def Seif02.anchorStirredCoveredBelow60 : SourceAnchor :=
  { id := "SA.YD.92.1_2.stirred_covered_below60", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:2"
    principle := "Even with initial stirring/covering, whole pot < 60x drop -> entire pot is Assur D'Oraisa" }

def Seif02.anchorNeverStirredRestOk : SourceAnchor :=
  { id := "REMA.YD.92.2.never_stirred_rest_ok", corpus := .rema, division := "YD"
    ref := "Rema YD 92:2"
    principle := "Pot never stirred or covered at all (lo ni'er klal): only hit piece is forbidden; rest of pot >= 60x drop is permitted" }

def Seif02.anchorNeverStirredRestBelow60 : SourceAnchor :=
  { id := "REMA.YD.92.2.never_stirred_rest_below60", corpus := .rema, division := "YD"
    ref := "Rema YD 92:2"
    principle := "Pot never stirred or covered at all and rest of pot < 60x drop -> rest of pot is Assur D'Oraisa" }

-- Se'if 92:4 anchors
def Seif04.anchorChananBbcDoraisa : SourceAnchor :=
  { id := "SA.YD.92.4.chanan_bbc_doraisa", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:2–4"
    principle := "Chanan in Basar B'Chalav applies L'Kuli Alma: rest of pot < 60x (piece + drop) -> Assur D'Oraisa" }

def Seif04.anchorChananBbcBitulOk : SourceAnchor :=
  { id := "SA.YD.92.4.chanan_bbc_bitul_ok", corpus := .shulchanAruch, division := "YD"
    ref := "SA & Rema YD 92:2–4"
    principle := "Rest of pot >= 60x effective Chanan forbidden volume (piece + drop) -> rest of pot permitted" }

def Seif04.anchorMechaberShearIssur : SourceAnchor :=
  { id := "SA.YD.92.4.mechaber_shear_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:4 (Mechaber)"
    principle := "Mechaber: Chanan does not apply to She'ar Issurim; whole pot >= 60x drop permits rest of pot and even the hit piece itself (חוזרת להיות מותרת)" }

def Seif04.anchorRemaNonDavukRestOk : SourceAnchor :=
  { id := "REMA.YD.92.4.non_davuk_rest_ok", corpus := .rema, division := "YD"
    ref := "Rema YD 92:4"
    principle := "Rema YD 92:4: She'ar Issur not davuk and piece partly in gravy -> no Chanan on rest of pot; whole pot joins to nullify drop" }

def Seif04.anchorRemaNonDavukHitPiece : SourceAnchor :=
  { id := "REMA.YD.92.4.non_davuk_hit_piece", corpus := .rema, division := "YD"
    ref := "Rema YD 92:4"
    principle := "Rema YD 92:4: Partly in gravy and not davuk -> no Chanan on rest of pot, but stringent to forbid hit piece itself (יש להחמיר לאסור אותה חתיכה)" }

def Seif04.anchorRemaChananShearIssur : SourceAnchor :=
  { id := "REMA.YD.92.4.chanan_shear_issur", corpus := .rema, division := "YD"
    ref := "Rema & Shach YD 92:4"
    principle := "Rema applies Chanan to She'ar Issurim (D'Rabbanan per Shach s.k. 19–21 when >= 60x drop but < 60x piece+drop)" }

def Seif04.anchorHefsedMerubah : SourceAnchor :=
  { id := "REMA_SHACH.YD.92.4.hefsed_merubah", corpus := .noseiKeilim, division := "YD"
    ref := "Rema & Shach YD 92:4"
    principle := "Chanan b'She'ar Issurim under Hefsed Merubah boundary (60x exists against original drop)" }

def Seif04.anchorBelowDrop60Doraisa : SourceAnchor :=
  { id := "SA.YD.92.4.below_drop_60_doraisa", corpus := .shulchanAruch, division := "YD"
    ref := "SA & Rema YD 92:4"
    principle := "Rest of pot / whole pot < 60x original Torah drop -> Assur D'Oraisa L'Kuli Alma (even under Mechaber or Hefsed Merubah)" }

-- Canonical `anchorYD92_*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD92_1_zero_drop                    := Seif02.anchorZeroDrop
abbrev anchorYD92_1_hit_piece_local_60           := Seif02.anchorHitPieceLocal60
abbrev anchorYD92_1_hit_piece_assur              := Seif02.anchorHitPieceAssur
abbrev anchorYD92_1_2_stirred_covered_ok         := Seif02.anchorStirredCoveredOk
abbrev anchorYD92_1_2_stirred_covered_below60    := Seif02.anchorStirredCoveredBelow60
abbrev anchorYD92_2_never_stirred_rest_ok        := Seif02.anchorNeverStirredRestOk
abbrev anchorYD92_2_never_stirred_rest_below60   := Seif02.anchorNeverStirredRestBelow60
abbrev anchorYD92_4_chanan_bbc_doraisa           := Seif04.anchorChananBbcDoraisa
abbrev anchorYD92_4_chanan_bbc_bitul_ok          := Seif04.anchorChananBbcBitulOk
abbrev anchorYD92_4_mechaber_shear_issur         := Seif04.anchorMechaberShearIssur
abbrev anchorYD92_4_rema_non_davuk_rest_ok       := Seif04.anchorRemaNonDavukRestOk
abbrev anchorYD92_4_rema_non_davuk_hit_piece     := Seif04.anchorRemaNonDavukHitPiece
abbrev anchorYD92_4_rema_chanan_shear_issur      := Seif04.anchorRemaChananShearIssur
abbrev anchorYD92_4_hefsed_merubah               := Seif04.anchorHefsedMerubah
abbrev anchorYD92_4_below_drop_60_doraisa        := Seif04.anchorBelowDrop60Doraisa

/-! ## 4. Scope Cards (TCB Domain Boundaries) -/

def chananCheckedDomains : List String :=
  [ "Chanan — Chatichah Na'asis Neveilah (SA & Rema YD 92:2–4)" ]

def chananUncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)"
  , "Ta'aruvos & Bitul b'Shishim in Multi-Ingredient Pots (SA YD 98–101)"
  , "Utensil Bliyos & Nat bar Nat (SA YD 95–96, 103)"
  , "Bishul Akum, Chalav Akum & Tevilas Keilim (SA YD 113–120)" ]

def chananAssumedMetzius : List String :=
  [ "Drop, hit piece, and rest-of-pot volumes are measured accurately in identical units."
  , "3-state stirring/covering timing (YD 92:2), davuk/out-of-gravy status (Rema YD 92:4), and Hefsed Merubah flags reflect verified metzius."
  , "Use evalChananReceipt for the rest of the pot and evalChananHitPieceReceipt for the hit piece itself." ]

/-! ## 5. Thin Citation-Bearing `ScopedVerdict` Adapters & Dispute Trees -/

/-- Convert a pure `ChananOutcome` for a scenario `sc` into a citation-bearing `ScopedVerdict`. -/
def renderChananOutcome
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : ChananOutcome → ScopedVerdict
  | .zeroDrop iss =>
    .notApplicable iss Seif02.anchorZeroDrop.toCitation
  | .pieceLocal60Ok iss =>
    .notApplicable iss
      ⟨Seif02.anchorHitPieceLocal60.ref,
       s!"Hit piece alone ({sc.pieceVol}) >= 60 * drop ({sc.dropVol}) -> drop nullified locally, no Chanan"⟩
  | .stirredInitiallyOk iss =>
    let totalPerm := sc.pieceVol + sc.restOfPotVol
    .notApplicable iss
      ⟨Seif02.anchorStirredCoveredOk.ref,
       s!"Pot stirred/covered initially: whole pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> permitted"⟩
  | .stirredInitiallyBelow60 iss =>
    let totalPerm := sc.pieceVol + sc.restOfPotVol
    .applies iss .doraisa
      ⟨Seif02.anchorStirredCoveredBelow60.ref,
       s!"Even with initial stirring/covering, whole pot ({totalPerm}) < 60 * drop ({sc.dropVol}) -> Assur D'Oraisa"⟩
  | .neverStirredHitPieceDoraisa iss =>
    .applies iss .doraisa
      ⟨Seif02.anchorHitPieceAssur.ref,
       s!"Pot never stirred/covered and hit piece ({sc.pieceVol}) < 60 * drop ({sc.dropVol}) -> hit piece itself is Assur D'Oraisa"⟩
  | .neverStirredRestOk iss =>
    .notApplicable iss
      ⟨Seif02.anchorNeverStirredRestOk.ref,
       s!"Pot never stirred/covered: rest of pot ({sc.restOfPotVol}) >= 60 * drop ({sc.dropVol}) -> only hit piece is forbidden, rest of pot is permitted"⟩
  | .neverStirredRestBelow60 iss =>
    .applies iss .doraisa
      ⟨Seif02.anchorNeverStirredRestBelow60.ref,
       s!"Pot never stirred/covered and rest of pot ({sc.restOfPotVol}) < 60 * drop ({sc.dropVol}) -> Assur D'Oraisa"⟩
  | .stirredLaterBbcHitPieceDoraisa =>
    .applies .basarBeChalav .doraisa
      ⟨Seif02.anchorHitPieceAssur.ref,
       s!"Basar B'Chalav hit piece ({sc.pieceVol}) < 60 * drop ({sc.dropVol}) became Chanan -> Assur D'Oraisa"⟩
  | .chananBitulOk iss =>
    let effForb := sc.pieceVol + sc.dropVol
    .notApplicable iss
      ⟨Seif04.anchorChananBbcBitulOk.ref,
       s!"Rest of pot ({sc.restOfPotVol}) >= 60 * Chanan volume ({effForb}) -> rest of pot is permitted"⟩
  | .chananBbcDoraisa =>
    let effForb := sc.pieceVol + sc.dropVol
    .applies .basarBeChalav .doraisa
      ⟨Seif04.anchorChananBbcDoraisa.ref,
       s!"Insufficient 60x in rest of pot ({sc.restOfPotVol}) against effective Chanan volume ({effForb})"⟩
  | .mechaberShearIssurRestOk =>
    let totalPerm := sc.pieceVol + sc.restOfPotVol
    .notApplicable .maachalosAsuros
      ⟨Seif04.anchorMechaberShearIssur.ref,
       s!"Mechaber (SA YD 92:4): no Chanan on She'ar Issurim; piece + rest of pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> rest of pot is permitted"⟩
  | .mechaberShearIssurHitPieceOk =>
    let totalPerm := sc.pieceVol + sc.restOfPotVol
    .notApplicable .maachalosAsuros
      ⟨Seif04.anchorMechaberShearIssur.ref,
       s!"No Chanan b'She'ar Issurim and whole pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> hit piece returns to permitted (אפילו חתיכה עצמה חוזרת להיות מותרת)"⟩
  | .remaNonDavukRestOk =>
    let totalPerm := sc.pieceVol + sc.restOfPotVol
    .notApplicable .maachalosAsuros
      ⟨Seif04.anchorRemaNonDavukRestOk.ref,
       s!"Rema YD 92:4: not davuk and partly in gravy -> no Chanan on rest of pot; whole pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> rest of pot is permitted"⟩
  | .remaChananHitPieceDerabanan =>
    .applies .maachalosAsuros .derabanan
      ⟨Seif04.anchorRemaChananShearIssur.ref,
       "Chanan b'She'ar Issurim (davuk or fully out of gravy): hit piece remains forbidden D'Rabbanan even with 60x against drop"⟩
  | .remaNonDavukHitPieceDerabanan =>
    .applies .maachalosAsuros .derabanan
      ⟨Seif04.anchorRemaNonDavukHitPiece.ref,
       "Partly in gravy and not davuk: no Chanan on rest of pot, but Rema is stringent to forbid the hit piece itself (יש להחמיר לאסור אותה חתיכה)"⟩
  | .belowDrop60WholePotDoraisa =>
    let totalPerm := sc.pieceVol + sc.restOfPotVol
    .applies .maachalosAsuros .doraisa
      ⟨Seif04.anchorBelowDrop60Doraisa.ref,
       s!"Whole pot ({totalPerm}) < 60 * drop ({sc.dropVol}) -> Assur D'Oraisa"⟩
  | .belowDrop60RestOfPotDoraisa =>
    .applies .maachalosAsuros .doraisa
      ⟨Seif04.anchorBelowDrop60Doraisa.ref,
       s!"Insufficient 60x in rest of pot ({sc.restOfPotVol}) against original drop ({sc.dropVol}) -> Assur D'Oraisa"⟩
  | .remaChananShearIssurDerabanan =>
    let effForb := sc.pieceVol + sc.dropVol
    .applies .maachalosAsuros .derabanan
      ⟨Seif04.anchorRemaChananShearIssur.ref,
       s!"Chanan b'She'ar Issurim (D'Rabbanan): rest of pot ({sc.restOfPotVol}) >= 60 * drop ({sc.dropVol}) but < 60 * Chanan volume ({effForb})"⟩
  | .remaChananHefsedMerubahBoundary =>
    .needsPosek .maachalosAsuros (.assur .derabanan)
      Seif04.hefsedMerubahQuestion Seif04.anchorHefsedMerubah.toCitation

/-- Citation-bearing evaluation of the **hit piece itself** in a YD 92:2–4 drop scenario
(parameterized on `ChananOnOtherIssurimRule`). -/
def evalChananHitPiece
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : ScopedVerdict :=
  renderChananOutcome sc (evalChananHitPieceOutcome sc)

/-- Citation-bearing evaluation of the **rest of the pot** in a YD 92:2–4 *Chanan* drop scenario. -/
def evalChananRestOfPot
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : ScopedVerdict :=
  renderChananOutcome sc (evalChananRestOfPotOutcome sc)

/-- Alias for `evalChananRestOfPot` evaluating a YD 92:2–4 *Chanan* drop scenario. -/
def evalChananDrop
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : ScopedVerdict :=
  evalChananRestOfPot sc

/-- Render a *Chanan* drop scenario into deterministic `PsakReceipt.scenarioFacts`,
explicitly surfacing the 3-state stirring history, *davuk*/gravy flag, and the hit piece's own status. -/
def ChananDropScenario.toScenarioFacts (sc : ChananDropScenario) : List (String × String) :=
  let hpMechaber := (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananHitPiece sc).floorRuling
  let hpRema     := (letI : ChananOnOtherIssurimRule := ⟨true⟩;  evalChananHitPiece sc).floorRuling
  let hitPieceStatus :=
    if hpMechaber == hpRema then
      match hpMechaber with
      | .assur .doraisa   => "ASSUR (D'Oraisa — must be removed)"
      | .assur .derabanan => "ASSUR (D'Rabbanan)"
      | .mutar            => "MUTAR"
    else
      s!"Machlokes YD 92:4 — Mechaber: {hpMechaber.pretty}; Rema: {hpRema.pretty}"
  [ ("Drop Kind", sc.dropKind.pretty)
  , ("Drop Volume", s!"{sc.dropVol} units (60x drop = {60 * sc.dropVol})")
  , ("Hit Piece Volume", s!"{sc.pieceVol} units (60x Chanan piece+drop = {60 * (sc.pieceVol + sc.dropVol)})")
  , ("Hit Piece Status (YD 92:2–4)", hitPieceStatus)
  , ("Rest of Pot Volume", s!"{sc.restOfPotVol} units (whole pot = {sc.pieceVol + sc.restOfPotVol})")
  , ("Stirring / Covering State (YD 92:2)", sc.stirring.pretty)
  , ("Davuk or Fully Out of Gravy (Rema YD 92:4)", if sc.isDavukOrFullyOutOfGravy then "Yes" else "No")
  , ("Hefsed Merubah (Substantial Loss)", if sc.hefsedMerubah then "Yes" else "No") ]

/-- Trace-guided `DisputeTree` evaluator for the **rest of the pot** in a YD 92:2–4 scenario.
Queries `disputeChananOnOtherIssurim` ONLY when `dropVol > 0`, `pieceVol < 60 * dropVol`,
`stirring = .stirredLaterOnly`, `dropKind = .otherTorahIssur`, AND `isDavukOrFullyOutOfGravy = true`. -/
def evalChananRestOfPotTree (sc : ChananDropScenario) : DisputeTree ScopedVerdict :=
  if sc.dropVol == 0 || hasSixtyFold sc.pieceVol sc.dropVol then
    .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananRestOfPot sc)
  else
    match sc.stirring with
    | .stirredOrCoveredInitially | .neverStirredOrCovered =>
      .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananRestOfPot sc)
    | .stirredLaterOnly =>
      match sc.dropKind with
      | .milkOnMeat =>
        .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananRestOfPot sc)
      | .otherTorahIssur =>
        if sc.isDavukOrFullyOutOfGravy then do
          let applies ← DisputeTree.ask disputeChananOnOtherIssurim
          letI : ChananOnOtherIssurimRule := ⟨applies⟩
          pure (evalChananRestOfPot sc)
        else
          .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananRestOfPot sc)

/-- Alias for `evalChananRestOfPotTree`. -/
def evalChananDropTree (sc : ChananDropScenario) : DisputeTree ScopedVerdict :=
  evalChananRestOfPotTree sc

/-- Trace-guided `DisputeTree` evaluator for the **hit piece itself** in a YD 92:2–4 scenario.
Queries `disputeChananOnOtherIssurim` when `dropVol > 0`, `pieceVol < 60 * dropVol`,
`stirring = .stirredLaterOnly`, `dropKind = .otherTorahIssur`, AND
`hasSixtyFold (pieceVol + restOfPotVol) dropVol` — EVEN when `isDavukOrFullyOutOfGravy = false`
(since Mechaber permits the hit piece while Rema YD 92:4 forbids it *D'Rabbanan*)! -/
def evalChananHitPieceTree (sc : ChananDropScenario) : DisputeTree ScopedVerdict :=
  if sc.dropVol == 0 || hasSixtyFold sc.pieceVol sc.dropVol then
    .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananHitPiece sc)
  else
    match sc.stirring with
    | .stirredOrCoveredInitially | .neverStirredOrCovered =>
      .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananHitPiece sc)
    | .stirredLaterOnly =>
      match sc.dropKind with
      | .milkOnMeat =>
        .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananHitPiece sc)
      | .otherTorahIssur =>
        if hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol then do
          let applies ← DisputeTree.ask disputeChananOnOtherIssurim
          letI : ChananOnOtherIssurimRule := ⟨applies⟩
          pure (evalChananHitPiece sc)
        else
          .leaf (letI : ChananOnOtherIssurimRule := ⟨false⟩; evalChananHitPiece sc)

/-- Dispute-driven `HalachicResolution` for the **rest of the pot** (YD 92:2–4). -/
def evalChananResolution (sc : ChananDropScenario) : HalachicResolution :=
  (combineVerdictTrees [evalChananRestOfPotTree sc]).toResolution

/-- Dispute-driven `HalachicResolution` for the **hit piece itself** (YD 92:2–4). -/
def evalChananHitPieceResolution (sc : ChananDropScenario) : HalachicResolution :=
  (combineVerdictTrees [evalChananHitPieceTree sc]).toResolution

end HalachaLib.YorehDeah.Siman92
