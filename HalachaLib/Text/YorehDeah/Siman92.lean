import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman92

/-!
# `HalachaLib.Text.YorehDeah.Siman92` — Display Helpers, Dispute Labels, Primary-Source Anchors & Scope Cards

All human-readable prose, `.pretty` formatters, `ChananDropScenario.toScenarioFacts`, citation cards
(`SourceAnchor`, 11 cards), dispute metadata (`DisputeMeta`), receipt scope boundaries, and thin
`ScopedVerdict` citation adapters for SA & Rema YD 92:1–4 (*Chatichah Na'asis Neveilah / Chanan*).
Strictly separated from `Spec/YorehDeah/Siman92.lean` and `Proofs/YorehDeah/Siman92.lean`
for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman92

open HalachaLib

/-! ## 1. Display Helpers -/

def DropIssurKind.pretty : DropIssurKind → String
  | .milkOnMeat      => "milk drop on meat (Basar B'Chalav, YD 92:1–4)"
  | .otherTorahIssur => "other Torah prohibition drop (She'ar Issurim, YD 92:4)"

/-! ## 2. Active *Machlokes* Display Metadata & *PosekBoundary* Prompt -/

def Seif01_04.disputeChananOnOtherIssurim : DisputeMeta :=
  { id           := "YD92:4.chananOnOtherIssurim"
    title        := "Chatichah Na'asis Neveilah (Chanan) on She'ar Issurim"
    source       := "SA & Rema YD 92:4"
    trueLabel    := "Chanan applies to all issurim (whole piece becomes forbidden volume; D'Rabbanan per Shach)"
    trueAnchors  := ["Rema (YD 92:4)", "Tosafos/Rosh", "Ashkenaz practice"]
    falseLabel   := "Chanan applies ONLY to Basar B'Chalav (measure 60x against drop alone)"
    falseAnchors := ["Mechaber (SA 92:4)", "Rambam/Rashba", "Sefard practice"] }

export Seif01_04 (disputeChananOnOtherIssurim)

def Seif01_04.hefsedMerubahQuestion : String :=
  "Rema YD 92:4 applies Chanan to She'ar Issurim (D'Rabbanan per Shach), forbidding the pot; however, 60x exists against the original drop and Hefsed Merubah is present — consult a Posek whether to rely on Mechaber/lenient views."

/-! ## 3. Primary-Source Citation Anchors (`SourceAnchor`, 11 Cards) -/

def Seif01_04.anchorZeroDrop : SourceAnchor :=
  { id := "SA.YD.92.1.zero_drop", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1"
    principle := "Zero forbidden drop volume produces no prohibition on hit piece or rest of pot" }

def Seif01_04.anchorHitPieceLocal60 : SourceAnchor :=
  { id := "SA.YD.92.1.hit_piece_local_60", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1"
    principle := "Hit piece alone contains 60x against the drop -> drop is nullified locally, no Chanan" }

def Seif01_04.anchorHitPieceAssur : SourceAnchor :=
  { id := "SA.YD.92.1.hit_piece_assur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1"
    principle := "Unstirred hit piece lacks 60x against the drop -> hit piece itself is Assur D'Oraisa" }

def Seif01_04.anchorStirredCoveredOk : SourceAnchor :=
  { id := "SA.YD.92.1_2.stirred_covered_ok", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1–2"
    principle := "Pot was stirred/covered (gi'es/kis'ah) and whole pot >= 60x drop -> no Chanan, entire pot permitted" }

def Seif01_04.anchorStirredCoveredBelow60 : SourceAnchor :=
  { id := "SA.YD.92.1_2.stirred_covered_below60", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1–2"
    principle := "Even with stirring/covering, whole pot < 60x drop -> entire pot is Assur D'Oraisa" }

def Seif01_04.anchorChananBbcDoraisa : SourceAnchor :=
  { id := "SA.YD.92.4.chanan_bbc_doraisa", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:4"
    principle := "Chanan in Basar B'Chalav applies L'Kuli Alma: rest of pot < 60x (piece + drop) -> Assur D'Oraisa" }

def Seif01_04.anchorChananBbcBitulOk : SourceAnchor :=
  { id := "SA.YD.92.4.chanan_bbc_bitul_ok", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1–4"
    principle := "Rest of pot >= 60x effective Chanan forbidden volume (piece + drop) -> rest of pot permitted" }

def Seif01_04.anchorMechaberShearIssur : SourceAnchor :=
  { id := "SA.YD.92.4.mechaber_shear_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:4 (Mechaber)"
    principle := "Mechaber: Chanan does not apply to She'ar Issurim; rest of pot >= 60x drop alone is permitted" }

def Seif01_04.anchorRemaChananShearIssur : SourceAnchor :=
  { id := "REMA.YD.92.4.chanan_shear_issur", corpus := .rema, division := "YD"
    ref := "Rema & Shach YD 92:4"
    principle := "Rema applies Chanan to She'ar Issurim (D'Rabbanan per Shach s.k. 19–21 when >= 60x drop but < 60x piece+drop)" }

def Seif01_04.anchorHefsedMerubah : SourceAnchor :=
  { id := "REMA_SHACH.YD.92.4.hefsed_merubah", corpus := .noseiKeilim, division := "YD"
    ref := "Rema & Shach YD 92:4"
    principle := "Chanan b'She'ar Issurim under Hefsed Merubah boundary (60x exists against original drop)" }

def Seif01_04.anchorBelowDrop60Doraisa : SourceAnchor :=
  { id := "SA.YD.92.4.below_drop_60_doraisa", corpus := .shulchanAruch, division := "YD"
    ref := "SA & Rema YD 92:4"
    principle := "Rest of pot < 60x original Torah drop -> Assur D'Oraisa L'Kuli Alma (even under Mechaber or Hefsed Merubah)" }

-- Canonical `anchorYD92_*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD92_1_zero_drop                  := Seif01_04.anchorZeroDrop
abbrev anchorYD92_1_hit_piece_local_60         := Seif01_04.anchorHitPieceLocal60
abbrev anchorYD92_1_hit_piece_assur            := Seif01_04.anchorHitPieceAssur
abbrev anchorYD92_1_2_stirred_covered_ok       := Seif01_04.anchorStirredCoveredOk
abbrev anchorYD92_1_2_stirred_covered_below60  := Seif01_04.anchorStirredCoveredBelow60
abbrev anchorYD92_4_chanan_bbc_doraisa         := Seif01_04.anchorChananBbcDoraisa
abbrev anchorYD92_4_chanan_bbc_bitul_ok        := Seif01_04.anchorChananBbcBitulOk
abbrev anchorYD92_4_mechaber_shear_issur       := Seif01_04.anchorMechaberShearIssur
abbrev anchorYD92_4_rema_chanan_shear_issur    := Seif01_04.anchorRemaChananShearIssur
abbrev anchorYD92_4_hefsed_merubah             := Seif01_04.anchorHefsedMerubah
abbrev anchorYD92_4_below_drop_60_doraisa      := Seif01_04.anchorBelowDrop60Doraisa

/-! ## 4. Scope Cards (TCB Domain Boundaries) -/

def chananCheckedDomains : List String :=
  [ "Chanan — Chatichah Na'asis Neveilah (SA & Rema YD 92:1–4)" ]

def chananUncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)"
  , "Ta'aruvos & Bitul b'Shishim in Multi-Ingredient Pots (SA YD 98–101)"
  , "Utensil Bliyos & Nat bar Nat (SA YD 95–96, 103)"
  , "Bishul Akum, Chalav Akum & Tevilas Keilim (SA YD 113–120)" ]

def chananAssumedMetzius : List String :=
  [ "Drop, hit piece, and rest-of-pot volumes are measured accurately in identical units."
  , "Stirring/covering (gi'es/kis'ah) timing and Hefsed Merubah flags reflect verified metzius."
  , "Note: when unstirred and pieceVol < 60 * dropVol, the hit piece itself is Assur D'Oraisa (SA YD 92:1) and must be removed; this receipt evaluates the rest of the pot." ]

/-! ## 5. Thin Citation-Bearing `ScopedVerdict` Adapters & Dispute Trees -/

/-- Citation-bearing evaluation of the **hit piece itself** in a YD 92:1–4 drop scenario. -/
def Seif01_04.evalHitPiece (sc : ChananDropScenario) : ScopedVerdict :=
  let totalPerm := sc.pieceVol + sc.restOfPotVol
  match Seif01_04.evalHitPieceOutcome sc with
  | .zeroDrop iss =>
    .notApplicable iss Seif01_04.anchorZeroDrop.toCitation
  | .stirredCoveredOk iss =>
    .notApplicable iss
      ⟨Seif01_04.anchorStirredCoveredOk.ref,
       s!"Pot stirred/covered and whole pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> hit piece is permitted"⟩
  | .stirredCoveredBelow60 iss =>
    .applies iss .doraisa
      ⟨Seif01_04.anchorStirredCoveredBelow60.ref,
       s!"Whole pot ({totalPerm}) < 60 * drop ({sc.dropVol}) -> hit piece is Assur D'Oraisa"⟩
  | .pieceLocal60Ok iss =>
    .notApplicable iss
      ⟨Seif01_04.anchorHitPieceLocal60.ref,
       s!"Hit piece alone ({sc.pieceVol}) >= 60 * drop ({sc.dropVol}) -> permitted"⟩
  | .hitPieceAssur iss =>
    .applies iss .doraisa
      ⟨Seif01_04.anchorHitPieceAssur.ref,
       s!"Unstirred hit piece ({sc.pieceVol}) < 60 * drop ({sc.dropVol}) -> hit piece itself is Assur D'Oraisa"⟩
  | .chananBitulOk iss =>
    .notApplicable iss Seif01_04.anchorChananBbcBitulOk.toCitation
  | .chananBbcDoraisa =>
    .applies .basarBeChalav .doraisa Seif01_04.anchorChananBbcDoraisa.toCitation
  | .mechaberShearIssurOk =>
    .notApplicable .maachalosAsuros Seif01_04.anchorMechaberShearIssur.toCitation
  | .belowDrop60WholePotDoraisa | .belowDrop60RestOfPotDoraisa =>
    .applies .maachalosAsuros .doraisa Seif01_04.anchorBelowDrop60Doraisa.toCitation
  | .remaChananShearIssurDerabanan =>
    .applies .maachalosAsuros .derabanan Seif01_04.anchorRemaChananShearIssur.toCitation
  | .remaChananHefsedMerubahBoundary =>
    .needsPosek .maachalosAsuros (.assur .derabanan)
      Seif01_04.hefsedMerubahQuestion Seif01_04.anchorHefsedMerubah.toCitation

/-- Citation-bearing evaluation of the **rest of the pot** in a YD 92:1–4 *Chanan* drop scenario. -/
def Seif01_04.evalRestOfPot
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : ScopedVerdict :=
  let totalPerm := sc.pieceVol + sc.restOfPotVol
  let effForb := Seif01_04.effectiveForbiddenVol sc
  match Seif01_04.evalRestOfPotOutcome sc with
  | .zeroDrop iss =>
    .notApplicable iss Seif01_04.anchorZeroDrop.toCitation
  | .stirredCoveredOk iss =>
    .notApplicable iss
      ⟨Seif01_04.anchorStirredCoveredOk.ref,
       s!"Pot was stirred/covered (gi'es/kis'ah): whole pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> permitted"⟩
  | .stirredCoveredBelow60 iss =>
    .applies iss .doraisa
      ⟨Seif01_04.anchorStirredCoveredBelow60.ref,
       s!"Even with stirring/covering, whole pot ({totalPerm}) < 60 * drop ({sc.dropVol}) -> Assur"⟩
  | .pieceLocal60Ok iss =>
    .notApplicable iss
      ⟨Seif01_04.anchorHitPieceLocal60.ref,
       s!"Piece alone ({sc.pieceVol}) >= 60 * drop ({sc.dropVol}) -> drop is nullified locally, no Chanan"⟩
  | .hitPieceAssur iss =>
    .applies iss .doraisa Seif01_04.anchorHitPieceAssur.toCitation
  | .mechaberShearIssurOk =>
    .notApplicable .maachalosAsuros
      ⟨Seif01_04.anchorMechaberShearIssur.ref,
       s!"Mechaber (SA YD 92:4): no Chanan on She'ar Issurim; piece + rest of pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> rest of pot is permitted"⟩
  | .belowDrop60WholePotDoraisa =>
    .applies .maachalosAsuros .doraisa
      ⟨Seif01_04.anchorBelowDrop60Doraisa.ref,
       s!"Insufficient 60x in whole pot ({totalPerm}) against original drop ({sc.dropVol})"⟩
  | .chananBitulOk iss =>
    .notApplicable iss
      ⟨Seif01_04.anchorChananBbcBitulOk.ref,
       s!"Rest of pot ({sc.restOfPotVol}) >= 60 * effective forbidden volume ({effForb}) -> rest of pot is permitted"⟩
  | .remaChananHefsedMerubahBoundary =>
    .needsPosek .maachalosAsuros (.assur .derabanan)
      Seif01_04.hefsedMerubahQuestion Seif01_04.anchorHefsedMerubah.toCitation
  | .remaChananShearIssurDerabanan =>
    .applies .maachalosAsuros .derabanan
      ⟨Seif01_04.anchorRemaChananShearIssur.ref,
       s!"Chanan b'She'ar Issurim (D'Rabbanan): rest of pot ({sc.restOfPotVol}) >= 60 * drop ({sc.dropVol}) but < 60 * Chanan volume ({effForb})"⟩
  | .chananBbcDoraisa =>
    .applies .basarBeChalav .doraisa
      ⟨Seif01_04.anchorChananBbcDoraisa.ref,
       s!"Insufficient 60x in rest of pot ({sc.restOfPotVol}) against effective forbidden volume ({effForb})"⟩
  | .belowDrop60RestOfPotDoraisa =>
    .applies .maachalosAsuros .doraisa
      ⟨Seif01_04.anchorBelowDrop60Doraisa.ref,
       s!"Insufficient 60x in rest of pot ({sc.restOfPotVol}) against original drop ({sc.dropVol})"⟩

/-- Render a *Chanan* drop scenario into deterministic `PsakReceipt.scenarioFacts`,
explicitly surfacing the hit piece's own YD 92:1 status (`L2`). -/
def ChananDropScenario.toScenarioFacts (sc : ChananDropScenario) : List (String × String) :=
  let hitPieceStatus :=
    match Seif01_04.evalHitPiece sc with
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

/-- Evaluate the **hit piece itself** in a YD 92:1–4 drop scenario. -/
def evalChananHitPiece (sc : ChananDropScenario) : ScopedVerdict :=
  Seif01_04.evalHitPiece sc

/-- Evaluate the **rest of the pot** in a YD 92:1–4 *Chanan* drop scenario. -/
def evalChananRestOfPot
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : ScopedVerdict :=
  Seif01_04.evalRestOfPot sc

/-- Alias for `evalChananRestOfPot` evaluating a YD 92:1–4 *Chanan* drop scenario. -/
def evalChananDrop
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : ScopedVerdict :=
  evalChananRestOfPot sc

/-- Trace-guided `DisputeTree` evaluator for a YD 92:1–4 *Chanan* drop scenario. -/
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

/-- Dispute-driven `HalachicResolution` for a YD 92:1–4 *Chanan* drop scenario. -/
def evalChananResolution (sc : ChananDropScenario) : HalachicResolution :=
  (combineVerdictTrees [evalChananRestOfPotTree sc]).toResolution

end HalachaLib.YorehDeah.Siman92
