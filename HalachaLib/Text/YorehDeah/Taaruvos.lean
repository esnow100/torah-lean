import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Taaruvos

/-!
# `HalachaLib.Text.YorehDeah.Taaruvos` — Display Helpers, Dispute Labels, Primary-Source Anchors & Scope Cards

All human-readable prose, `.pretty` formatters, `toScenarioFacts`, citation cards (`SourceAnchor`),
dispute metadata (`DisputeMeta`), receipt scope boundaries, and thin `ScopedVerdict` citation adapters
for SA & Rema YD 92:1–4, 98–101 (*Ta'aruvos*, *Bitul b'Shishim*, and *Chanan*).
Strictly separated from `Spec/YorehDeah/Taaruvos.lean` and `Proofs/YorehDeah/Taaruvos.lean`
for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Taaruvos

open HalachaLib

/-! ## 1. Display Helpers -/

def DropIssurKind.pretty : DropIssurKind → String
  | .milkOnMeat      => "milk drop on meat (Basar B'Chalav, YD 92:1–4)"
  | .otherTorahIssur => "other Torah prohibition drop (She'ar Issurim, YD 92:4)"

def IngredientStatus.pretty : IngredientStatus → String
  | .permitted => "permitted"
  | .forbidden iss .doraisa   => s!"forbidden ({iss.pretty}, D'Oraisa)"
  | .forbidden iss .derabanan => s!"forbidden ({iss.pretty}, D'Rabbanan)"

def PotIngredient.pretty (x : PotIngredient) : String :=
  let locks : List String :=
    (if x.isBeryah then ["Beryah"] else []) ++
    (if x.isDavarChashuv then ["Davar Chashuv"] else []) ++
    (if x.isSoleMaamid then ["Sole Ma'amid"] else [])
  let lockStr := if locks.isEmpty then "" else s!" [{String.intercalate ", " locks}]"
  s!"{x.name} ({x.volume} units; {x.status.pretty}{lockStr})"

/-! ## 2. Active *Machlokes* Display Metadata & *PosekBoundary* Prompt -/

def Seif92_1_4.disputeChananOnOtherIssurim : DisputeMeta :=
  { id           := "YD92:4.chananOnOtherIssurim"
    title        := "Chatichah Na'asis Neveilah (Chanan) on She'ar Issurim"
    source       := "SA & Rema YD 92:4"
    trueLabel    := "Chanan applies to all issurim (whole piece becomes forbidden volume; D'Rabbanan per Shach)"
    trueAnchors  := ["Rema (YD 92:4)", "Tosafos/Rosh", "Ashkenaz practice"]
    falseLabel   := "Chanan applies ONLY to Basar B'Chalav (measure 60x against drop alone)"
    falseAnchors := ["Mechaber (SA 92:4)", "Rambam/Rashba", "Sefard practice"] }

export Seif92_1_4 (disputeChananOnOtherIssurim)

def Seif92_1_4.hefsedMerubahQuestion : String :=
  "Rema YD 92:4 applies Chanan to She'ar Issurim (D'Rabbanan per Shach), forbidding the pot; however, 60x exists against the original drop and Hefsed Merubah is present — consult a Posek whether to rely on Mechaber/lenient views."

/-! ## 3. Primary-Source Citation Anchors (`SourceAnchor`, 18 Cards by Se'if) -/

def Seif92_1_4.anchorZeroDrop : SourceAnchor :=
  { id := "SA.YD.92.1.zero_drop", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1"
    principle := "Zero forbidden drop volume produces no prohibition on hit piece or rest of pot" }

def Seif92_1_4.anchorHitPieceLocal60 : SourceAnchor :=
  { id := "SA.YD.92.1.hit_piece_local_60", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1"
    principle := "Hit piece alone contains 60x against the drop -> drop is nullified locally, no Chanan" }

def Seif92_1_4.anchorHitPieceAssur : SourceAnchor :=
  { id := "SA.YD.92.1.hit_piece_assur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1"
    principle := "Unstirred hit piece lacks 60x against the drop -> hit piece itself is Assur D'Oraisa" }

def Seif92_1_4.anchorStirredCoveredOk : SourceAnchor :=
  { id := "SA.YD.92.1_2.stirred_covered_ok", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1–2"
    principle := "Pot was stirred/covered (gi'es/kis'ah) and whole pot >= 60x drop -> no Chanan, entire pot permitted" }

def Seif92_1_4.anchorStirredCoveredBelow60 : SourceAnchor :=
  { id := "SA.YD.92.1_2.stirred_covered_below60", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1–2"
    principle := "Even with stirring/covering, whole pot < 60x drop -> entire pot is Assur D'Oraisa" }

def Seif92_1_4.anchorChananBbcDoraisa : SourceAnchor :=
  { id := "SA.YD.92.4.chanan_bbc_doraisa", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:4"
    principle := "Chanan in Basar B'Chalav applies L'Kuli Alma: rest of pot < 60x (piece + drop) -> Assur D'Oraisa" }

def Seif92_1_4.anchorChananBbcBitulOk : SourceAnchor :=
  { id := "SA.YD.92.4.chanan_bbc_bitul_ok", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:1–4"
    principle := "Rest of pot >= 60x effective Chanan forbidden volume (piece + drop) -> rest of pot permitted" }

def Seif92_1_4.anchorMechaberShearIssur : SourceAnchor :=
  { id := "SA.YD.92.4.mechaber_shear_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 92:4 (Mechaber)"
    principle := "Mechaber: Chanan does not apply to She'ar Issurim; rest of pot >= 60x drop alone is permitted" }

def Seif92_1_4.anchorRemaChananShearIssur : SourceAnchor :=
  { id := "REMA.YD.92.4.chanan_shear_issur", corpus := .rema, division := "YD"
    ref := "Rema & Shach YD 92:4"
    principle := "Rema applies Chanan to She'ar Issurim (D'Rabbanan per Shach s.k. 19–21 when >= 60x drop but < 60x piece+drop)" }

def Seif92_1_4.anchorHefsedMerubah : SourceAnchor :=
  { id := "REMA_SHACH.YD.92.4.hefsed_merubah", corpus := .noseiKeilim, division := "YD"
    ref := "Rema & Shach YD 92:4"
    principle := "Chanan b'She'ar Issurim under Hefsed Merubah boundary (60x exists against original drop)" }

def Seif92_1_4.anchorBelowDrop60Doraisa : SourceAnchor :=
  { id := "SA.YD.92.4.below_drop_60_doraisa", corpus := .shulchanAruch, division := "YD"
    ref := "SA & Rema YD 92:4"
    principle := "Rest of pot < 60x original Torah drop -> Assur D'Oraisa L'Kuli Alma (even under Mechaber or Hefsed Merubah)" }

def Seif98_99.anchorNoIssur : SourceAnchor :=
  { id := "SA.YD.98.no_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 98:1"
    principle := "No forbidden ingredients present in the pot" }

def Seif98_99.anchorBitulOk : SourceAnchor :=
  { id := "SA.YD.98.1.bitul_ok", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 98:1"
    principle := "Bitul b'Shishim: b'dieved with >= 60x permitted volume and no non-nullifiable lock -> nullified" }

def Seif98_99.anchorBelow60 : SourceAnchor :=
  { id := "SA.YD.98.1.below_60", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 98:1"
    principle := "Insufficient volume for 60x bitul (totalPermittedVol < 60 * totalForbiddenVol) -> pot forbidden at strictest tier" }

def Seif98_99.anchorEinMevatlin : SourceAnchor :=
  { id := "SA.YD.99.5.ein_mevatlin", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 99:5"
    principle := "Ein Mevatlin Issur L'Chatchila: cannot rely on 60x bitul l'chatchila or after intentional nullification (k'nas)" }

def Seif98_99.anchorMaamidSole : SourceAnchor :=
  { id := "SA.YD.99.maamid_sole", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:11 / 99"
    principle := "An intrinsically forbidden sole coagulant (Davar HaMa'amid) is never nullified" }

def Seif100_101.anchorBeryah : SourceAnchor :=
  { id := "SA.YD.100.1.beryah", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 100:1"
    principle := "A whole forbidden creature (Beryah) is never nullified even in 1000x" }

def Seif100_101.anchorDavarChashuv : SourceAnchor :=
  { id := "SA.YD.101.1.davar_chashuv", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 101:1"
    principle := "A dignified forbidden piece (Chatichah Ha'Re'uyah L'Hiskabed) is not nullified" }

-- Canonical `anchorYD*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD92_1_zero_drop                  := Seif92_1_4.anchorZeroDrop
abbrev anchorYD92_1_hit_piece_local_60         := Seif92_1_4.anchorHitPieceLocal60
abbrev anchorYD92_1_hit_piece_assur            := Seif92_1_4.anchorHitPieceAssur
abbrev anchorYD92_1_2_stirred_covered_ok       := Seif92_1_4.anchorStirredCoveredOk
abbrev anchorYD92_1_2_stirred_covered_below60  := Seif92_1_4.anchorStirredCoveredBelow60
abbrev anchorYD92_4_chanan_bbc_doraisa         := Seif92_1_4.anchorChananBbcDoraisa
abbrev anchorYD92_4_chanan_bbc_bitul_ok        := Seif92_1_4.anchorChananBbcBitulOk
abbrev anchorYD92_4_mechaber_shear_issur       := Seif92_1_4.anchorMechaberShearIssur
abbrev anchorYD92_4_rema_chanan_shear_issur    := Seif92_1_4.anchorRemaChananShearIssur
abbrev anchorYD92_4_hefsed_merubah             := Seif92_1_4.anchorHefsedMerubah
abbrev anchorYD92_4_below_drop_60_doraisa      := Seif92_1_4.anchorBelowDrop60Doraisa

abbrev anchorYD98_no_issur                     := Seif98_99.anchorNoIssur
abbrev anchorYD98_1_bitul_ok                   := Seif98_99.anchorBitulOk
abbrev anchorYD98_1_below_60                   := Seif98_99.anchorBelow60
abbrev anchorYD99_5_ein_mevatlin               := Seif98_99.anchorEinMevatlin
abbrev anchorYD99_maamid_sole                  := Seif98_99.anchorMaamidSole
abbrev anchorYD100_1_beryah                    := Seif100_101.anchorBeryah
abbrev anchorYD101_1_davar_chashuv             := Seif100_101.anchorDavarChashuv

/-! ## 4. Scope Cards (TCB Domain Boundaries) -/

def potBitulCheckedDomains : List String :=
  [ "Ta'aruvos & Bitul b'Shishim (SA YD 98–101)" ]

def potBitulUncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)"
  , "Chanan — Chatichah Na'asis Neveilah (SA & Rema YD 92:1–4)"
  , "Utensil Bliyos & Nat bar Nat (SA YD 95–96, 103)"
  , "Tola'im / Insects & Bedikas Tola'im (SA YD 84)"
  , "Bishul Akum, Chalav Akum & Tevilas Keilim (SA YD 113–120)" ]

def potBitulAssumedMetzius : List String :=
  [ "All ingredient volumes are measured accurately in identical units."
  , "Non-nullifiable flags (Beryah, Davar Chashuv, Sole Ma'amid) reflect verified physical metzius."
  , "No unlisted forbidden ingredients or utensil bliyos are present." ]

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

/-- Primary `IssurId` among forbidden ingredients (defaults to `.custom "Taaruvos"` if none). -/
def primaryForbiddenIssur (xs : List PotIngredient) : IssurId :=
  (primaryForbiddenIssur? xs).getD (.custom "Taaruvos")

/-- Citation-bearing evaluation of the **hit piece itself** in a YD 92:1–4 drop scenario. -/
def Seif92_1_4.evalHitPiece (sc : ChananDropScenario) : ScopedVerdict :=
  let totalPerm := sc.pieceVol + sc.restOfPotVol
  match Seif92_1_4.evalHitPieceOutcome sc with
  | .zeroDrop iss =>
    .notApplicable iss Seif92_1_4.anchorZeroDrop.toCitation
  | .stirredCoveredOk iss =>
    .notApplicable iss
      ⟨Seif92_1_4.anchorStirredCoveredOk.ref,
       s!"Pot stirred/covered and whole pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> hit piece is permitted"⟩
  | .stirredCoveredBelow60 iss =>
    .applies iss .doraisa
      ⟨Seif92_1_4.anchorStirredCoveredBelow60.ref,
       s!"Whole pot ({totalPerm}) < 60 * drop ({sc.dropVol}) -> hit piece is Assur D'Oraisa"⟩
  | .pieceLocal60Ok iss =>
    .notApplicable iss
      ⟨Seif92_1_4.anchorHitPieceLocal60.ref,
       s!"Hit piece alone ({sc.pieceVol}) >= 60 * drop ({sc.dropVol}) -> permitted"⟩
  | .hitPieceAssur iss =>
    .applies iss .doraisa
      ⟨Seif92_1_4.anchorHitPieceAssur.ref,
       s!"Unstirred hit piece ({sc.pieceVol}) < 60 * drop ({sc.dropVol}) -> hit piece itself is Assur D'Oraisa"⟩
  | .chananBitulOk iss =>
    .notApplicable iss Seif92_1_4.anchorChananBbcBitulOk.toCitation
  | .chananBbcDoraisa =>
    .applies .basarBeChalav .doraisa Seif92_1_4.anchorChananBbcDoraisa.toCitation
  | .mechaberShearIssurOk =>
    .notApplicable .maachalosAsuros Seif92_1_4.anchorMechaberShearIssur.toCitation
  | .belowDrop60WholePotDoraisa | .belowDrop60RestOfPotDoraisa =>
    .applies .maachalosAsuros .doraisa Seif92_1_4.anchorBelowDrop60Doraisa.toCitation
  | .remaChananShearIssurDerabanan =>
    .applies .maachalosAsuros .derabanan Seif92_1_4.anchorRemaChananShearIssur.toCitation
  | .remaChananHefsedMerubahBoundary =>
    .needsPosek .maachalosAsuros (.assur .derabanan)
      Seif92_1_4.hefsedMerubahQuestion Seif92_1_4.anchorHefsedMerubah.toCitation

/-- Citation-bearing evaluation of the **rest of the pot** in a YD 92:1–4 *Chanan* drop scenario. -/
def Seif92_1_4.evalRestOfPot
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : ScopedVerdict :=
  let totalPerm := sc.pieceVol + sc.restOfPotVol
  let effForb := Seif92_1_4.effectiveForbiddenVol sc
  match Seif92_1_4.evalRestOfPotOutcome sc with
  | .zeroDrop iss =>
    .notApplicable iss Seif92_1_4.anchorZeroDrop.toCitation
  | .stirredCoveredOk iss =>
    .notApplicable iss
      ⟨Seif92_1_4.anchorStirredCoveredOk.ref,
       s!"Pot was stirred/covered (gi'es/kis'ah): whole pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> permitted"⟩
  | .stirredCoveredBelow60 iss =>
    .applies iss .doraisa
      ⟨Seif92_1_4.anchorStirredCoveredBelow60.ref,
       s!"Even with stirring/covering, whole pot ({totalPerm}) < 60 * drop ({sc.dropVol}) -> Assur"⟩
  | .pieceLocal60Ok iss =>
    .notApplicable iss
      ⟨Seif92_1_4.anchorHitPieceLocal60.ref,
       s!"Piece alone ({sc.pieceVol}) >= 60 * drop ({sc.dropVol}) -> drop is nullified locally, no Chanan"⟩
  | .hitPieceAssur iss =>
    .applies iss .doraisa Seif92_1_4.anchorHitPieceAssur.toCitation
  | .mechaberShearIssurOk =>
    .notApplicable .maachalosAsuros
      ⟨Seif92_1_4.anchorMechaberShearIssur.ref,
       s!"Mechaber (SA YD 92:4): no Chanan on She'ar Issurim; piece + rest of pot ({totalPerm}) >= 60 * drop ({sc.dropVol}) -> rest of pot is permitted"⟩
  | .belowDrop60WholePotDoraisa =>
    .applies .maachalosAsuros .doraisa
      ⟨Seif92_1_4.anchorBelowDrop60Doraisa.ref,
       s!"Insufficient 60x in whole pot ({totalPerm}) against original drop ({sc.dropVol})"⟩
  | .chananBitulOk iss =>
    .notApplicable iss
      ⟨Seif92_1_4.anchorChananBbcBitulOk.ref,
       s!"Rest of pot ({sc.restOfPotVol}) >= 60 * effective forbidden volume ({effForb}) -> rest of pot is permitted"⟩
  | .remaChananHefsedMerubahBoundary =>
    .needsPosek .maachalosAsuros (.assur .derabanan)
      Seif92_1_4.hefsedMerubahQuestion Seif92_1_4.anchorHefsedMerubah.toCitation
  | .remaChananShearIssurDerabanan =>
    .applies .maachalosAsuros .derabanan
      ⟨Seif92_1_4.anchorRemaChananShearIssur.ref,
       s!"Chanan b'She'ar Issurim (D'Rabbanan): rest of pot ({sc.restOfPotVol}) >= 60 * drop ({sc.dropVol}) but < 60 * Chanan volume ({effForb})"⟩
  | .chananBbcDoraisa =>
    .applies .basarBeChalav .doraisa
      ⟨Seif92_1_4.anchorChananBbcDoraisa.ref,
       s!"Insufficient 60x in rest of pot ({sc.restOfPotVol}) against effective forbidden volume ({effForb})"⟩
  | .belowDrop60RestOfPotDoraisa =>
    .applies .maachalosAsuros .doraisa
      ⟨Seif92_1_4.anchorBelowDrop60Doraisa.ref,
       s!"Insufficient 60x in rest of pot ({sc.restOfPotVol}) against original drop ({sc.dropVol})"⟩

/-- Citation-bearing evaluation of 60× ratio & *Ein Mevatlin* (SA YD 98:1 & 99:5). -/
def Seif98_99.evalRatioAndEinMevatlin
    (iss : IssurId) (tier : NormTier) (permV forbV : Nat)
    (intentional : Bool) (ctx : RulingContext) : ScopedVerdict :=
  match Seif98_99.evalRatioAndEinMevatlinOutcome tier permV forbV intentional ctx with
  | .belowSixtyFold t =>
    .applies iss t
      ⟨Seif98_99.anchorBelow60.ref,
       s!"Insufficient volume for 60x bitul: permitted volume {permV} < 60 * forbidden volume {forbV}"⟩
  | .einMevatlin =>
    .applies iss .derabanan Seif98_99.anchorEinMevatlin.toCitation
  | .bitulOk =>
    .notApplicable iss
      ⟨Seif98_99.anchorBitulOk.ref,
       s!"Nullified in 60x (Bitul b'Shishim): permitted volume {permV} >= 60 * forbidden volume {forbV}"⟩

/-- Verdict emitted when a non-nullifiable lock prevents *Bitul b'Shishim*. -/
def Seif100_101.evalLockVerdict (iss : IssurId) (tier : NormTier) :
    Seif100_101.NonNullifiableLock → ScopedVerdict
  | .beryah       => .applies iss tier Seif100_101.anchorBeryah.toCitation
  | .davarChashuv => .applies iss tier Seif100_101.anchorDavarChashuv.toCitation
  | .soleMaamid   => .applies iss tier Seif98_99.anchorMaamidSole.toCitation

/-- Render a multi-ingredient pot scenario into deterministic `PsakReceipt.scenarioFacts`. -/
def potToScenarioFacts
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) :
    List (String × String) :=
  let permV := totalPermittedVol pot
  let forbV := totalForbiddenVol pot
  let forbItems := pot.filter (fun x => x.isForbidden && x.volume > 0)
  let forbVolStr :=
    match Seif100_101.detectLock forbItems with
    | some _ =>
      if hasSixtyFold permV forbV then
        s!"{forbV} units (non-nullifiable lock active)"
      else
        s!"{forbV} units (60x threshold = {60 * forbV}; non-nullifiable lock also active)"
    | none =>
      s!"{forbV} units (60x threshold = {60 * forbV})"
  [ ("Pot Ingredients", String.intercalate "; " (pot.map PotIngredient.pretty))
  , ("Total Permitted Volume", s!"{permV} units")
  , ("Total Forbidden Volume", forbVolStr)
  , ("Context", ctx.pretty)
  , ("Intentional Nullification (Ein Mevatlin)", if intentional then "Yes" else "No") ]

/-- Render a *Chanan* drop scenario into deterministic `PsakReceipt.scenarioFacts`,
explicitly surfacing the hit piece's own YD 92:1 status (`L2`). -/
def ChananDropScenario.toScenarioFacts (sc : ChananDropScenario) : List (String × String) :=
  let hitPieceStatus :=
    match Seif92_1_4.evalHitPiece sc with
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

/-- Citation-bearing evaluation of a multi-ingredient `CookedPot` under *Bitul b'Shishim* (SA YD 98–101). -/
def evalCookedPotBitul (pot : CookedPot) : ScopedVerdict :=
  let permV := totalPermittedVol pot.ingredients
  let forbV := totalForbiddenVol pot.ingredients
  match evalCookedPotBitulOutcome pot with
  | .noForbidden =>
    .notApplicable (.custom "Taaruvos") anchorYD98_no_issur.toCitation
  | .belowSixtyFold iss tier =>
    .applies (iss.getD (.custom "Taaruvos")) tier
      ⟨anchorYD98_1_below_60.ref,
       s!"Insufficient volume for 60x bitul: permitted volume {permV} < 60 * forbidden volume {forbV}"⟩
  | .lockedBy iss tier lock =>
    Seif100_101.evalLockVerdict (iss.getD (.custom "Taaruvos")) tier lock
  | .einMevatlin iss =>
    .applies (iss.getD (.custom "Taaruvos")) .derabanan anchorYD99_5_ein_mevatlin.toCitation
  | .bitulOk iss =>
    .notApplicable (iss.getD (.custom "Taaruvos"))
      ⟨anchorYD98_1_bitul_ok.ref,
       s!"Nullified in 60x (Bitul b'Shishim): permitted volume {permV} >= 60 * forbidden volume {forbV}"⟩

/-- Functional entrypoint for multi-ingredient pot *Bitul b'Shishim* (SA YD 98–101). -/
def evalPotBitul
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) : ScopedVerdict :=
  evalCookedPotBitul ⟨pot, intentional, ctx⟩

/-- Evaluate the **hit piece itself** in a YD 92:1–4 drop scenario. -/
def evalChananHitPiece (sc : ChananDropScenario) : ScopedVerdict :=
  Seif92_1_4.evalHitPiece sc

/-- Evaluate the **rest of the pot** in a YD 92:1–4 *Chanan* drop scenario. -/
def evalChananRestOfPot
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : ScopedVerdict :=
  Seif92_1_4.evalRestOfPot sc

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

end HalachaLib.YorehDeah.Taaruvos
