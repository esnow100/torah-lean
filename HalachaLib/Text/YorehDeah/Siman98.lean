import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman98

/-!
# `HalachaLib.Text.YorehDeah.Siman98` — Primary-Source Anchors & Citation Adapters (SA YD 98:1 & 98:9)

All human-readable citation cards (`SourceAnchor`, 4 cards) and thin `ScopedVerdict` citation
adapters for SA YD 98:1 (*Bitul b'Shishim*) and SA YD 98:9 (distinct *issurim* joining *heter*
with *D'Oraisa* / *D'Rabbanan* tier separation). Strictly separated from
`Spec/YorehDeah/Siman98.lean` and `Proofs/YorehDeah/Siman98.lean` for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman98

open HalachaLib

/-! ## 1. Primary-Source Citation Anchors (`SourceAnchor`, 4 Cards) -/

def Seif01.anchorNoIssur : SourceAnchor :=
  { id := "SA.YD.98.no_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 98:1"
    principle := "No forbidden ingredients present in the pot" }

def Seif01.anchorBitulOk : SourceAnchor :=
  { id := "SA.YD.98.1.bitul_ok", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 98:1 & 98:9"
    principle := "Bitul b'Shishim: b'dieved with >= 60x non-same-issur volume for each distinct issur and no non-nullifiable lock -> nullified" }

def Seif01.anchorBelow60 : SourceAnchor :=
  { id := "SA.YD.98.1.below_60", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 98:1 & 98:9"
    principle := "Insufficient volume for 60x bitul against a distinct issur -> pot forbidden at the exact failing issur's tier" }

def Seif09.anchorDistinctIssurim : SourceAnchor :=
  { id := "SA.YD.98.9.distinct_issurim", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 98:1 & 98:9"
    principle := "Distinct issurim join heter to nullify one another in 60x (SA YD 98:9, Shach s.k. 33); nullified D'Oraisa never upgrades a failing D'Rabbanan issur" }

-- Canonical `anchorYD98_*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD98_no_issur          := Seif01.anchorNoIssur
abbrev anchorYD98_1_bitul_ok        := Seif01.anchorBitulOk
abbrev anchorYD98_1_below_60        := Seif01.anchorBelow60
abbrev anchorYD98_9_distinct_issurim := Seif09.anchorDistinctIssurim

/-! ## 2. Thin Citation-Bearing `ScopedVerdict` Adapters -/

/-- Citation-bearing evaluation of a single distinct `IssurId` under SA YD 98:1 & 98:9. -/
def Seif09.evalSingleIssurVerdict (xs : List PotIngredient) (iss : IssurId) : ScopedVerdict :=
  match Seif09.seif_98_9_evalSingleIssur xs iss with
  | .belowSixtyDoraisa i dorV otherV =>
    .applies i .doraisa
      ⟨Seif09.anchorDistinctIssurim.ref,
       s!"Insufficient 60x for D'Oraisa volume ({dorV}) against non-same-issur volume ({otherV})"⟩
  | .belowSixtyDerabanan i issV otherV =>
    .applies i .derabanan
      ⟨Seif09.anchorDistinctIssurim.ref,
       s!"Insufficient 60x for D'Rabbanan/remaining issur volume ({issV}) against non-same-issur volume ({otherV})"⟩
  | .nullified i issV otherV =>
    .notApplicable i
      ⟨Seif09.anchorDistinctIssurim.ref,
       s!"Nullified in 60x: non-same-issur pot volume ({otherV}) >= 60 * issur volume ({issV})"⟩

/-- Citation-bearing evaluation of the SA YD 98:1 & 98:9 per-*issur* 60× rule. -/
def Seif09.evalDistinctIssurimVerdict (ingredients : List PotIngredient) : ScopedVerdict :=
  match Seif09.seif_98_9_distinctIssurim ingredients with
  | .noForbidden =>
    .notApplicable (.custom "Taaruvos") Seif01.anchorNoIssur.toCitation
  | .belowSixtyFold _ strictest =>
    match strictest.tier with
    | .doraisa =>
      .applies strictest.issur .doraisa
        ⟨Seif09.anchorDistinctIssurim.ref,
         s!"Insufficient 60x for D'Oraisa volume ({strictest.forbVol}) against non-same-issur volume ({strictest.otherVol})"⟩
    | .derabanan =>
      .applies strictest.issur .derabanan
        ⟨Seif09.anchorDistinctIssurim.ref,
         s!"Insufficient 60x for D'Rabbanan/remaining issur volume ({strictest.forbVol}) against non-same-issur volume ({strictest.otherVol})"⟩
  | .sixtyFoldMet primaryIss =>
    .notApplicable (primaryIss.getD (.custom "Taaruvos"))
      ⟨Seif01.anchorBitulOk.ref,
       "All distinct active issurim are nullified in 60x (SA YD 98:1 & 98:9)"⟩

/-- Functional entrypoint for standalone SA YD 98:1 & 98:9 per-*issur* 60× evaluation. -/
def evalSiman98Verdict (ingredients : List PotIngredient) : ScopedVerdict :=
  Seif09.evalDistinctIssurimVerdict ingredients

end HalachaLib.YorehDeah.Siman98
