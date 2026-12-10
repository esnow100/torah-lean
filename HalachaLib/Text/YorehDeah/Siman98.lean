import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman98

/-!
# `HalachaLib.Text.YorehDeah.Siman98` — Primary-Source Anchors & Citation Adapter (SA YD 98:1)

All human-readable citation cards (`SourceAnchor`, 3 cards) and thin `ScopedVerdict` citation
adapter for SA YD 98:1 (*Bitul b'Shishim*). Strictly separated from `Spec/YorehDeah/Siman98.lean`
and `Proofs/YorehDeah/Siman98.lean` for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman98

open HalachaLib

/-! ## 1. Primary-Source Citation Anchors (`SourceAnchor`, 3 Cards) -/

def Seif01.anchorNoIssur : SourceAnchor :=
  { id := "SA.YD.98.no_issur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 98:1"
    principle := "No forbidden ingredients present in the pot" }

def Seif01.anchorBitulOk : SourceAnchor :=
  { id := "SA.YD.98.1.bitul_ok", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 98:1"
    principle := "Bitul b'Shishim: b'dieved with >= 60x permitted volume and no non-nullifiable lock -> nullified" }

def Seif01.anchorBelow60 : SourceAnchor :=
  { id := "SA.YD.98.1.below_60", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 98:1"
    principle := "Insufficient volume for 60x bitul (totalPermittedVol < 60 * totalForbiddenVol) -> pot forbidden at strictest tier" }

-- Canonical `anchorYD98_*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD98_no_issur   := Seif01.anchorNoIssur
abbrev anchorYD98_1_bitul_ok := Seif01.anchorBitulOk
abbrev anchorYD98_1_below_60 := Seif01.anchorBelow60

/-! ## 2. Thin Citation-Bearing `ScopedVerdict` Adapter -/

/-- Citation-bearing evaluation of the 60× *Bitul b'Shishim* ratio rule (SA YD 98:1). -/
def Seif01.evalBitulRatioVerdict (ingredients : List PotIngredient) : ScopedVerdict :=
  let permV := totalPermittedVol ingredients
  let forbV := totalForbiddenVol ingredients
  match Seif01.evalBitulRatioOutcome ingredients with
  | .noForbidden =>
    .notApplicable (.custom "Taaruvos") Seif01.anchorNoIssur.toCitation
  | .belowSixtyFold iss tier =>
    .applies (iss.getD (.custom "Taaruvos")) tier
      ⟨Seif01.anchorBelow60.ref,
       s!"Insufficient volume for 60x bitul: permitted volume {permV} < 60 * forbidden volume {forbV}"⟩
  | .sixtyFoldMet iss =>
    .notApplicable (iss.getD (.custom "Taaruvos"))
      ⟨Seif01.anchorBitulOk.ref,
       s!"Nullified in 60x (Bitul b'Shishim): permitted volume {permV} >= 60 * forbidden volume {forbV}"⟩

/-- Functional entrypoint for standalone SA YD 98:1 60× ratio evaluation. -/
def evalSiman98Verdict (ingredients : List PotIngredient) : ScopedVerdict :=
  Seif01.evalBitulRatioVerdict ingredients

end HalachaLib.YorehDeah.Siman98
