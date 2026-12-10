import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman100

/-!
# `HalachaLib.Text.YorehDeah.Siman100` — Primary-Source Anchor & Citation Adapter (SA YD 100:1)

All human-readable citation cards (`SourceAnchor`, 1 card) and thin `ScopedVerdict` citation
adapters for SA YD 100:1 (*Beryah Lo Batlah*). Strictly separated from
`Spec/YorehDeah/Siman100.lean` and `Proofs/YorehDeah/Siman100.lean` for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman100

open HalachaLib

/-! ## 1. Primary-Source Citation Anchor (`SourceAnchor`, 1 Card) -/

def Seif01.anchorBeryah : SourceAnchor :=
  { id := "SA.YD.100.1.beryah", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 100:1"
    principle := "A whole forbidden creature (Beryah) is never nullified even in 1000x" }

-- Canonical `anchorYD100_*` alias matching `docs/sources/YD_anchors.md`
abbrev anchorYD100_1_beryah := Seif01.anchorBeryah

/-! ## 2. Thin Citation-Bearing `ScopedVerdict` Adapters -/

/-- Verdict emitted when a *Beryah* prevents *Bitul b'Shishim* (SA YD 100:1). -/
def Seif01.evalBeryahLockVerdict (iss : IssurId) (tier : NormTier) : ScopedVerdict :=
  .applies iss tier Seif01.anchorBeryah.toCitation

/-- Standalone citation-bearing evaluation of the *Beryah* lock on positive-volume forbidden items. -/
def Seif01.evalBeryahVerdict (forbItems : List PotIngredient) : ScopedVerdict :=
  match Seif01.evalBeryahOutcome forbItems with
  | .locked iss tier =>
    Seif01.evalBeryahLockVerdict (iss.getD (.custom "Taaruvos")) tier
  | .noBeryah =>
    .notApplicable (.custom "Taaruvos")
      ⟨Seif01.anchorBeryah.ref, "No whole forbidden creature (Beryah) present among forbidden items"⟩

end HalachaLib.YorehDeah.Siman100
