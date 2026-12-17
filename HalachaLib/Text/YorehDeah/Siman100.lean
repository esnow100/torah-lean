import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman100

/-!
# `HalachaLib.Text.YorehDeah.Siman100` — Primary-Source Anchor & Citation Adapter (SA YD 100:1 & 100:3)

All human-readable citation cards (`SourceAnchor`, 1 card) and thin `ScopedVerdict` citation
adapters for SA YD 100:1 & 100:3 (*Beryah Lo Batlah*, zero-volume inclusive). Strictly separated
from `Spec/YorehDeah/Siman100.lean` and `Proofs/YorehDeah/Siman100.lean` for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman100

open HalachaLib

/-! ## 1. Primary-Source Citation Anchor (`SourceAnchor`, 1 Card) -/

def Seif01.anchorBeryah : SourceAnchor :=
  { id := "SA.YD.100.1.beryah", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 100:1 & 100:3"
    principle := "A whole forbidden creature (Beryah) is never nullified even in 1000x (regardless of size/volume)" }

-- Canonical `anchorYD100_*` alias matching `docs/sources/YD_anchors.md`
abbrev anchorYD100_1_beryah := Seif01.anchorBeryah

/-! ## 2. Thin Citation-Bearing `ScopedVerdict` Adapters -/

/-- Verdict emitted when a *Beryah* prevents *Bitul b'Shishim* (SA YD 100:1 & 100:3). -/
def Seif01.evalBeryahLockVerdict (iss : IssurId) (tier : NormTier) : ScopedVerdict :=
  .applies iss tier Seif01.anchorBeryah.toCitation

/-- Standalone citation-bearing evaluation of the *Beryah* lock on pot ingredients (at ANY volume). -/
def Seif01.evalBeryahVerdict (xs : List PotIngredient) : ScopedVerdict :=
  match Seif01.seif_100_1_beryah xs with
  | .locked iss tier =>
    Seif01.evalBeryahLockVerdict (iss.getD (.custom "Taaruvos")) tier
  | .noBeryah =>
    .notApplicable (.custom "Taaruvos")
      ⟨Seif01.anchorBeryah.ref, "No whole forbidden creature (Beryah) present in pot"⟩

end HalachaLib.YorehDeah.Siman100
