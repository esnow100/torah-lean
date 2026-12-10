import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman101

/-!
# `HalachaLib.Text.YorehDeah.Siman101` — Primary-Source Anchor & Citation Adapter (SA & Rema YD 101:1)

All human-readable citation cards (`SourceAnchor`, 1 card) and thin `ScopedVerdict` citation
adapters for SA & Rema YD 101:1 (*Chatichah Ha'Re'uyah L'Hiskabed / Davar Chashuv*). Strictly
separated from `Spec/YorehDeah/Siman101.lean` and `Proofs/YorehDeah/Siman101.lean` for fast
text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman101

open HalachaLib

/-! ## 1. Primary-Source Citation Anchor (`SourceAnchor`, 1 Card) -/

def Seif01.anchorDavarChashuv : SourceAnchor :=
  { id := "SA.YD.101.1.davar_chashuv", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 101:1"
    principle := "A dignified forbidden piece (Chatichah Ha'Re'uyah L'Hiskabed) is not nullified" }

-- Canonical `anchorYD101_*` alias matching `docs/sources/YD_anchors.md`
abbrev anchorYD101_1_davar_chashuv := Seif01.anchorDavarChashuv

/-! ## 2. Thin Citation-Bearing `ScopedVerdict` Adapters -/

/-- Verdict emitted when a *Davar Chashuv* prevents *Bitul b'Shishim* (SA & Rema YD 101:1). -/
def Seif01.evalDavarChashuvLockVerdict (iss : IssurId) (tier : NormTier) : ScopedVerdict :=
  .applies iss tier Seif01.anchorDavarChashuv.toCitation

/-- Standalone citation-bearing evaluation of the *Davar Chashuv* lock on positive-volume forbidden items. -/
def Seif01.evalDavarChashuvVerdict (forbItems : List PotIngredient) : ScopedVerdict :=
  match Seif01.evalDavarChashuvOutcome forbItems with
  | .locked iss tier =>
    Seif01.evalDavarChashuvLockVerdict (iss.getD (.custom "Taaruvos")) tier
  | .noDavarChashuv =>
    .notApplicable (.custom "Taaruvos")
      ⟨Seif01.anchorDavarChashuv.ref, "No dignified forbidden piece (Davar Chashuv) present among forbidden items"⟩

end HalachaLib.YorehDeah.Siman101
