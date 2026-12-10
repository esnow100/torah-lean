import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman99

/-!
# `HalachaLib.Text.YorehDeah.Siman99` — Primary-Source Anchors & Citation Adapters (SA YD 99:5)

All human-readable citation cards (`SourceAnchor`, 2 cards) and thin `ScopedVerdict` citation
adapters for SA YD 99:5 (*Ein Mevatlin Issur L'Chatchila*) and SA YD 87:11 / 99 (*Sole Ma'amid*).
Strictly separated from `Spec/YorehDeah/Siman99.lean` and `Proofs/YorehDeah/Siman99.lean`
for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman99

open HalachaLib

/-! ## 1. Primary-Source Citation Anchors (`SourceAnchor`, 2 Cards) -/

def Seif05.anchorEinMevatlin : SourceAnchor :=
  { id := "SA.YD.99.5.ein_mevatlin", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 99:5"
    principle := "Ein Mevatlin Issur L'Chatchila: cannot rely on 60x bitul l'chatchila or after intentional nullification (k'nas)" }

def Seif05.anchorMaamidSole : SourceAnchor :=
  { id := "SA.YD.99.maamid_sole", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:11 / 99"
    principle := "An intrinsically forbidden sole coagulant (Davar HaMa'amid) is never nullified" }

-- Canonical `anchorYD99_*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD99_5_ein_mevatlin := Seif05.anchorEinMevatlin
abbrev anchorYD99_maamid_sole    := Seif05.anchorMaamidSole

/-! ## 2. Thin Citation-Bearing `ScopedVerdict` Adapters -/

/-- Citation-bearing evaluation of *Ein Mevatlin Issur L'Chatchila* (SA YD 99:5). -/
def Seif05.evalEinMevatlinVerdict
    (iss : IssurId) (intentional : Bool) (ctx : RulingContext) : ScopedVerdict :=
  match Seif05.evalEinMevatlinOutcome intentional ctx with
  | .forbiddenEinMevatlin =>
    .applies iss .derabanan Seif05.anchorEinMevatlin.toCitation
  | .permittedBdieved =>
    .notApplicable iss
      ⟨Seif05.anchorEinMevatlin.ref,
       "B'dieved unintentional mixture: Ein Mevatlin Issur L'Chatchila does not bar bitul"⟩

/-- Verdict emitted when an intrinsically forbidden *Sole Ma'amid* prevents *Bitul b'Shishim*. -/
def Seif05.evalSoleMaamidLockVerdict (iss : IssurId) (tier : NormTier) : ScopedVerdict :=
  .applies iss tier Seif05.anchorMaamidSole.toCitation

end HalachaLib.YorehDeah.Siman99
