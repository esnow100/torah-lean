import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman99

/-!
# `HalachaLib.Text.YorehDeah.Siman99` — Primary-Source Anchors & Citation Adapters (SA YD 99:5)

All human-readable citation cards (`SourceAnchor`, 3 cards) and thin `ScopedVerdict` citation
adapters for SA YD 99:5 (*Ein Mevatlin Issur L'Chatchila* & *ולשאר כל אדם מותר*) and
SA & Rema YD 87:11 / 99 (*Sole Ma'amid*). Strictly separated from `Spec/YorehDeah/Siman99.lean`
and `Proofs/YorehDeah/Siman99.lean` for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman99

open HalachaLib

/-! ## 1. Primary-Source Citation Anchors (`SourceAnchor`, 3 Cards) -/

def Seif05.anchorEinMevatlin : SourceAnchor :=
  { id := "SA.YD.99.5.ein_mevatlin", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 99:5"
    principle := "Ein Mevatlin Issur L'Chatchila: forbidden to deliberately nullify an issur l'chatchila or (by k'nas) for the nullifier/beneficiary after deliberate bitul" }

def Seif05.anchorEinMevatlinOthersPermitted : SourceAnchor :=
  { id := "SA.YD.99.5.others_permitted", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 99:5"
    principle := "After deliberate nullification in 60x, the mixture is permitted to all other people (ולשאר כל אדם מותר)" }

def Seif05.anchorMaamidSole : SourceAnchor :=
  { id := "SA.YD.99.maamid_sole", corpus := .shulchanAruch, division := "YD"
    ref := "SA & Rema YD 87:11 / 99"
    principle := "An intrinsically forbidden sole coagulant (Davar HaMa'amid) is never nullified" }

-- Canonical `anchorYD99_*` aliases matching `docs/sources/YD_anchors.md`
abbrev anchorYD99_5_ein_mevatlin     := Seif05.anchorEinMevatlin
abbrev anchorYD99_5_others_permitted := Seif05.anchorEinMevatlinOthersPermitted
abbrev anchorYD99_maamid_sole        := Seif05.anchorMaamidSole

/-! ## 2. Thin Citation-Bearing `ScopedVerdict` Adapters -/

/-- Citation-bearing evaluation of *Ein Mevatlin Issur L'Chatchila* & *k'nas* scope (SA YD 99:5). -/
def Seif05.evalEinMevatlinVerdict
    (iss : IssurId) (qk : PotQueryKind) : ScopedVerdict :=
  match Seif05.seif_99_5_einMevatlin qk with
  | .permittedAccidental =>
    .notApplicable iss
      ⟨"SA YD 98:1 & 99:5",
       "Accidental / b'shogeg mixture with 60x against each distinct issur is permitted (even l'chatchila to eat)"⟩
  | .forbiddenDeliberateLchatchila =>
    .applies iss .derabanan
      ⟨Seif05.anchorEinMevatlin.ref,
       "Ein Mevatlin Issur L'Chatchila: forbidden to intentionally mix or add heter to nullify an issur"⟩
  | .forbiddenKnasNullifier =>
    .applies iss .derabanan
      ⟨Seif05.anchorEinMevatlin.ref,
       "Deliberate (b'meizid) nullification is forbidden (k'nas) to the nullifier and the beneficiary"⟩
  | .permittedThirdParty =>
    .notApplicable iss Seif05.anchorEinMevatlinOthersPermitted.toCitation

/-- Verdict emitted when an intrinsically forbidden *Sole Ma'amid* prevents *Bitul b'Shishim*. -/
def Seif05.evalSoleMaamidLockVerdict (iss : IssurId) (tier : NormTier) : ScopedVerdict :=
  .applies iss tier Seif05.anchorMaamidSole.toCitation

/-- Standalone citation-bearing evaluation of the *Sole Ma'amid* lock on pot ingredients. -/
def Seif05.evalSoleMaamidVerdict (xs : List PotIngredient) : ScopedVerdict :=
  match Seif05.seif_87_11_soleMaamidInPot xs with
  | .locked iss tier =>
    Seif05.evalSoleMaamidLockVerdict (iss.getD (.custom "Taaruvos")) tier
  | .noSoleMaamid =>
    .notApplicable (.custom "Taaruvos")
      ⟨Seif05.anchorMaamidSole.ref,
       "No positive-volume forbidden sole coagulant (Davar HaMa'amid) present in pot"⟩

end HalachaLib.YorehDeah.Siman99
