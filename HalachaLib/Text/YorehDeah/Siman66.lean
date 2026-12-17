import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman66

/-!
# `HalachaLib.Text.YorehDeah.Siman66` — Primary-Source Anchors & Citation Adapters (SA & Rema YD 66:1, 9–10)

Canonical `SourceAnchor` cards and thin `ScopedVerdict` adapters for *Hilchos Dam* (SA & Rema YD 66:1, 9–10).
Strictly separated from `Spec/YorehDeah/Siman66.lean` and `Proofs/YorehDeah/Siman66.lean` for fast
text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman66

open HalachaLib

/-! ## 1. Canonical `SourceAnchor`s (SA & Rema YD 66:1, 9, 10) -/

def Seif01.anchorNotBlood : SourceAnchor :=
  { id := "SA.YD.66.not_blood"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 66:1"
    principle := "Non-blood anatomical part is not governed by Hilchos Dam" }

def Seif01.anchorTorahDam : SourceAnchor :=
  { id := "SA.YD.66.1"
    corpus := .shulchanAruch
    division := "YD"
    ref := "Vayikra 17:10 / SA YD 66:1"
    principle := "Blood of beast, wild animal, or bird is Assur D'Oraisa (Kares) to eat" }

def Seif09.anchorFishLocustBlood : SourceAnchor :=
  { id := "SA.YD.66.9"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 66:1 & 66:9"
    principle := "Blood of fish or locusts is excluded from Torah Dam (subject to Mar'is Ayin when collected in a vessel)" }

def Seif10.anchorHumanBlood : SourceAnchor :=
  { id := "SA.YD.66.10"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 66:10"
    principle := "Separated human blood (standalone, e.g. on bread) is Assur D'Rabbanan due to Mar'is Ayin" }

def Seif10.anchorHumanBloodInMixture : SourceAnchor :=
  { id := "REMA.YD.66.10.mixture"
    corpus := .rema
    division := "YD"
    ref := "Rema YD 66:10"
    principle := "Human blood is intrinsically permitted and does not forbid its mixture (אינו אוסר תערובתו)" }

abbrev anchorYD66NotBlood : SourceAnchor := Seif01.anchorNotBlood
abbrev anchorYD66TorahDam : SourceAnchor := Seif01.anchorTorahDam
abbrev anchorYD66FishLocustBlood : SourceAnchor := Seif09.anchorFishLocustBlood
abbrev anchorYD66HumanBlood : SourceAnchor := Seif10.anchorHumanBlood
abbrev anchorYD66HumanBloodInMixture : SourceAnchor := Seif10.anchorHumanBloodInMixture

/-! ## 2. Citation-Bearing `ScopedVerdict` Adapters -/

/-- Attach canonical citations to a pure `BloodEatingOutcome`. -/
def BloodEatingOutcome.toScopedVerdict : BloodEatingOutcome → ScopedVerdict
  | .notBlood                           => .notApplicable .dam anchorYD66NotBlood.toCitation
  | .torahDam tier                      => .applies .dam tier anchorYD66TorahDam.toCitation
  | .fishOrLocustBloodExcluded          => .notApplicable .dam anchorYD66FishLocustBlood.toCitation
  | .humanBloodStandaloneMarisAyin tier => .applies .marisAyin tier anchorYD66HumanBlood.toCitation
  | .humanBloodInMixturePermitted       => .notApplicable .marisAyin anchorYD66HumanBloodInMixture.toCitation

/-- Citation-bearing blood-eating evaluation for SA & Rema YD 66:1, 9–10. -/
def evalBloodEatingVerdict (m : MeatPortion) (isInMixture : Bool := false) : ScopedVerdict :=
  (evalBloodEating m isInMixture).toScopedVerdict

/-- Citation-bearing adapter for SA & Rema YD 66:10 human blood (standalone vs. in a mixture). -/
def evalHumanBloodVerdict (isInMixture : Bool) : ScopedVerdict :=
  (Seif10.seif_66_10_humanBlood isInMixture).toScopedVerdict

/-- Cross-Torah YD 66:9 showcase: Fish blood collected in a dish.
Uses the exact same `applyMarisAyin` primitive from `HalachaLib.Core` as Rema YD 87:3. -/
def evalSiman66FishBloodInDish
    [MarisAyinOnDerabananRule]
    (hasScalesHeker : Bool) : ScopedVerdict :=
  match Seif09.seif_66_9_fishBloodInDish hasScalesHeker with
  | .mutar =>
    .notApplicable .marisAyin
      ⟨"SA YD 66:9", "Visible fish scales serve as a valid Heker resolving Mar'is Ayin for fish blood"⟩
  | .assur tier =>
    .applies .marisAyin tier
      ⟨"SA YD 66:9", "Fish blood collected in a dish without scales is Assur D'Rabbanan due to Mar'is Ayin"⟩

end HalachaLib.YorehDeah.Siman66
