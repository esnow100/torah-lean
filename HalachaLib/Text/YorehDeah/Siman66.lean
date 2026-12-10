import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman66

/-!
# `HalachaLib.Text.YorehDeah.Siman66` — Primary-Source Anchors & Citation Adapters (SA YD 66:1, 9–10)

Canonical `SourceAnchor` cards and thin `ScopedVerdict` adapters for *Hilchos Dam* (SA YD 66:1, 9–10).
Strictly separated from `Spec/YorehDeah/Siman66.lean` and `Proofs/YorehDeah/Siman66.lean` for fast
text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman66

open HalachaLib

/-! ## 1. Canonical `SourceAnchor`s (SA YD 66:1, 9, 10) -/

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
    ref := "SA YD 66:9"
    principle := "Blood of fish or locusts is excluded from Torah Dam (subject to Mar'is Ayin in a vessel)" }

def Seif10.anchorHumanBlood : SourceAnchor :=
  { id := "SA.YD.66.10"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 66:10"
    principle := "Separated human blood is Assur D'Rabbanan due to Mar'is Ayin" }

abbrev anchorYD66TorahDam : SourceAnchor := Seif01.anchorTorahDam
abbrev anchorYD66FishLocustBlood : SourceAnchor := Seif09.anchorFishLocustBlood
abbrev anchorYD66HumanBlood : SourceAnchor := Seif10.anchorHumanBlood

/-! ## 2. Citation-Bearing `ScopedVerdict` Adapters -/

/-- Attach canonical citations to a pure `BloodEatingOutcome`. -/
def BloodEatingOutcome.toScopedVerdict : BloodEatingOutcome → ScopedVerdict
  | .torahDam tier            => .applies .dam tier anchorYD66TorahDam.toCitation
  | .humanBloodMarisAyin tier => .applies .marisAyin tier anchorYD66HumanBlood.toCitation
  | .fishOrLocustBloodExcluded => .notApplicable .dam anchorYD66FishLocustBlood.toCitation

/-- Citation-bearing blood-eating evaluation for SA YD 66:1, 9–10. -/
def evalBloodEatingVerdict (k : AnimalKind) : ScopedVerdict :=
  (evalBloodEating k).toScopedVerdict

/-- Cross-Torah YD 66:9 showcase: Fish blood collected in a dish.
Uses the exact same `applyMarisAyin` primitive from `HalachaLib.Core` as Rema YD 87:3. -/
def evalSiman66FishBloodInDish
    [MarisAyinOnDerabananRule]
    (hasScalesHeker : Bool) : ScopedVerdict :=
  match Seif09.evalFishBloodInDishRuling hasScalesHeker with
  | .mutar =>
    .notApplicable .marisAyin
      ⟨"SA YD 66:9", "Visible fish scales serve as a valid Heker resolving Mar'is Ayin for fish blood"⟩
  | .assur tier =>
    .applies .marisAyin tier
      ⟨"SA YD 66:9", "Fish blood collected in a dish without scales is Assur D'Rabbanan due to Mar'is Ayin"⟩

end HalachaLib.YorehDeah.Siman66
