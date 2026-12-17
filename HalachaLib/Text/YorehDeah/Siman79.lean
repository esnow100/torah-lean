import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman79

/-!
# `HalachaLib.Text.YorehDeah.Siman79` — Primary-Source Anchors & Citation Adapters (SA & Rema YD 79:1)

Canonical `SourceAnchor` cards and thin `ScopedVerdict` adapters for non-kosher, *neveilah*, *treifah*,
and human flesh (*Ma'achalos Asuros*, SA & Rema YD 79:1 / Rambam MA 2:3). Strictly separated from
`Spec/YorehDeah/Siman79.lean` and `Proofs/YorehDeah/Siman79.lean` for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman79

open HalachaLib

/-! ## 1. Canonical `SourceAnchor`s (SA & Rema YD 79:1 / Rambam MA 2:3) -/

def Seif01.anchorCookOrBenefit : SourceAnchor :=
  { id := "SA.YD.79.cook_benefit"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 79 / 66 / 87:3"
    principle := "Ma'achalos Asuros and Dam do not forbid cooking or hana'ah" }

def Seif01.anchorNonKosherFlesh : SourceAnchor :=
  { id := "SA.YD.79.1"
    corpus := .shulchanAruch
    division := "YD"
    ref := "Vayikra 11 / SA YD 79:1"
    principle := "Flesh/parts of a non-kosher animal are Assur D'Oraisa to eat" }

def Seif01.anchorNeveilahFlesh : SourceAnchor :=
  { id := "DEVARIM.14.21.neveilah"
    corpus := .chumash
    division := "Devarim"
    ref := "Devarim 14:21 / Rambam MA 4:1"
    principle := "Flesh/parts of a non-kosher-slaughtered kosher animal (neveilah) are Assur D'Oraisa (Lav) to eat (and permitted in hana'ah on their own)" }

def Seif01.anchorTreifahFlesh : SourceAnchor :=
  { id := "SHEMOS.22.30.treifah"
    corpus := .chumash
    division := "Shemos"
    ref := "Shemos 22:30 / Rambam MA 4:6"
    principle := "Flesh/parts of a treifah kosher animal (behemah, chayah, or of) are Assur D'Oraisa (Lav) to eat (and permitted in hana'ah on their own)" }

def Seif01.anchorHumanFlesh : SourceAnchor :=
  { id := "RAMBAM.MA.2.3"
    corpus := .rambam
    division := "Ma'achalos Asuros"
    ref := "Rambam Ma'achalos Asuros 2:3 / Rema YD 79:1"
    principle := "Consuming human flesh is forbidden D'Oraisa (Issur Aseh per Rambam & Rema YD 79:1; non-Torah per Tosafos & Rosh (Rema YD 79:1) — fail-safe D'Oraisa)" }

def Seif01.anchorHumanBloodDelegated : SourceAnchor :=
  { id := "SA.YD.79.1.human_blood"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 79:1 / 66:10"
    principle := "Human blood is governed by YD 66:10 rather than YD 79:1 flesh" }

def Seif01.anchorKosherSpecies : SourceAnchor :=
  { id := "SA.YD.79.kosher"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 79:1"
    principle := "Kosher species meat portion has no baseline Ma'achalos Asuros prohibition" }

abbrev anchorYD79CookOrBenefit : SourceAnchor := Seif01.anchorCookOrBenefit
abbrev anchorYD79NonKosherFlesh : SourceAnchor := Seif01.anchorNonKosherFlesh
abbrev anchorYD79NeveilahFlesh : SourceAnchor := Seif01.anchorNeveilahFlesh
abbrev anchorYD79TreifahFlesh : SourceAnchor := Seif01.anchorTreifahFlesh
abbrev anchorYD79HumanFlesh : SourceAnchor := Seif01.anchorHumanFlesh
abbrev anchorYD79HumanBloodDelegated : SourceAnchor := Seif01.anchorHumanBloodDelegated
abbrev anchorYD79KosherSpecies : SourceAnchor := Seif01.anchorKosherSpecies

/-! ## 2. Citation-Bearing `ScopedVerdict` Adapters -/

/-- Attach canonical citations to a pure `FleshEatingOutcome`. -/
def FleshEatingOutcome.toScopedVerdict : FleshEatingOutcome → ScopedVerdict
  | .nonKosherFlesh tier          => .applies .maachalosAsuros tier anchorYD79NonKosherFlesh.toCitation
  | .neveilahFlesh tier           => .applies .maachalosAsuros tier anchorYD79NeveilahFlesh.toCitation
  | .treifahFlesh tier            => .applies .maachalosAsuros tier anchorYD79TreifahFlesh.toCitation
  | .humanFlesh tier              => .applies .maachalosAsuros tier anchorYD79HumanFlesh.toCitation
  | .humanBloodDelegatedToSiman66 => .notApplicable .maachalosAsuros anchorYD79HumanBloodDelegated.toCitation
  | .kosherSpeciesExcluded        => .notApplicable .maachalosAsuros anchorYD79KosherSpecies.toCitation

/-- Citation-bearing flesh-eating evaluation for SA & Rema YD 79:1 / Devarim 14:21 / Shemos 22:30. -/
def evalFleshEatingVerdict (m : MeatPortion) : ScopedVerdict :=
  (evalFleshEating m).toScopedVerdict

end HalachaLib.YorehDeah.Siman79
