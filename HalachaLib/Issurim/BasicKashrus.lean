import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Issurim.BasicKashrus` — Baseline *Ma'achalos Asuros* & *Dam*

Independent halachic module checking intrinsic dietary prohibitions that are
orthogonal to *Basar B'Chalav*:
- **Non-kosher mammal flesh (`behemahTemeah`)**: *Assur D'Oraisa* to eat
  (Vayikra 11 / SA YD 79), permitted in cooking and *hana'ah*.
- **Non-kosher mammal milk**: *Assur D'Oraisa* to eat (*ha'yotzei min ha'tamei
  tamei*, Bechoros 5b / SA YD 81:1), permitted in cooking and *hana'ah*.
- **Animal & poultry blood (`dam`)**: *Assur D'Oraisa* (Kares) to eat
  (Vayikra 17:10 / SA YD 66:1), permitted in cooking and *hana'ah*.
  Fish and locust blood (`dagTahor`, `chagavTahor`) are excluded from Torah *dam*
  (SA YD 66:9 — subject only to *Mar'is Ayin* when collected in a dish without scales).

Combining this module with `Siman87` via `combineVerdicts` guarantees that
single-topic exemptions (like SA YD 87:3 excluding pork from *Basar B'Chalav*)
can NEVER cause the system to rule that eating pork or blood in milk is `MUTAR`.
-/

namespace HalachaLib.Issurim

open HalachaLib

/-- Does Torah blood prohibition (*dam*, SA YD 66:1) apply to this `AnimalKind`?
Applies to kosher/non-kosher mammals, wild game, and poultry; NOT fish or locusts. -/
def hasTorahBloodProhibition : AnimalKind → Bool
  | .behemahTehorah _ | .behemahTemeah | .chayahTehorah | .ofTahor => true
  | .dagTahor | .chagavTahor | .human => false

/-- Check baseline *Ma'achalos Asuros* & *Dam* on the `MeatPortion` alone.
Uses exhaustive pattern matching (no wildcard catch-alls on `AnimalKind` or
`AnimalPart`) so adding any new species or part forces explicit review. -/
def evalMeatBasicKashrus (m : MeatPortion) (act : MixtureAction) : ScopedVerdict :=
  match act with
  | .cook _ | .benefit _ =>
    .notApplicable .maachalosAsuros
      ⟨"SA YD 79 / 66 / 87:3", "Ma'achalos Asuros and Dam do not forbid cooking or hana'ah"⟩
  | .eat _ =>
    match m.part with
    | .blood =>
      match m.kind with
      | .behemahTehorah _ | .behemahTemeah | .chayahTehorah | .ofTahor =>
        .applies .dam .doraisa
          ⟨"Vayikra 17:10 / SA YD 66:1", "Blood of beast, wild animal, or bird is Assur D'Oraisa (Kares) to eat"⟩
      | .human =>
        .applies .marisAyin .derabanan
          ⟨"SA YD 66:10", "Separated human blood is Assur D'Rabbanan due to Mar'is Ayin"⟩
      | .dagTahor | .chagavTahor =>
        .notApplicable .dam
          ⟨"SA YD 66:9", "Blood of fish or locusts is excluded from Torah Dam (subject to Mar'is Ayin in a vessel)"⟩
    | .flesh | .shalilFetus | .nonFleshStructural | .eggFinished | .eggUnfinishedYolkOnly =>
      match m.kind with
      | .behemahTemeah =>
        .applies .maachalosAsuros .doraisa
          ⟨"Vayikra 11 / SA YD 79", "Flesh/parts of a non-kosher animal are Assur D'Oraisa to eat"⟩
      | .human =>
        .applies .maachalosAsuros .doraisa
          ⟨"Rambam Ma'achalos Asuros 2:3 / SA YD 79:1", "Consuming human flesh/parts is forbidden (Issur Aseh D'Oraisa per Rambam; D'Rabbanan per Ramban/Rashba — fail-safe Assur)"⟩
      | .behemahTehorah _ | .chayahTehorah | .ofTahor | .dagTahor | .chagavTahor =>
        .notApplicable .maachalosAsuros
          ⟨"SA YD 79", "Kosher species meat portion has no baseline Ma'achalos Asuros prohibition"⟩

/-- Check baseline *Ma'achalos Asuros* on the `MilkSubstance` alone.
Matches exhaustively over every `MilkSubstance` and `AnimalKind`. -/
def evalMilkBasicKashrus (liq : MilkSubstance) (act : MixtureAction) : ScopedVerdict :=
  match act with
  | .cook _ | .benefit _ =>
    .notApplicable .maachalosAsuros
      ⟨"SA YD 81:1 / 87:3", "Non-kosher milk is not forbidden in cooking or hana'ah by Ma'achalos Asuros"⟩
  | .eat _ =>
    match liq with
    | .liveAnimalMilk src _ | .deadAnimalMilk src | .maleAnimalMilk src =>
      match src with
      | .behemahTemeah =>
        .applies .maachalosAsuros .doraisa
          ⟨"Bechoros 5b / SA YD 81:1", "Milk of a non-kosher animal is Assur D'Oraisa to consume"⟩
      | .behemahTehorah _ | .chayahTehorah | .ofTahor | .dagTahor | .chagavTahor =>
        .notApplicable .maachalosAsuros
          ⟨"SA YD 81", "Milk from kosher species has no baseline Ma'achalos Asuros prohibition"⟩
      | .human =>
        .notApplicable .maachalosAsuros
          ⟨"SA YD 81:7", "Expressed human milk has no baseline Ma'achalos Asuros prohibition (subject to YD 87:4 Mar'is Ayin with meat)"⟩
    | .rawWheyNesiuvai | .boiledClearWheyWater | .stomachMilkTzalul
    | .stomachMilkKarush | .pareveSubstitute =>
      .notApplicable .maachalosAsuros
        ⟨"SA YD 81", "Liquid has no baseline Ma'achalos Asuros prohibition"⟩

/-- Evaluate all baseline kashrus *issurim* on a `FoodMixture`. -/
def evalBasicKashrus (mix : FoodMixture) (act : MixtureAction) : List ScopedVerdict :=
  [evalMeatBasicKashrus mix.meat act, evalMilkBasicKashrus mix.liquid act]

/-- Cross-Torah YD 66:9 showcase: Fish blood collected in a dish.
Uses the exact same `applyMarisAyin` primitive from `HalachaLib.Core` as Rema YD 87:3! -/
def evalSiman66FishBloodInDish
    [MarisAyinOnDerabananRule]
    (hasScalesHeker : Bool) : ScopedVerdict :=
  let r := applyMarisAyin .mutar (some (.assur .doraisa)) hasScalesHeker true
  match r with
  | .mutar =>
    .notApplicable .marisAyin
      ⟨"SA YD 66:9", "Visible fish scales serve as a valid Heker resolving Mar'is Ayin for fish blood"⟩
  | .assur tier =>
    .applies .marisAyin tier
      ⟨"SA YD 66:9", "Fish blood collected in a dish without scales is Assur D'Rabbanan due to Mar'is Ayin"⟩

/-! ## Baseline Safety Theorems -/

/-- **Adversarial Safety Invariant:** Eating ANY human anatomical part (flesh,
blood, etc.) NEVER evaluates to `.mutar` under `evalMeatBasicKashrus`. -/
theorem human_flesh_and_blood_never_mutar_to_eat
    (part : AnimalPart) (st : MixtureState) :
    (evalMeatBasicKashrus ⟨.human, part⟩ (.eat st)).floorRuling ≠ .mutar := by
  cases part <;> simp [evalMeatBasicKashrus, ScopedVerdict.floorRuling]

/-- **Adversarial Safety Invariant:** Eating ANY part of a non-kosher animal
(`behemahTemeah`) ALWAYS evaluates to `.assur .doraisa`. -/
theorem behemahTemeah_never_mutar_to_eat
    (part : AnimalPart) (st : MixtureState) :
    (evalMeatBasicKashrus ⟨.behemahTemeah, part⟩ (.eat st)).floorRuling = .assur .doraisa := by
  cases part <;> rfl

/-- **Cross-Torah YD 66:9 Verification:** Fish blood in a dish without scales
is `ASSUR (D'Rabbanan)` (*Mar'is Ayin*), and visible scales resolve it to `MUTAR`. -/
theorem fish_blood_scales_heker_resolves_maris_ayin
    [MarisAyinOnDerabananRule] :
    (evalSiman66FishBloodInDish false).floorRuling = .assur .derabanan ∧
    (evalSiman66FishBloodInDish true).floorRuling = .mutar := by
  simp [evalSiman66FishBloodInDish, applyMarisAyin, ScopedVerdict.floorRuling]

/-! ## Constructive Derivations, Typed `SourceAnchor`s & Fine-Grained *D'Oraisa* Severity -/

def anchorYD79CookOrBenefit : SourceAnchor :=
  { id := "SA.YD.79.cook_benefit"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 79 / 66 / 87:3"
    principle := "Ma'achalos Asuros and Dam do not forbid cooking or hana'ah" }

def anchorYD66TorahDam : SourceAnchor :=
  { id := "SA.YD.66.1"
    corpus := .shulchanAruch
    division := "YD"
    ref := "Vayikra 17:10 / SA YD 66:1"
    principle := "Blood of beast, wild animal, or bird is Assur D'Oraisa (Kares) to eat" }

def anchorYD66HumanBlood : SourceAnchor :=
  { id := "SA.YD.66.10"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 66:10"
    principle := "Separated human blood is Assur D'Rabbanan due to Mar'is Ayin" }

def anchorYD66FishLocustBlood : SourceAnchor :=
  { id := "SA.YD.66.9"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 66:9"
    principle := "Blood of fish or locusts is excluded from Torah Dam (subject to Mar'is Ayin in a vessel)" }

def anchorYD79NonKosherFlesh : SourceAnchor :=
  { id := "SA.YD.79.1"
    corpus := .shulchanAruch
    division := "YD"
    ref := "Vayikra 11 / SA YD 79"
    principle := "Flesh/parts of a non-kosher animal are Assur D'Oraisa to eat" }

def anchorYD79HumanFlesh : SourceAnchor :=
  { id := "RAMBAM.MA.2.3"
    corpus := .rambam
    division := "Ma'achalos Asuros"
    ref := "Rambam Ma'achalos Asuros 2:3 / SA YD 79:1"
    principle := "Consuming human flesh/parts is forbidden (Issur Aseh D'Oraisa per Rambam; D'Rabbanan per Ramban/Rashba — fail-safe Assur)" }

def anchorYD79KosherSpecies : SourceAnchor :=
  { id := "SA.YD.79.kosher"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 79"
    principle := "Kosher species meat portion has no baseline Ma'achalos Asuros prohibition" }

def anchorYD81CookOrBenefit : SourceAnchor :=
  { id := "SA.YD.81.1.cook_benefit"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 81:1 / 87:3"
    principle := "Non-kosher milk is not forbidden in cooking or hana'ah by Ma'achalos Asuros" }

def anchorYD81NonKosherMilk : SourceAnchor :=
  { id := "SA.YD.81.1"
    corpus := .shulchanAruch
    division := "YD"
    ref := "Bechoros 5b / SA YD 81:1"
    principle := "Milk of a non-kosher animal is Assur D'Oraisa to consume" }

def anchorYD81KosherMilk : SourceAnchor :=
  { id := "SA.YD.81.kosher"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 81"
    principle := "Milk from kosher species has no baseline Ma'achalos Asuros prohibition" }

def anchorYD81HumanMilk : SourceAnchor :=
  { id := "SA.YD.81.7"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 81:7"
    principle := "Expressed human milk has no baseline Ma'achalos Asuros prohibition (subject to YD 87:4 Mar'is Ayin with meat)" }

def anchorYD81NonAnimalLiquid : SourceAnchor :=
  { id := "SA.YD.81.other"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 81"
    principle := "Liquid has no baseline Ma'achalos Asuros prohibition" }

/-- Constructive `Type`-valued derivation of baseline *Ma'achalos Asuros* & *Dam*
for a `MeatPortion`. Each constructor binds the exact `ScopedVerdict` to its
primary `SourceAnchor` and fine-grained `ProhibitionSeverity` rung. -/
inductive MeatBasicKashrusDeriv (m : MeatPortion) (act : MixtureAction) : ScopedVerdict → Type where
  | non_eating_action
      (h : match act with | .cook _ | .benefit _ => True | .eat _ => False) :
      MeatBasicKashrusDeriv m act (.notApplicable .maachalosAsuros anchorYD79CookOrBenefit.toCitation)
  | torah_blood_kares
      (st : MixtureState) (h_act : act = .eat st)
      (h_part : m.part = .blood) (h_dam : hasTorahBloodProhibition m.kind = true) :
      MeatBasicKashrusDeriv m act (.applies .dam .doraisa anchorYD66TorahDam.toCitation)
  | human_blood_maris_ayin
      (st : MixtureState) (h_act : act = .eat st)
      (h_part : m.part = .blood) (h_kind : m.kind = .human) :
      MeatBasicKashrusDeriv m act (.applies .marisAyin .derabanan anchorYD66HumanBlood.toCitation)
  | fish_or_locust_blood_excluded
      (st : MixtureState) (h_act : act = .eat st)
      (h_part : m.part = .blood)
      (h_kind : m.kind = .dagTahor ∨ m.kind = .chagavTahor) :
      MeatBasicKashrusDeriv m act (.notApplicable .dam anchorYD66FishLocustBlood.toCitation)
  | non_kosher_mammal_flesh_lav
      (st : MixtureState) (h_act : act = .eat st)
      (h_not_blood : m.part ≠ .blood) (h_kind : m.kind = .behemahTemeah) :
      MeatBasicKashrusDeriv m act (.applies .maachalosAsuros .doraisa anchorYD79NonKosherFlesh.toCitation)
  | human_flesh_issur_aseh
      (st : MixtureState) (h_act : act = .eat st)
      (h_not_blood : m.part ≠ .blood) (h_kind : m.kind = .human) :
      MeatBasicKashrusDeriv m act (.applies .maachalosAsuros .doraisa anchorYD79HumanFlesh.toCitation)
  | kosher_species_permitted
      (st : MixtureState) (h_act : act = .eat st)
      (h_not_blood : m.part ≠ .blood)
      (h_kosher : m.kind ≠ .behemahTemeah ∧ m.kind ≠ .human) :
      MeatBasicKashrusDeriv m act (.notApplicable .maachalosAsuros anchorYD79KosherSpecies.toCitation)

def MeatBasicKashrusDeriv.findings {m : MeatPortion} {act : MixtureAction} {v : ScopedVerdict} :
    MeatBasicKashrusDeriv m act v → List IssurFinding
  | .non_eating_action _               => []
  | .torah_blood_kares _ _ _ _         => [⟨.dam, .doraisa .kares, anchorYD66TorahDam⟩]
  | .human_blood_maris_ayin _ _ _ _    => [⟨.marisAyin, .derabanan, anchorYD66HumanBlood⟩]
  | .fish_or_locust_blood_excluded _ _ _ _ => []
  | .non_kosher_mammal_flesh_lav _ _ _ _ => [⟨.maachalosAsuros, .doraisa .lav, anchorYD79NonKosherFlesh⟩]
  | .human_flesh_issur_aseh _ _ _ _    => [⟨.maachalosAsuros, .doraisa .issurAseh, anchorYD79HumanFlesh⟩]
  | .kosher_species_permitted _ _ _ _  => []

def MeatBasicKashrusDeriv.toDerivationNode {m : MeatPortion} {act : MixtureAction} {v : ScopedVerdict} :
    MeatBasicKashrusDeriv m act v → DerivationNode
  | .non_eating_action _ =>
    .node "BasicKashrus.meat.non_eating_action"
      "Baseline Ma'achalos Asuros & Dam do not apply to cooking or hana'ah -> Not Applicable"
      anchorYD79CookOrBenefit
      [("meat", m.pretty), ("action", act.pretty)] [] []
  | .torah_blood_kares _ _ _ _ =>
    .node "BasicKashrus.meat.torah_blood_kares"
      "Eating blood of mammal/game/poultry -> ASSUR (D'Oraisa — Kares)"
      anchorYD66TorahDam
      [("meat", m.pretty), ("action", act.pretty), ("severity", "D'Oraisa — Kares")] [] []
  | .human_blood_maris_ayin _ _ _ _ =>
    .node "BasicKashrus.meat.human_blood_maris_ayin"
      "Eating separated human blood -> ASSUR (D'Rabbanan — Mar'is Ayin)"
      anchorYD66HumanBlood
      [("meat", m.pretty), ("action", act.pretty)] [] []
  | .fish_or_locust_blood_excluded _ _ _ _ =>
    .node "BasicKashrus.meat.fish_or_locust_blood_excluded"
      "Fish/locust blood is excluded from Torah Dam -> Not Applicable (Torah Dam)"
      anchorYD66FishLocustBlood
      [("meat", m.pretty), ("action", act.pretty)] [] []
  | .non_kosher_mammal_flesh_lav _ _ _ _ =>
    .node "BasicKashrus.meat.non_kosher_mammal_flesh_lav"
      "Eating flesh/parts of a non-kosher mammal -> ASSUR (D'Oraisa — Lav)"
      anchorYD79NonKosherFlesh
      [("meat", m.pretty), ("action", act.pretty), ("severity", "D'Oraisa — Lav (Malkos)")] [] []
  | .human_flesh_issur_aseh _ _ _ _ =>
    .node "BasicKashrus.meat.human_flesh_issur_aseh"
      "Eating human flesh/parts -> ASSUR (D'Oraisa — Issur Aseh per Rambam)"
      anchorYD79HumanFlesh
      [("meat", m.pretty), ("action", act.pretty), ("severity", "D'Oraisa — Issur Aseh")] [] []
  | .kosher_species_permitted _ _ _ _ =>
    .node "BasicKashrus.meat.kosher_species_permitted"
      "Kosher species meat portion has no baseline Ma'achalos Asuros prohibition -> Not Applicable"
      anchorYD79KosherSpecies
      [("meat", m.pretty), ("action", act.pretty)] [] []

/-- Constructive `Type`-valued derivation of baseline *Ma'achalos Asuros* for a `MilkSubstance`. -/
inductive MilkBasicKashrusDeriv (liq : MilkSubstance) (act : MixtureAction) : ScopedVerdict → Type where
  | non_eating_action
      (h : match act with | .cook _ | .benefit _ => True | .eat _ => False) :
      MilkBasicKashrusDeriv liq act (.notApplicable .maachalosAsuros anchorYD81CookOrBenefit.toCitation)
  | non_kosher_animal_milk_lav
      (st : MixtureState) (h_act : act = .eat st)
      (h_src : (∃ b, liq = .liveAnimalMilk .behemahTemeah b) ∨
               liq = .deadAnimalMilk .behemahTemeah ∨
               liq = .maleAnimalMilk .behemahTemeah) :
      MilkBasicKashrusDeriv liq act (.applies .maachalosAsuros .doraisa anchorYD81NonKosherMilk.toCitation)
  | kosher_species_milk_permitted
      (st : MixtureState) (h_act : act = .eat st)
      (src : AnimalKind)
      (h_liq : (∃ b, liq = .liveAnimalMilk src b) ∨ liq = .deadAnimalMilk src ∨ liq = .maleAnimalMilk src)
      (h_kosher : src ≠ .behemahTemeah ∧ src ≠ .human) :
      MilkBasicKashrusDeriv liq act (.notApplicable .maachalosAsuros anchorYD81KosherMilk.toCitation)
  | human_milk_no_baseline_issur
      (st : MixtureState) (h_act : act = .eat st)
      (h_liq : (∃ b, liq = .liveAnimalMilk .human b) ∨ liq = .deadAnimalMilk .human ∨ liq = .maleAnimalMilk .human) :
      MilkBasicKashrusDeriv liq act (.notApplicable .maachalosAsuros anchorYD81HumanMilk.toCitation)
  | non_animal_or_derived_liquid_permitted
      (st : MixtureState) (h_act : act = .eat st)
      (h_liq : liq = .rawWheyNesiuvai ∨ liq = .boiledClearWheyWater ∨
               liq = .stomachMilkTzalul ∨ liq = .stomachMilkKarush ∨ liq = .pareveSubstitute) :
      MilkBasicKashrusDeriv liq act (.notApplicable .maachalosAsuros anchorYD81NonAnimalLiquid.toCitation)

def MilkBasicKashrusDeriv.findings {liq : MilkSubstance} {act : MixtureAction} {v : ScopedVerdict} :
    MilkBasicKashrusDeriv liq act v → List IssurFinding
  | .non_eating_action _                       => []
  | .non_kosher_animal_milk_lav _ _ _          => [⟨.maachalosAsuros, .doraisa .lav, anchorYD81NonKosherMilk⟩]
  | .kosher_species_milk_permitted _ _ _ _ _   => []
  | .human_milk_no_baseline_issur _ _ _        => []
  | .non_animal_or_derived_liquid_permitted _ _ _ => []

def MilkBasicKashrusDeriv.toDerivationNode {liq : MilkSubstance} {act : MixtureAction} {v : ScopedVerdict} :
    MilkBasicKashrusDeriv liq act v → DerivationNode
  | .non_eating_action _ =>
    .node "BasicKashrus.milk.non_eating_action"
      "Baseline Ma'achalos Asuros on milk does not forbid cooking or hana'ah -> Not Applicable"
      anchorYD81CookOrBenefit
      [("liquid", liq.pretty), ("action", act.pretty)] [] []
  | .non_kosher_animal_milk_lav _ _ _ =>
    .node "BasicKashrus.milk.non_kosher_animal_milk_lav"
      "Consuming milk of a non-kosher animal -> ASSUR (D'Oraisa — Lav)"
      anchorYD81NonKosherMilk
      [("liquid", liq.pretty), ("action", act.pretty), ("severity", "D'Oraisa — Lav (Malkos)")] [] []
  | .kosher_species_milk_permitted _ _ _ _ _ =>
    .node "BasicKashrus.milk.kosher_species_milk_permitted"
      "Milk from kosher species has no baseline Ma'achalos Asuros prohibition -> Not Applicable"
      anchorYD81KosherMilk
      [("liquid", liq.pretty), ("action", act.pretty)] [] []
  | .human_milk_no_baseline_issur _ _ _ =>
    .node "BasicKashrus.milk.human_milk_no_baseline_issur"
      "Expressed human milk has no baseline Ma'achalos Asuros prohibition -> Not Applicable (check YD 87:4 Mar'is Ayin separately)"
      anchorYD81HumanMilk
      [("liquid", liq.pretty), ("action", act.pretty)] [] []
  | .non_animal_or_derived_liquid_permitted _ _ _ =>
    .node "BasicKashrus.milk.non_animal_or_derived_liquid_permitted"
      "Liquid has no baseline Ma'achalos Asuros prohibition -> Not Applicable"
      anchorYD81NonAnimalLiquid
      [("liquid", liq.pretty), ("action", act.pretty)] [] []

/-- Exhaustive constructive deriver for `MeatPortion` baseline kashrus (zero wildcards). -/
def deriveMeatBasicKashrus (m : MeatPortion) (act : MixtureAction) :
    Σ v : ScopedVerdict, MeatBasicKashrusDeriv m act v :=
  match act with
  | .cook _ => ⟨_, .non_eating_action trivial⟩
  | .benefit _ => ⟨_, .non_eating_action trivial⟩
  | .eat st =>
    match m with
    | ⟨kind, part⟩ =>
      match part with
      | .blood =>
        match kind with
        | .behemahTehorah _ => ⟨_, .torah_blood_kares st rfl rfl rfl⟩
        | .behemahTemeah    => ⟨_, .torah_blood_kares st rfl rfl rfl⟩
        | .chayahTehorah    => ⟨_, .torah_blood_kares st rfl rfl rfl⟩
        | .ofTahor          => ⟨_, .torah_blood_kares st rfl rfl rfl⟩
        | .human            => ⟨_, .human_blood_maris_ayin st rfl rfl rfl⟩
        | .dagTahor         => ⟨_, .fish_or_locust_blood_excluded st rfl rfl (Or.inl rfl)⟩
        | .chagavTahor      => ⟨_, .fish_or_locust_blood_excluded st rfl rfl (Or.inr rfl)⟩
      | .flesh | .shalilFetus | .nonFleshStructural | .eggFinished | .eggUnfinishedYolkOnly =>
        match kind with
        | .behemahTemeah =>
          ⟨_, .non_kosher_mammal_flesh_lav st rfl (fun h => nomatch h) rfl⟩
        | .human =>
          ⟨_, .human_flesh_issur_aseh st rfl (fun h => nomatch h) rfl⟩
        | .behemahTehorah _ | .chayahTehorah | .ofTahor | .dagTahor | .chagavTahor =>
          ⟨_, .kosher_species_permitted st rfl (fun h => nomatch h)
            (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩

/-- Exhaustive constructive deriver for `MilkSubstance` baseline kashrus (zero wildcards). -/
def deriveMilkBasicKashrus (liq : MilkSubstance) (act : MixtureAction) :
    Σ v : ScopedVerdict, MilkBasicKashrusDeriv liq act v :=
  match act with
  | .cook _ => ⟨_, .non_eating_action trivial⟩
  | .benefit _ => ⟨_, .non_eating_action trivial⟩
  | .eat st =>
    match liq with
    | .liveAnimalMilk src b =>
      match src with
      | .behemahTemeah => ⟨_, .non_kosher_animal_milk_lav st rfl (Or.inl ⟨b, rfl⟩)⟩
      | .human => ⟨_, .human_milk_no_baseline_issur st rfl (Or.inl ⟨b, rfl⟩)⟩
      | .behemahTehorah s =>
        ⟨_, .kosher_species_milk_permitted st rfl (.behemahTehorah s) (Or.inl ⟨b, rfl⟩)
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .chayahTehorah =>
        ⟨_, .kosher_species_milk_permitted st rfl .chayahTehorah (Or.inl ⟨b, rfl⟩)
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .ofTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .ofTahor (Or.inl ⟨b, rfl⟩)
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .dagTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .dagTahor (Or.inl ⟨b, rfl⟩)
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .chagavTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .chagavTahor (Or.inl ⟨b, rfl⟩)
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
    | .deadAnimalMilk src =>
      match src with
      | .behemahTemeah => ⟨_, .non_kosher_animal_milk_lav st rfl (Or.inr (Or.inl rfl))⟩
      | .human => ⟨_, .human_milk_no_baseline_issur st rfl (Or.inr (Or.inl rfl))⟩
      | .behemahTehorah s =>
        ⟨_, .kosher_species_milk_permitted st rfl (.behemahTehorah s) (Or.inr (Or.inl rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .chayahTehorah =>
        ⟨_, .kosher_species_milk_permitted st rfl .chayahTehorah (Or.inr (Or.inl rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .ofTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .ofTahor (Or.inr (Or.inl rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .dagTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .dagTahor (Or.inr (Or.inl rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .chagavTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .chagavTahor (Or.inr (Or.inl rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
    | .maleAnimalMilk src =>
      match src with
      | .behemahTemeah => ⟨_, .non_kosher_animal_milk_lav st rfl (Or.inr (Or.inr rfl))⟩
      | .human => ⟨_, .human_milk_no_baseline_issur st rfl (Or.inr (Or.inr rfl))⟩
      | .behemahTehorah s =>
        ⟨_, .kosher_species_milk_permitted st rfl (.behemahTehorah s) (Or.inr (Or.inr rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .chayahTehorah =>
        ⟨_, .kosher_species_milk_permitted st rfl .chayahTehorah (Or.inr (Or.inr rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .ofTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .ofTahor (Or.inr (Or.inr rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .dagTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .dagTahor (Or.inr (Or.inr rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
      | .chagavTahor =>
        ⟨_, .kosher_species_milk_permitted st rfl .chagavTahor (Or.inr (Or.inr rfl))
          (And.intro (fun h => nomatch h) (fun h => nomatch h))⟩
    | .rawWheyNesiuvai =>
      ⟨_, .non_animal_or_derived_liquid_permitted st rfl (Or.inl rfl)⟩
    | .boiledClearWheyWater =>
      ⟨_, .non_animal_or_derived_liquid_permitted st rfl (Or.inr (Or.inl rfl))⟩
    | .stomachMilkTzalul =>
      ⟨_, .non_animal_or_derived_liquid_permitted st rfl (Or.inr (Or.inr (Or.inl rfl)))⟩
    | .stomachMilkKarush =>
      ⟨_, .non_animal_or_derived_liquid_permitted st rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    | .pareveSubstitute =>
      ⟨_, .non_animal_or_derived_liquid_permitted st rfl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩

/-- Convert a `FoodMixture` baseline kashrus check into proof-carrying `CertifiedStep`s. -/
def deriveBasicKashrusSteps (mix : FoodMixture) (act : MixtureAction) : List CertifiedStep :=
  let dm := deriveMeatBasicKashrus mix.meat act
  let dl := deriveMilkBasicKashrus mix.liquid act
  [ { verdict := dm.1, findings := dm.2.findings, derivation := dm.2.toDerivationNode }
  , { verdict := dl.1, findings := dl.2.findings, derivation := dl.2.toDerivationNode } ]

/-- **Exact Soundness Theorem:** `deriveMeatBasicKashrus` agrees identically with `evalMeatBasicKashrus`. -/
theorem deriveMeatBasicKashrus_eq_eval (m : MeatPortion) (act : MixtureAction) :
    (deriveMeatBasicKashrus m act).1 = evalMeatBasicKashrus m act := by
  rcases m with ⟨kind, part⟩
  cases act with
  | cook _ => rfl
  | benefit _ => rfl
  | eat _ =>
    cases part <;> cases kind <;> rfl

/-- **Exact Soundness Theorem:** `deriveMilkBasicKashrus` agrees identically with `evalMilkBasicKashrus`. -/
theorem deriveMilkBasicKashrus_eq_eval (liq : MilkSubstance) (act : MixtureAction) :
    (deriveMilkBasicKashrus liq act).1 = evalMilkBasicKashrus liq act := by
  cases act with
  | cook _ => rfl
  | benefit _ => rfl
  | eat _ =>
    cases liq with
    | liveAnimalMilk src _ | deadAnimalMilk src | maleAnimalMilk src =>
      cases src <;> rfl
    | rawWheyNesiuvai | boiledClearWheyWater | stomachMilkTzalul
    | stomachMilkKarush | pareveSubstitute => rfl

/-- **Fine-Grained Severity Theorem (*Dam* = *Kares*):** Eating blood of a kosher cow
produces an `IssurFinding` at the `.doraisa .kares` rung (strictly stricter than a *Lav*). -/
theorem deriveMeatBasicKashrus_dam_is_kares (s : KosherLivestock) (st : MixtureState) :
    (deriveMeatBasicKashrus ⟨.behemahTehorah s, .blood⟩ (.eat st)).2.findings =
      [⟨.dam, .doraisa .kares, anchorYD66TorahDam⟩] := rfl

/-- **Fine-Grained Severity Theorem (Human Flesh = *Issur Aseh*):** Eating human flesh
records the Rambam `.doraisa .issurAseh` rung. -/
theorem deriveMeatBasicKashrus_human_is_issurAseh (st : MixtureState) :
    (deriveMeatBasicKashrus ⟨.human, .flesh⟩ (.eat st)).2.findings =
      [⟨.maachalosAsuros, .doraisa .issurAseh, anchorYD79HumanFlesh⟩] := rfl

end HalachaLib.Issurim
