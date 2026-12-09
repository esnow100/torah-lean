/-!
# `HalachaLib.Ontology` — Orthogonal Cross-Yoreh-De'ah *Cheftza* Ontology

Reusable physical-object vocabulary shared across Siman 87 (Basar B'Chalav),
Siman 66 (Dam), Siman 79–81 (Ma'achalos Asuros), Siman 88–89 (Table Heker &
Waiting), and Siman 91–99 (Ta'aruvos & Bitul):

Key design upgrades over flat per-Siman enums:
1. **Orthogonal `AnimalKind` × `AnimalPart`** (`MeatPortion`):
   Allows expressing *blood of chicken* vs. *blood of fish* (YD 66:9) or
   *fetus of kosher cow* vs. *fetus of non-kosher animal* without enum explosion.
2. **Illegal States Made Unrepresentable (`CookingMethod`, `MixtureState`, `MixtureAction`)**:
   `.cook` requires a `CookingMethod` (`fire | smoked | hotSprings`), making
   nonsense states like "cooking cold-uncooked meat" rejected at compile time.
-/

namespace HalachaLib

/-- Kosher domesticated livestock species in SA YD 87:2 ("שור שה ועז"). -/
inductive KosherLivestock where
  | shor  -- Cattle / beef
  | seh   -- Sheep / lamb
  | ez    -- Goat
  deriving DecidableEq, Repr

/-- Biological / halachic species category of an animal source. -/
inductive AnimalKind where
  | behemahTehorah (species : KosherLivestock) -- Kosher domesticated livestock
  | behemahTemeah                              -- Non-kosher mammal (pig, camel, etc.)
  | chayahTehorah                              -- Kosher wild game (deer, etc.)
  | ofTahor                                    -- Kosher poultry (chicken, turkey, etc.)
  | dagTahor                                   -- Kosher fish
  | chagavTahor                                -- Kosher locusts
  | human                                      -- Human (for *chalav ishah*, YD 87:4)
  deriving DecidableEq, Repr

/-- Anatomical / developmental part of an animal, orthogonal to `AnimalKind`. -/
inductive AnimalPart where
  | flesh                 -- Standard meat / flesh
  | shalilFetus           -- Fetus found inside slaughtered mother (YD 87:7)
  | nonFleshStructural    -- Hide, bones, sinews, placenta, soft horns/hooves (YD 87:7)
  | blood                 -- Blood (*dam*, YD 66 & 87:6)
  | eggFinished           -- Fully formed egg with white + yolk (YD 87:5)
  | eggUnfinishedYolkOnly -- Unfinished yolk-only egg inside hen (YD 87:5)
  deriving DecidableEq, Repr

/-- A concrete meat / animal-derived food item (`Cheftza`). -/
structure MeatPortion where
  kind : AnimalKind
  part : AnimalPart
  deriving DecidableEq, Repr

/-- Milk or milk-like liquid substance with explicit provenance. -/
inductive MilkSubstance where
  | liveAnimalMilk (source : AnimalKind) (isMotherOfMeat : Bool) -- YD 87:2–4
  | deadAnimalMilk (source : AnimalKind)                         -- YD 87:6 *chalav meisah*
  | maleAnimalMilk (source : AnimalKind)                         -- YD 87:6 *chalav zachar*
  | rawWheyNesiuvai                                              -- YD 87:8 first-drainage whey
  | boiledClearWheyWater                                         -- YD 87:6 & 87:8 clear whey water
  | stomachMilkTzalul                                            -- YD 87:9 liquid stomach milk
  | stomachMilkKarush                                            -- YD 87:9–10 curdled stomach milk (*pirsha*)
  | pareveSubstitute                                             -- Rema YD 87:3 almond/oat/soy milk
  deriving DecidableEq, Repr

/-- Heat / culinary cooking methods ONLY (excludes cold/uncooked!). -/
inductive CookingMethod where
  | fire        -- Standard *derech bishul* by fire (Torah trigger, YD 87:1)
  | smoked      -- *Me'ushan* (exempt from Torah lashes, YD 87:6)
  | hotSprings  -- *Chamei Teveryah* (exempt from Torah lashes, YD 87:6)
  deriving DecidableEq, Repr

/-- Physical preparation state of a food mixture when eaten or benefited from. -/
inductive MixtureState where
  | cold
  | cooked (method : CookingMethod)
  deriving DecidableEq, Repr

/-- Action evaluated on a food mixture.
Notice that `.cook` carries a `CookingMethod` directly, making
"cooking cold-uncooked meat" structurally impossible to construct! -/
inductive MixtureAction where
  | cook (method : CookingMethod)
  | eat (state : MixtureState)
  | benefit (state : MixtureState)
  deriving DecidableEq, Repr

/-- Proactive question (`lchatchila`) vs. after-the-fact (`bdieved`). -/
inductive RulingContext where
  | lchatchila
  | bdieved
  deriving DecidableEq, Repr

/-- A concrete two-component meat/liquid food scenario (`Cheftza` + context). -/
structure FoodMixture where
  meat : MeatPortion
  liquid : MilkSubstance
  hasHeker : Bool
  ctx : RulingContext
  deriving DecidableEq, Repr

/-! ### Deterministic Human-Readable Ontology Formatters (Exhaustive, Zero Wildcards) -/

def KosherLivestock.pretty : KosherLivestock → String
  | .shor => "cattle/beef (shor)"
  | .seh  => "sheep/lamb (seh)"
  | .ez   => "goat (ez)"

def AnimalKind.pretty : AnimalKind → String
  | .behemahTehorah s => s!"kosher domesticated livestock — {s.pretty}"
  | .behemahTemeah    => "non-kosher mammal (behemah temeah)"
  | .chayahTehorah    => "kosher wild game (chayah tehorah)"
  | .ofTahor          => "kosher poultry (of tahor)"
  | .dagTahor         => "kosher fish (dag tahor)"
  | .chagavTahor      => "kosher locust (chagav tahor)"
  | .human            => "human"

def AnimalPart.pretty : AnimalPart → String
  | .flesh                 => "flesh/meat"
  | .shalilFetus           => "fetus from slaughtered mother (shalil)"
  | .nonFleshStructural    => "non-flesh structural part (bones/hide/sinews/placenta)"
  | .blood                 => "blood (dam)"
  | .eggFinished           => "fully formed egg (white + yolk)"
  | .eggUnfinishedYolkOnly => "unfinished yolk-only egg inside hen"

def MeatPortion.pretty (m : MeatPortion) : String :=
  s!"{m.part.pretty} of {m.kind.pretty}"

def MilkSubstance.pretty : MilkSubstance → String
  | .liveAnimalMilk src isMom =>
    let momNote := if isMom then " [mother of the meat]" else ""
    s!"live milk of {src.pretty}{momNote}"
  | .deadAnimalMilk src   => s!"post-mortem milk (chalav meisah) of {src.pretty}"
  | .maleAnimalMilk src   => s!"male animal milk (chalav zachar) of {src.pretty}"
  | .rawWheyNesiuvai      => "raw first-drainage cheese whey (nesiuvai d'chalva)"
  | .boiledClearWheyWater => "twice-boiled clear whey water"
  | .stomachMilkTzalul    => "clear liquid milk found in slaughtered animal's stomach (tzalul)"
  | .stomachMilkKarush    => "curdled milk found in slaughtered animal's stomach (karush / pirsha)"
  | .pareveSubstitute     => "pareve milk substitute (e.g., almond/oat/soy milk)"

def CookingMethod.pretty : CookingMethod → String
  | .fire       => "cooked over fire (derech bishul)"
  | .smoked     => "smoked (me'ushan)"
  | .hotSprings => "cooked in hot springs (Chamei Teveryah)"

def MixtureState.pretty : MixtureState → String
  | .cold     => "cold (uncooked)"
  | .cooked m => m.pretty

def MixtureAction.pretty : MixtureAction → String
  | .cook m    => s!"Cooking ({m.pretty})"
  | .eat st    => s!"Eating ({st.pretty})"
  | .benefit st => s!"Deriving benefit / Hana'ah ({st.pretty})"

def RulingContext.pretty : RulingContext → String
  | .lchatchila => "L'Chatchila (proactive)"
  | .bdieved    => "B'Dieved (after the fact)"

/-- Render a `FoodMixture` and `MixtureAction` into deterministic `PsakReceipt.scenarioFacts`. -/
def FoodMixture.toScenarioFacts (mix : FoodMixture) (act : MixtureAction) : List (String × String) :=
  [ ("Meat Portion", mix.meat.pretty)
  , ("Liquid / Milk Substance", mix.liquid.pretty)
  , ("Action", act.pretty)
  , ("Context", mix.ctx.pretty)
  , ("Visible Heker Present", if mix.hasHeker then "Yes" else "No") ]

end HalachaLib
