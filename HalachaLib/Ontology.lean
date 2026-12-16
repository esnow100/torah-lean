/-!
# `HalachaLib.Ontology` — Biologically & Halachically Sound Cross-Yoreh-De'ah *Cheftza* Ontology

Reusable physical-object vocabulary shared across Siman 87 (*Basar B'Chalav*),
Siman 66 (*Dam*), Siman 79–81 (*Ma'achalos Asuros*), and Siman 91–103 (*Ta'aruvos* & *Nat bar Nat*):

Key design principles (**Illegal States Made Unrepresentable**):
1. **Species-Typed `MeatPortion`**:
   Biologically impossible combinations such as a *cow egg*, *chicken mammalian fetus*,
   or *fish egg-in-hen* are rejected at **compile time** via species-specific part enums
   (`MammalPart`, `PoultryPart`, `SimpleAnimalPart`, `HumanPart`).
2. **Mammal-Only `MilkSource` (`MammalKind`)**:
   Only mammals produce milk (`behemahTehorah`, `behemahTemeah`, `chayahTehorah`, `human`),
   making *fish milk*, *chicken milk*, and *locust milk* unrepresentable at **compile time**.
3. **Method-Typed `MixtureAction`**:
   `.cook` requires a `CookingMethod` (`fire | smoked | hotSprings`), making
   "cooking cold-uncooked meat" unrepresentable at **compile time**.
-/

namespace HalachaLib

/-- Kosher domesticated livestock species in SA YD 87:2 ("שור שה ועז"). -/
inductive KosherLivestock where
  | shor  -- Cattle / beef
  | seh   -- Sheep / lamb
  | ez    -- Goat
  deriving DecidableEq, Repr

/-- Mammal species categories capable of producing milk (YD 81, 87:2–6).
Excludes poultry, fish, and locusts at compile time so non-mammalian milk
is structurally unrepresentable. -/
inductive MammalKind where
  | behemahTehorah (species : KosherLivestock) -- Kosher domesticated livestock (שור, שה, עז)
  | behemahTemeah                              -- Non-kosher mammal (pig, camel, etc.)
  | chayahTehorah                              -- Kosher wild game (deer, etc.)
  | human                                      -- Human (for *chalav ishah*, YD 81:7 & 87:4)
  deriving DecidableEq, Repr

/-- Anatomical parts applicable to mammals (livestock, wild game, non-kosher mammals). -/
inductive MammalPart where
  | flesh                 -- Standard meat / flesh
  | shalilFetus           -- Fetus found inside slaughtered mother (SA YD 87:7)
  | nonFleshStructural    -- Hide, bones, sinews, placenta, soft horns/hooves (SA YD 87:7)
  | blood                 -- Blood (*dam*, SA YD 66:1 & 87:6)
  deriving DecidableEq, Repr

/-- Anatomical parts applicable to kosher poultry (*of tahor*). -/
inductive PoultryPart where
  | flesh                 -- Poultry flesh (SA YD 87:3)
  | blood                 -- Poultry blood (SA YD 66:1)
  | eggFinished           -- Fully formed egg with white + yolk (SA YD 87:5)
  | eggUnfinishedYolkOnly -- Unfinished yolk-only egg inside hen (SA YD 87:5)
  deriving DecidableEq, Repr

/-- Anatomical parts applicable to kosher fish (*dag tahor*) and locusts (*chagav tahor*). -/
inductive SimpleAnimalPart where
  | flesh                 -- Flesh (SA YD 87:3)
  | blood                 -- Blood (SA YD 66:9)
  deriving DecidableEq, Repr

/-- Anatomical parts applicable to humans (SA YD 66:10, Rema YD 79:1). -/
inductive HumanPart where
  | flesh                 -- Human flesh (Rema YD 79:1)
  | blood                 -- Human blood (SA & Rema YD 66:10)
  deriving DecidableEq, Repr

/-- A concrete, biologically valid animal-derived food item (`Cheftza`).
Every constructor pairs a species category ONLY with its biologically valid anatomical parts,
rejecting nonsense states like cow eggs or chicken fetuses at compile time. -/
inductive MeatPortion where
  | behemahTehorah (species : KosherLivestock) (part : MammalPart)
  | behemahTemeah  (part : MammalPart)
  | chayahTehorah  (part : MammalPart)
  | ofTahor        (part : PoultryPart)
  | dagTahor       (part : SimpleAnimalPart)
  | chagavTahor    (part : SimpleAnimalPart)
  | human          (part : HumanPart)
  deriving DecidableEq, Repr

/-- Accurate human-readable description of a `MeatPortion` for citation receipts
(prevents poultry or wild game from ever being mislabeled as "beef" or "kosher livestock"). -/
def MeatPortion.describe : MeatPortion → String
  | .behemahTehorah .shor .flesh              => "beef (kosher livestock flesh)"
  | .behemahTehorah .seh .flesh               => "lamb/mutton (kosher livestock flesh)"
  | .behemahTehorah .ez .flesh                => "goat meat (kosher livestock flesh)"
  | .behemahTehorah _ .shalilFetus            => "kosher livestock fetus (shalil)"
  | .behemahTehorah _ .nonFleshStructural     => "kosher livestock non-flesh part (bones/hide/sinews)"
  | .behemahTehorah _ .blood                  => "kosher livestock blood"
  | .behemahTemeah .flesh                     => "non-kosher mammal flesh"
  | .behemahTemeah .shalilFetus               => "non-kosher mammal fetus"
  | .behemahTemeah .nonFleshStructural        => "non-kosher mammal non-flesh part"
  | .behemahTemeah .blood                     => "non-kosher mammal blood"
  | .chayahTehorah .flesh                     => "wild game (chayah) flesh"
  | .chayahTehorah .shalilFetus               => "wild game (chayah) fetus"
  | .chayahTehorah .nonFleshStructural        => "wild game (chayah) non-flesh part"
  | .chayahTehorah .blood                     => "wild game (chayah) blood"
  | .ofTahor .flesh                           => "poultry (of) flesh"
  | .ofTahor .blood                           => "poultry (of) blood"
  | .ofTahor .eggFinished                     => "fully formed poultry egg"
  | .ofTahor .eggUnfinishedYolkOnly           => "unfinished yolk-only poultry egg"
  | .dagTahor .flesh                          => "kosher fish flesh"
  | .dagTahor .blood                          => "kosher fish blood"
  | .chagavTahor .flesh                       => "kosher locust flesh"
  | .chagavTahor .blood                       => "kosher locust blood"
  | .human .flesh                             => "human flesh"
  | .human .blood                             => "human blood"

/-- Milk or milk-like liquid substance with explicit mammalian provenance.
Non-mammalian milk (fish/chicken/locust milk) is structurally unrepresentable. -/
inductive MilkSubstance where
  | liveAnimalMilk (source : MammalKind) (isMotherOfMeat : Bool) -- YD 87:2–4
  | deadAnimalMilk (source : MammalKind)                         -- YD 87:6 *chalav meisah*
  | maleAnimalMilk (source : MammalKind)                         -- YD 87:6 *chalav zachar*
  | rawWheyNesiuvai                                              -- YD 87:8 first-drainage whey
  | boiledClearWheyWater                                         -- YD 87:6 & 87:8 clear whey water
  | stomachMilkTzalul                                            -- YD 87:9 liquid stomach milk
  | stomachMilkKarush                                            -- YD 87:9–10 curdled stomach milk (*pirsha*)
  | pareveSubstitute                                             -- Rema YD 87:3 almond/oat/soy milk
  deriving DecidableEq, Repr

/-- Heat / culinary cooking methods ONLY (excludes cold/uncooked!). -/
inductive CookingMethod where
  | fire        -- Standard *derech bishul* by fire (Torah trigger, SA YD 87:1)
  | smoked      -- *Me'ushan* (exempt from Torah lashes, SA YD 87:6)
  | hotSprings  -- *Chamei Teveryah* (exempt from Torah lashes, SA YD 87:6)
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

/-- A concrete two-component meat/liquid food mixture scenario (`Cheftza` + context). -/
structure FoodMixture where
  meat : MeatPortion
  liquid : MilkSubstance
  hasHeker : Bool
  ctx : RulingContext
  deriving DecidableEq, Repr

end HalachaLib
