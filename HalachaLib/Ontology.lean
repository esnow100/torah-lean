/-!
# `HalachaLib.Ontology` — Orthogonal Cross-Yoreh-De'ah *Cheftza* Ontology

Pure physical-object vocabulary shared across Siman 87 (Basar B'Chalav), Siman 66 (Dam),
Simanim 79–81 (Ma'achalos Asuros), Simanim 88–89, and Simanim 91–103 (Ta'aruvos & Nat bar Nat).
Display formatters live in `HalachaLib.Text.Ontology`.
-/

namespace HalachaLib

/-- Kosher domesticated livestock species in SA YD 87:2 ("שור שה ועז"). -/
inductive KosherLivestock where
  | shor | seh | ez
  deriving DecidableEq, Repr

/-- Biological / halachic species category of an animal source. -/
inductive AnimalKind where
  | behemahTehorah (species : KosherLivestock) -- Kosher domesticated livestock
  | behemahTemeah                              -- Non-kosher mammal (pig, camel, etc.)
  | chayahTehorah                              -- Kosher wild game (deer, etc.)
  | ofTahor                                    -- Kosher poultry (chicken, turkey, etc.)
  | dagTahor                                   -- Kosher fish
  | chagavTahor                                -- Kosher locusts
  | human                                      -- Human (*chalav ishah*, YD 87:4)
  deriving DecidableEq, Repr

/-- SA & Rema YD 87:5 *gadarim* for an unlaid egg found inside a slaughtered hen:
`hasWhite` (`חלמון וחלבון`), `hasHardShell` (`קליפה קשה`), `attachedToGidin` (`מעורה בגידין`). -/
structure UnlaidEggState where
  hasWhite        : Bool
  hasHardShell    : Bool
  attachedToGidin : Bool
  deriving DecidableEq, Repr

/-- Anatomical / developmental part of an animal, orthogonal to `AnimalKind`. -/
inductive AnimalPart where
  | flesh                              -- Standard meat / flesh
  | shalilFetus                        -- Fetus found inside slaughtered mother (YD 87:7)
  | nonFleshStructural                 -- Hide, bones, sinews, placenta, soft horns/hooves (YD 87:7)
  | blood                              -- Blood (*dam*, YD 66 & 87:6)
  | eggFinished                        -- Laid / detached fully formed hard-shelled egg (YD 87:5)
  | eggUnfinishedYolkOnly              -- Shorthand for yolk-only unlaid egg inside hen (YD 87:5)
  | eggUnlaid (state : UnlaidEggState) -- Full SA & Nosei Keilim YD 87:5 unlaid-egg *gadarim*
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

/-- Heat / culinary cooking methods ONLY (excludes cold/uncooked). -/
inductive CookingMethod where
  | fire       -- Standard *derech bishul* by fire (Torah trigger, YD 87:1)
  | smoked     -- *Me'ushan* (exempt from Torah lashes, YD 87:6)
  | hotSprings -- *Chamei Teveryah* (exempt from Torah lashes, YD 87:6)
  deriving DecidableEq, Repr

/-- Physical preparation state of a food mixture when eaten or benefited from. -/
inductive MixtureState where
  | cold
  | cooked (method : CookingMethod)
  deriving DecidableEq, Repr

/-- Action evaluated on a food mixture (`.cook` structurally requires a `CookingMethod`). -/
inductive MixtureAction where
  | cook (method : CookingMethod)
  | eat (state : MixtureState)
  | benefit (state : MixtureState)
  deriving DecidableEq, Repr

/-- Proactive question (`lchatchila`) vs. after-the-fact (`bdieved`). -/
inductive RulingContext where
  | lchatchila | bdieved
  deriving DecidableEq, Repr

/-- A concrete two-component meat/liquid food scenario (`Cheftza` + context). -/
structure FoodMixture where
  meat     : MeatPortion
  liquid   : MilkSubstance
  hasHeker : Bool
  ctx      : RulingContext
  deriving DecidableEq, Repr

end HalachaLib
