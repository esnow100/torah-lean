import HalachaLib.Core

/-!
# `HalachaLib.Ontology` — Orthogonal Cross-Yoreh-De'ah *Cheftza* Ontology

Pure physical-object vocabulary shared across all Yoreh De'ah Simanim:
- Animal/meat/milk/cooking *cheftza* types (YD 66, 79, 81, 87, 88, 89)
- Utensil *bliyos* & flavor-transfer types (YD 93–96, 103, 121–122)
- Multi-ingredient cooked-pot *Ta'aruvos* types (YD 98–101)

Display formatters live in `HalachaLib.Text.Ontology`.
-/

namespace HalachaLib

/-- Kosher domesticated livestock species in SA YD 87:2 ("שור שה ועז"). -/
inductive KosherLivestock where
  | shor | seh | ez
  deriving DecidableEq, Repr

/-- Biological / halachic species category of an animal source (pure species; orthogonal to
`AnimalPart` and `ShechitaStatus`). -/
inductive AnimalKind where
  | behemahTehorah (species : KosherLivestock) -- Kosher domesticated livestock (cow, sheep, goat)
  | behemahTemeah                              -- Non-kosher mammal (pig, camel, etc.)
  | chayahTehorah                              -- Kosher wild game (deer, etc.)
  | ofTahor                                    -- Kosher poultry (chicken, turkey, etc.)
  | dagTahor                                   -- Kosher fish
  | chagavTahor                                -- Kosher locusts
  | human                                      -- Human (*chalav ishah*, YD 87:4)
  deriving DecidableEq, Repr

/-- Slaughter / vital-integrity status of an animal (YD 1–60: *Hilchos Shechitah* & *Treifos*).
Orthogonal to biological species (`AnimalKind`): applies uniformly to *behemah*, *chayah*, and *of*,
and is designed to be produced directly by future *Hilchos Shechitah* (YD 1–28) & *Treifos* (YD 29–60)
evaluators rather than duplicating species constructors. -/
inductive ShechitaStatus where
  | kosher   -- Validly *shechted* (or healthy live animal; fish/locusts require no *shechitah*)
  | neveilah -- Died without valid *shechitah* (YD 1–28; Devarim 14:21)
  | treifah  -- Fatal organic defect (*treifah*, YD 29–60; Shemos 22:30)
  deriving DecidableEq, Repr

/-- SA & Rema YD 87:5 *gadarim* for an unlaid egg found inside a slaughtered hen:
`hasWhite` (`חלמון וחלבון`), `hasHardShell` (`קליפה קשה`), `attachedToGidin` (`מעורה בגידין`). -/
structure UnlaidEggState where
  hasWhite        : Bool
  hasHardShell    : Bool
  attachedToGidin : Bool
  deriving DecidableEq, Repr

/-- Anatomical / developmental part of an animal, orthogonal to `AnimalKind` and `ShechitaStatus`. -/
inductive AnimalPart where
  | flesh                              -- Standard meat / flesh
  | shalilFetus                        -- Fetus found inside slaughtered mother (YD 87:7)
  | nonFleshStructural                 -- Hide, bones, sinews, placenta, soft horns/hooves (YD 87:7)
  | blood                              -- Blood (*dam*, YD 66 & 87:6)
  | eggFinished                        -- Laid / detached fully formed hard-shelled egg (YD 87:5)
  | eggUnfinishedYolkOnly              -- Shorthand for yolk-only unlaid egg inside hen (YD 87:5)
  | eggUnlaid (state : UnlaidEggState) -- Full SA & Nosei Keilim YD 87:5 unlaid-egg *gadarim*
  deriving DecidableEq, Repr

/-- A concrete meat / animal-derived food item (`Cheftza`): pure 3-axis product of species,
anatomy, and slaughter/vital status (defaults to `.kosher`). -/
structure MeatPortion where
  kind   : AnimalKind
  part   : AnimalPart
  status : ShechitaStatus := .kosher
  deriving DecidableEq, Repr

/-- Milk or milk-like liquid substance with explicit provenance and orthogonal animal status. -/
inductive MilkSubstance where
  | liveAnimalMilk (source : AnimalKind) (isMotherOfMeat : Bool) (status : ShechitaStatus := .kosher) -- YD 87:2–4, 81:1
  | deadAnimalMilk (source : AnimalKind) (status : ShechitaStatus := .kosher)                         -- YD 87:6 *chalav meisah*
  | maleAnimalMilk (source : AnimalKind) (status : ShechitaStatus := .kosher)                         -- YD 87:6 *chalav zachar*
  | rawWheyNesiuvai                                                                                    -- YD 87:8 first-drainage whey
  | boiledClearWheyWater                                                                               -- YD 87:6 & 87:8 clear whey water
  | stomachMilkTzalul                                                                                  -- YD 87:9 liquid stomach milk
  | stomachMilkKarush                                                                                  -- YD 87:9–10 curdled stomach milk (*pirsha*)
  | pareveSubstitute                                                                                   -- Rema YD 87:3 almond/oat/soy milk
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

/-! ## Shared Utensil *Bliyos* & Flavor Ontology (YD 93–96, 103, 121–122) -/

/-- The halachic flavor category absorbed inside a utensil or carried by a food. -/
inductive FlavorKind where
  | pareve
  | meat
  | dairy
  | nonKosherIssur (issur : IssurId)
  deriving DecidableEq, Repr

/-- Alias matching cross-module vocabulary (`FlavorStatus` = `FlavorKind`). -/
abbrev FlavorStatus := FlavorKind

/-- Whether two `FlavorKind`s conflict as *Basar B'Chalav* (`meat` vs. `dairy`).
Exhaustive over all 16 combinations (zero wildcards). -/
def FlavorKind.conflictsBasarBeChalav : FlavorKind → FlavorKind → Bool
  | .meat, .dairy  => true
  | .dairy, .meat  => true
  | .pareve, .pareve | .pareve, .meat | .pareve, .dairy | .pareve, .nonKosherIssur _ => false
  | .meat, .pareve | .meat, .meat | .meat, .nonKosherIssur _ => false
  | .dairy, .pareve | .dairy, .dairy | .dairy, .nonKosherIssur _ => false
  | .nonKosherIssur _, .pareve | .nonKosherIssur _, .meat
  | .nonKosherIssur _, .dairy | .nonKosherIssur _, .nonKosherIssur _ => false

/-- A cooking utensil (*Kli*) with its absorbed *bliyos* state. -/
structure Utensil where
  absorbed : FlavorKind
  benYomo : Bool                -- used hot within 24 hours (`true`) vs. >24h (`false` = *Eino Ben Yomo*)
  hasActualResidueBein : Bool   -- `true` if visibly dirty (*b'ein*), `false` if clean
  deriving DecidableEq, Repr

/-- Effective flavor state acquired by a pareve food after being cooked hot in a `Utensil`. -/
inductive TransferredFlavor where
  | none                                         -- completely pareve
  | directResidue (kind : FlavorKind)            -- actual *b'ein* residue (NOT Nat bar Nat!)
  | fullDegreeFromCharif (kind : FlavorKind)     -- YD 96: *charif* upgrades transfer to full taste
  | secondDegreeNatBarNat (kind : FlavorKind)    -- YD 95: clean *benYomo* pot → pareve food (*Nat bar Nat*)
  | lifgamStale (kind : FlavorKind)              -- YD 103:5: *Eino Ben Yomo* (*Nat Lifgam*)
  deriving DecidableEq, Repr

/-! ## Shared Multi-Ingredient Cooked-Pot Ontology (YD 98–101) -/

/-- Halachic status of a single ingredient inside a cooked mixture/pot. -/
inductive IngredientStatus where
  | permitted
  | forbidden (issur : IssurId) (tier : NormTier)
  deriving DecidableEq, Repr

/-- One ingredient inside a multi-ingredient cooked pot (YD 98–101). -/
structure PotIngredient where
  name : String
  status : IngredientStatus
  volume : Nat                     -- exact volume in uniform units (e.g. mL)
  isBeryah : Bool := false         -- YD 100: whole intact creature (lo batel)
  isDavarChashuv : Bool := false   -- YD 101: dignified piece (*chatichah ha're'uyah l'hiskabed*)
  isSoleMaamid : Bool := false     -- YD 87:11 / 99: sole active coagulant/leavening agent
  deriving DecidableEq, Repr

/-- A cooked pot containing an arbitrary list of ingredients plus context. -/
structure CookedPot where
  ingredients : List PotIngredient
  intentionalNullification : Bool := false -- YD 99:5: *Ein Mevatlin Issur L'Chatchila*
  ctx : RulingContext := .bdieved
  deriving DecidableEq, Repr

/-- Whether an ingredient is forbidden (`status = .forbidden _ _`). -/
def PotIngredient.isForbidden : PotIngredient → Bool
  | ⟨_, .forbidden _ _, _, _, _, _⟩ => true
  | ⟨_, .permitted, _, _, _, _⟩     => false

/-- Total volume of all permitted ingredients in a list. -/
def totalPermittedVol (xs : List PotIngredient) : Nat :=
  xs.foldl (fun acc x => if x.isForbidden then acc else acc + x.volume) 0

/-- Total volume of all forbidden ingredients in a list. -/
def totalForbiddenVol (xs : List PotIngredient) : Nat :=
  xs.foldl (fun acc x => if x.isForbidden then acc + x.volume else acc) 0

/-- Strictest `NormTier` among all forbidden ingredients (defaults to `.derabanan` if none). -/
def strictestForbiddenTier (xs : List PotIngredient) : NormTier :=
  if xs.any (fun x =>
      match x.status with
      | .forbidden _ .doraisa   => true
      | .forbidden _ .derabanan => false
      | .permitted              => false) then
    .doraisa
  else
    .derabanan

/-- Map an `(IssurId, NormTier)` pair to its canonical fine-grained `ProhibitionSeverity` rung
without ever overclaiming a stronger penalty than warranted. Exhaustive (zero wildcards). -/
def issurSeverityForPot (iss : IssurId) (tier : NormTier) : ProhibitionSeverity :=
  match tier with
  | .derabanan => .derabanan
  | .doraisa =>
    match iss with
    | .dam             => .doraisa .kares
    | .basarBeChalav   => .doraisa .lav
    | .maachalosAsuros => .doraisa .lav
    | .marisAyin       => .doraisa .unspecified
    | .custom _        => .doraisa .unspecified

/-- Highest-severity `IssurId` among forbidden ingredients (`none` if no forbidden items).
`.dam` (*Kares*) ALWAYS beats `.maachalosAsuros` (*Lav*) regardless of list order. -/
def primaryForbiddenIssur? (xs : List PotIngredient) : Option IssurId :=
  (xs.foldl (fun (acc : Option (IssurId × Nat)) x =>
    match x.status with
    | .permitted => acc
    | .forbidden iss tier =>
      let r := (issurSeverityForPot iss tier).rank
      match acc with
      | none => some (iss, r)
      | some (_, bestR) => if r > bestR then some (iss, r) else acc) none).map Prod.fst

end HalachaLib
