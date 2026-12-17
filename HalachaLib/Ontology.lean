import HalachaLib.Core

/-!
# `HalachaLib.Ontology` — Biologically & Halachically Sound Cross-Yoreh-De'ah *Cheftza* Ontology

Pure physical-object vocabulary shared across all Yoreh De'ah Simanim:
- Species-typed animal/meat/milk/cooking *cheftza* types (YD 66, 79, 81, 87, 88, 89)
- Orthogonal `ShechitaStatus` (`kosher | neveilah | treifah`) on kosher mammal & poultry types (YD 1–60)
- Utensil *bliyos*, flavor-transfer, `UtensilQuery` & `UtensilCookingVols` (YD 93–96, 103, 121–122)
- Multi-ingredient cooked-pot *Ta'aruvos*, `PotQueryKind` & 3-state `StirringState` (YD 92, 98–101)

Key design principles (**Illegal States Made Unrepresentable**):
1. **Species-Typed `MeatPortion`**: Cow eggs, chicken fetuses, and *neveilah* fish/humans are
   rejected at **compile time**.
2. **Mammal-Only `MilkSubstance` (`MammalKind`)**: Non-mammalian milk (fish/chicken/locust milk)
   is rejected at **compile time**.
3. **Method-Typed `MixtureAction`**: `.cook` requires a `CookingMethod` (no "cold cooking").

Display formatters live in `HalachaLib.Text.Ontology`.
-/

namespace HalachaLib

/-- Kosher domesticated livestock species in SA YD 87:2 ("שור שה ועז"). -/
inductive KosherLivestock where
  | shor | seh | ez
  deriving DecidableEq, Repr

/-- Slaughter / vital-integrity status of a kosher-species mammal or bird (YD 1–60: *Hilchos Shechitah* & *Treifos*).
Orthogonal to species and anatomy: applies ONLY to kosher *behemah*, *chayah*, and *of* (fish and locusts
require no *shechitah*, and non-kosher species / humans are not governed by *shechitah*), and is designed
to accept computed outputs from future *Hilchos Shechitah* (YD 1–28) & *Treifos* (YD 29–60) modules. -/
inductive ShechitaStatus where
  | kosher   -- Validly *shechted* (or healthy live animal for milk)
  | neveilah -- Died without valid *shechitah* (YD 1–28; Devarim 14:21)
  | treifah  -- Fatal organic defect (*treifah*, YD 29–60; Shemos 22:30)
  deriving DecidableEq, Repr

/-- Mammal species categories capable of producing milk (YD 81, 87:2–6).
Excludes poultry, fish, and locusts at compile time so non-mammalian milk
is structurally unrepresentable. Kosher mammal species carry an orthogonal
`ShechitaStatus` (default `.kosher`) to model SA YD 81:1 (*chalav treifah*). -/
inductive MammalKind where
  | behemahTehorah (species : KosherLivestock) (status : ShechitaStatus := .kosher) -- Kosher domesticated livestock
  | behemahTemeah                                                                    -- Non-kosher mammal (pig, camel, etc.)
  | chayahTehorah (status : ShechitaStatus := .kosher)                               -- Kosher wild game (deer, etc.)
  | human                                                                            -- Human (*chalav ishah*, YD 81:7 & 87:4)
  deriving DecidableEq, Repr

/-- Anatomical parts applicable to mammals (livestock, wild game, non-kosher mammals). -/
inductive MammalPart where
  | flesh              -- Standard meat / flesh
  | shalilFetus        -- Fetus found inside slaughtered mother (SA YD 87:7)
  | nonFleshStructural -- Hide, bones, sinews, placenta, soft horns/hooves (SA YD 87:7)
  | blood              -- Blood (*dam*, SA YD 66:1 & 87:6)
  deriving DecidableEq, Repr

/-- SA & Rema YD 87:5 *gadarim* for an unlaid egg found inside a slaughtered hen:
`hasWhite` (`חלמון וחלבון`), `hasHardShell` (`קליפה קשה`), `attachedToGidin` (`מעורה בגידין`). -/
structure UnlaidEggState where
  hasWhite        : Bool
  hasHardShell    : Bool
  attachedToGidin : Bool
  deriving DecidableEq, Repr

/-- Anatomical parts applicable to kosher poultry (*of tahor*). -/
inductive PoultryPart where
  | flesh                              -- Poultry flesh (SA YD 87:3)
  | blood                              -- Poultry blood (SA YD 66:1)
  | eggFinished                        -- Laid / detached fully formed hard-shelled egg (SA YD 87:5)
  | eggUnfinishedYolkOnly              -- Shorthand for yolk-only unlaid egg inside hen (SA YD 87:5)
  | eggUnlaid (state : UnlaidEggState) -- Full SA & Nosei Keilim YD 87:5 unlaid-egg *gadarim*
  deriving DecidableEq, Repr

/-- Anatomical parts applicable to kosher fish (*dag tahor*) and locusts (*chagav tahor*). -/
inductive SimpleAnimalPart where
  | flesh -- Flesh (SA YD 87:3)
  | blood -- Blood (SA YD 66:9)
  deriving DecidableEq, Repr

/-- Anatomical parts applicable to humans (SA YD 66:10, Rema YD 79:1). -/
inductive HumanPart where
  | flesh -- Human flesh (Rema YD 79:1 / Rambam MA 2:3)
  | blood -- Human blood (SA & Rema YD 66:10)
  deriving DecidableEq, Repr

/-- A concrete, biologically valid animal-derived food item (`Cheftza`).
Every constructor pairs a species category ONLY with its biologically valid anatomical parts
and (where halachically applicable) its orthogonal `ShechitaStatus` (default `.kosher`),
rejecting nonsense states like cow eggs, chicken fetuses, or *neveilah* fish at compile time. -/
inductive MeatPortion where
  | behemahTehorah (species : KosherLivestock) (part : MammalPart) (status : ShechitaStatus := .kosher)
  | behemahTemeah  (part : MammalPart)
  | chayahTehorah  (part : MammalPart) (status : ShechitaStatus := .kosher)
  | ofTahor        (part : PoultryPart) (status : ShechitaStatus := .kosher)
  | dagTahor       (part : SimpleAnimalPart)
  | chagavTahor    (part : SimpleAnimalPart)
  | human          (part : HumanPart)
  deriving DecidableEq, Repr

/-- Milk or milk-like liquid substance with explicit mammalian provenance.
Non-mammalian milk (fish/chicken/locust milk) is structurally unrepresentable. -/
inductive MilkSubstance where
  | liveAnimalMilk (source : MammalKind) (isMotherOfMeat : Bool) -- YD 87:2–4, 81:1
  | deadAnimalMilk (source : MammalKind)                         -- YD 87:6 *chalav meisah*
  | maleAnimalMilk (source : MammalKind)                         -- YD 87:6 *chalav zachar*
  | rawWheyNesiuvai                                              -- YD 87:8 first-drainage whey
  | boiledClearWheyWater                                         -- YD 87:6 & 87:8 clear whey water
  | stomachMilkTzalul                                            -- YD 87:9 liquid stomach milk
  | stomachMilkKarush                                            -- YD 87:9–10 curdled stomach milk (*pirsha*)
  | pareveSubstitute                                             -- Rema YD 87:3 almond/oat/soy milk
  deriving DecidableEq, Repr

/-- Heat / culinary cooking methods ONLY (excludes cold/uncooked). -/
inductive CookingMethod where
  | fire       -- Standard *derech bishul* by fire (Torah trigger, SA YD 87:1)
  | smoked     -- *Me'ushan* (exempt from Torah lashes, SA YD 87:6)
  | hotSprings -- *Chamei Teveryah* (exempt from Torah lashes, SA YD 87:6)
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

/-- Separates asking *before* cooking in a utensil (`cookLchatchilaInPot`) from
eating food that was *already* cooked in that utensil (`eatAlreadyCookedFood`),
preventing SA YD 103:5 *eino ben yomo* and SA YD 99:5 *l'chatchila* conflation. -/
inductive UtensilQuery where
  | cookLchatchilaInPot
  | eatAlreadyCookedFood (eatWithCompanionCtx : RulingContext)
  deriving DecidableEq, Repr

/-- Exact volume parameters (uniform units) for 60× nullification in utensil cooking
(SA YD 95:1, Rema YD 95:2 / SA YD 96:1, Rema YD 103:5). Defaults represent a small
food portion (`10 < 60 * 1`) that fails 60× unless caller supplies sufficient volume. -/
structure UtensilCookingVols where
  foodVol        : Nat := 10
  residueVol     : Nat := 1
  absorbedPotVol : Nat := 1
  deriving DecidableEq, Repr

/-- Effective flavor state acquired by a pareve food after being cooked hot in a `Utensil`. -/
inductive TransferredFlavor where
  | none                                         -- completely pareve
  | directResidue (kind : FlavorKind)            -- actual *b'ein* residue (NOT Nat bar Nat!)
  | fullDegreeFromCharif (kind : FlavorKind)     -- YD 96: *charif* upgrades transfer to full taste
  | secondDegreeNatBarNat (kind : FlavorKind)    -- YD 95: clean *benYomo* pot → pareve food (*Nat bar Nat*)
  | lifgamStale (kind : FlavorKind)              -- YD 103:5: *Eino Ben Yomo* (*Nat Lifgam*)
  deriving DecidableEq, Repr

/-! ## Shared Multi-Ingredient Cooked-Pot & *Chanan* Ontology (YD 92, 98–101) -/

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
  isBeryah : Bool := false         -- YD 100: whole intact creature (lo batel at ANY volume, incl. 0)
  isDavarChashuv : Bool := false   -- YD 101: dignified piece (*chatichah ha're'uyah l'hiskabed*)
  isSoleMaamid : Bool := false     -- YD 87:11 / 99: sole active coagulant/leavening agent
  deriving DecidableEq, Repr

/-- Separates accidental mixture consumption from deliberate nullification (*Ein Mevatlin*,
SA YD 99:5), including the explicit *ולשאר כל אדם מותר* distinction for third parties. -/
inductive PotQueryKind where
  | eatAccidentalMixture
  | deliberateMixLchatchila
  | eatAfterDeliberateBitul (isNullifierOrBeneficiary : Bool)
  deriving DecidableEq, Repr

/-- A cooked pot containing an arbitrary list of ingredients plus query kind (YD 98–101). -/
structure CookedPot where
  ingredients : List PotIngredient
  queryKind : PotQueryKind := .eatAccidentalMixture
  deriving DecidableEq, Repr

/-- 3-state stirring/covering history for a drop hitting a piece in a pot (SA & Rema YD 92:2–4). -/
inductive StirringState where
  | stirredOrCoveredInitially -- *ניער וכיסה מתחילה*: drop disperses immediately across whole pot (no *Chanan*)
  | stirredLaterOnly          -- *ניער לאחר שהתחמם*: hit piece absorbed drop first, then mixed into rest
  | neverStirredOrCovered     -- *לא ניער כלל* (Rema YD 92:2): hit piece forbidden, rest needs 60× vs drop only
  deriving DecidableEq, Repr

/-- Whether an ingredient is forbidden (`status = .forbidden _ _`). -/
def PotIngredient.isForbidden : PotIngredient → Bool
  | ⟨_, .forbidden _ _, _, _, _, _⟩ => true
  | ⟨_, .permitted, _, _, _, _⟩     => false

/-- Total volume of ALL ingredients in a list (permitted + forbidden). -/
def totalPotVol (xs : List PotIngredient) : Nat :=
  xs.foldl (fun acc x => acc + x.volume) 0

/-- Total volume of all permitted ingredients in a list. -/
def totalPermittedVol (xs : List PotIngredient) : Nat :=
  xs.foldl (fun acc x => if x.isForbidden then acc else acc + x.volume) 0

/-- Total volume of all forbidden ingredients in a list. -/
def totalForbiddenVol (xs : List PotIngredient) : Nat :=
  xs.foldl (fun acc x => if x.isForbidden then acc + x.volume else acc) 0

/-- Total volume of forbidden ingredients belonging to a specific `IssurId` (SA YD 98:9). -/
def totalVolForIssur (xs : List PotIngredient) (iss : IssurId) : Nat :=
  xs.foldl (fun acc x =>
    match x.status with
    | .forbidden i _ => if i == iss then acc + x.volume else acc
    | .permitted     => acc) 0

/-- Total volume of *D'Oraisa*-tier forbidden ingredients belonging to `iss` (SA YD 98:9 tier separation). -/
def doraisaVolForIssur (xs : List PotIngredient) (iss : IssurId) : Nat :=
  xs.foldl (fun acc x =>
    match x.status with
    | .forbidden i .doraisa   => if i == iss then acc + x.volume else acc
    | .forbidden _ .derabanan => acc
    | .permitted              => acc) 0

/-- Distinct `IssurId`s appearing among forbidden ingredients with positive volume (SA YD 98:9). -/
def distinctActiveIssurIds (xs : List PotIngredient) : List IssurId :=
  (xs.filterMap fun x =>
    if x.volume > 0 then
      match x.status with
      | .forbidden iss _ => some iss
      | .permitted       => none
    else none).eraseDups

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

/-- Highest-severity `IssurId` among forbidden ingredients (defaults to `.maachalosAsuros` if none). -/
def primaryForbiddenIssur (xs : List PotIngredient) : IssurId :=
  (primaryForbiddenIssur? xs).getD .maachalosAsuros

end HalachaLib
