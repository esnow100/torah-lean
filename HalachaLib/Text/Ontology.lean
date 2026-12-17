import HalachaLib.Ontology

/-!
# `HalachaLib.Text.Ontology` — Deterministic Human-Readable Ontology Formatters

Display helpers (`.pretty`, `MeatPortion.describe`) and `FoodMixture.toScenarioFacts`
separated from the pure halachic ontology types in `HalachaLib.Ontology`. All formatters
are 100% Rule A exhaustive (zero catch-all wildcards) and ensure poultry/wild game are
never mislabeled as `"beef"` or `"kosher livestock"` (Audit #11).
-/

namespace HalachaLib

def KosherLivestock.pretty : KosherLivestock → String
  | .shor => "cattle/beef (shor)"
  | .seh  => "sheep/lamb (seh)"
  | .ez   => "goat (ez)"

def ShechitaStatus.pretty : ShechitaStatus → String
  | .kosher   => "kosher-slaughtered / healthy"
  | .neveilah => "neveilah (not validly shechted)"
  | .treifah  => "treifah (fatal organic defect)"

def ShechitaStatus.suffix : ShechitaStatus → String
  | .kosher   => ""
  | .neveilah => " [neveilah — not validly shechted]"
  | .treifah  => " [treifah — fatal organic defect]"

def MammalKind.pretty : MammalKind → String
  | .behemahTehorah s st => s!"kosher domesticated livestock — {s.pretty}{st.suffix}"
  | .behemahTemeah       => "non-kosher mammal (behemah temeah)"
  | .chayahTehorah st    => s!"kosher wild game (chayah tehorah){st.suffix}"
  | .human               => "human"

def UnlaidEggState.pretty (st : UnlaidEggState) : String :=
  let stage :=
    if !st.hasWhite then "yolk-only (no white)"
    else if st.hasHardShell then "white + yolk + hard shell"
    else "white + yolk (soft/no hard shell)"
  let attach :=
    if st.attachedToGidin then "attached to sinews (me'orah b'gidin)"
    else "detached from sinews (eino me'orah b'gidin)"
  s!"unlaid egg ({stage}; {attach})"

def MammalPart.pretty : MammalPart → String
  | .flesh              => "flesh/meat"
  | .shalilFetus        => "fetus from slaughtered mother (shalil)"
  | .nonFleshStructural => "non-flesh structural part (bones/hide/sinews/placenta)"
  | .blood              => "blood (dam)"

def PoultryPart.pretty : PoultryPart → String
  | .flesh                 => "flesh/meat"
  | .blood                 => "blood (dam)"
  | .eggFinished           => "fully formed egg (white + yolk)"
  | .eggUnfinishedYolkOnly => "unfinished yolk-only egg inside hen"
  | .eggUnlaid st          => st.pretty

def SimpleAnimalPart.pretty : SimpleAnimalPart → String
  | .flesh => "flesh/meat"
  | .blood => "blood (dam)"

def HumanPart.pretty : HumanPart → String
  | .flesh => "flesh/meat"
  | .blood => "blood (dam)"

/-- Accurate, species-faithful description of a `MeatPortion` (Audit #11: poultry and
wild game NEVER say `"beef"` or `"kosher livestock"`). -/
def MeatPortion.pretty : MeatPortion → String
  | .behemahTehorah s p st => s!"{p.pretty} of kosher domesticated livestock — {s.pretty}{st.suffix}"
  | .behemahTemeah p       => s!"{p.pretty} of non-kosher mammal (behemah temeah)"
  | .chayahTehorah p st    => s!"{p.pretty} of kosher wild game (chayah tehorah){st.suffix}"
  | .ofTahor p st          => s!"{p.pretty} of kosher poultry (of tahor){st.suffix}"
  | .dagTahor p            => s!"{p.pretty} of kosher fish (dag tahor)"
  | .chagavTahor p         => s!"{p.pretty} of kosher locust (chagav tahor)"
  | .human p               => s!"{p.pretty} of human"

/-- Alias for `MeatPortion.pretty` matching PR #5 naming (`MeatPortion.describe`). -/
abbrev MeatPortion.describe := MeatPortion.pretty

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
  | .cook m     => s!"Cooking ({m.pretty})"
  | .eat st     => s!"Eating ({st.pretty})"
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

/-! ## Utensil & Cooked-Pot Display Helpers (Rule A Exhaustive) -/

def FlavorKind.pretty : FlavorKind → String
  | .pareve             => "pareve"
  | .meat               => "meat (basar)"
  | .dairy              => "dairy (chalav)"
  | .nonKosherIssur iss => s!"non-kosher ({iss.pretty})"

def Utensil.pretty (u : Utensil) : String :=
  let age := if u.benYomo then "Ben Yomo (<=24h)" else "Eino Ben Yomo (>24h)"
  let clean := if u.hasActualResidueBein then "dirty (actual residue b'ein)" else "clean (no residue)"
  s!"{u.absorbed.pretty} utensil [{age}, {clean}]"

def UtensilQuery.pretty : UtensilQuery → String
  | .cookLchatchilaInPot          => "L'Chatchila cooking in utensil"
  | .eatAlreadyCookedFood .lchatchila => "Eating already-cooked food (l'chatchila with companion)"
  | .eatAlreadyCookedFood .bdieved    => "Eating already-cooked food (b'dieved)"

def UtensilCookingVols.pretty (v : UtensilCookingVols) : String :=
  s!"foodVol={v.foodVol}, residueVol={v.residueVol}, absorbedPotVol={v.absorbedPotVol}"

def PotQueryKind.pretty : PotQueryKind → String
  | .eatAccidentalMixture               => "Accidental mixture (b'dieved)"
  | .deliberateMixLchatchila            => "Deliberate mixing l'chatchila (Ein Mevatlin)"
  | .eatAfterDeliberateBitul true       => "Eating after deliberate bitul (nullifier/beneficiary)"
  | .eatAfterDeliberateBitul false      => "Eating after deliberate bitul (third party — l'she'ar kol adam)"

def StirringState.pretty : StirringState → String
  | .stirredOrCoveredInitially => "stirred/covered initially (ni'er v'chisah m'techilah)"
  | .stirredLaterOnly          => "stirred only after heating (ni'er l'achar she'hischamem)"
  | .neverStirredOrCovered     => "never stirred or covered (lo ni'er klal, Rema YD 92:2)"

def NormTier.pretty : NormTier → String
  | .doraisa   => "D'Oraisa"
  | .derabanan => "D'Rabbanan"

def IngredientStatus.pretty : IngredientStatus → String
  | .permitted           => "permitted"
  | .forbidden iss tier  => s!"forbidden ({iss.pretty}, {tier.pretty})"

def PotIngredient.pretty (x : PotIngredient) : String :=
  let flags :=
    (if x.isBeryah then ["Beryah (YD 100)"] else []) ++
    (if x.isDavarChashuv then ["Davar Chashuv (YD 101)"] else []) ++
    (if x.isSoleMaamid then ["Sole Ma'amid (YD 87:11)"] else [])
  let flagStr := if flags.isEmpty then "" else s!" [{String.intercalate ", " flags}]"
  s!"{x.name} ({x.volume} units, {x.status.pretty}){flagStr}"

end HalachaLib
