import HalachaLib.Ontology

/-!
# `HalachaLib.Text.Ontology` — Deterministic Human-Readable Ontology Formatters

Display helpers (`.pretty`) and `FoodMixture.toScenarioFacts` separated from the
pure halachic ontology types in `HalachaLib.Ontology`. All formatters are 100%
Rule A exhaustive (zero catch-all wildcards).
-/

namespace HalachaLib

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

def ShechitaStatus.pretty : ShechitaStatus → String
  | .kosher   => "kosher-slaughtered / healthy"
  | .neveilah => "neveilah (not validly shechted)"
  | .treifah  => "treifah (fatal organic defect)"

def ShechitaStatus.suffix : ShechitaStatus → String
  | .kosher   => ""
  | .neveilah => " [neveilah — not validly shechted]"
  | .treifah  => " [treifah — fatal organic defect]"

def UnlaidEggState.pretty (st : UnlaidEggState) : String :=
  let stage :=
    if !st.hasWhite then "yolk-only (no white)"
    else if st.hasHardShell then "white + yolk + hard shell"
    else "white + yolk (soft/no hard shell)"
  let attach :=
    if st.attachedToGidin then "attached to sinews (me'orah b'gidin)"
    else "detached from sinews (eino me'orah b'gidin)"
  s!"unlaid egg ({stage}; {attach})"

def AnimalPart.pretty : AnimalPart → String
  | .flesh                 => "flesh/meat"
  | .shalilFetus           => "fetus from slaughtered mother (shalil)"
  | .nonFleshStructural    => "non-flesh structural part (bones/hide/sinews/placenta)"
  | .blood                 => "blood (dam)"
  | .eggFinished           => "fully formed egg (white + yolk)"
  | .eggUnfinishedYolkOnly => "unfinished yolk-only egg inside hen"
  | .eggUnlaid st          => st.pretty

def MeatPortion.pretty (m : MeatPortion) : String :=
  s!"{m.part.pretty} of {m.kind.pretty}{m.status.suffix}"

def MilkSubstance.pretty : MilkSubstance → String
  | .liveAnimalMilk src isMom st =>
    let momNote := if isMom then " [mother of the meat]" else ""
    s!"live milk of {src.pretty}{st.suffix}{momNote}"
  | .deadAnimalMilk src st => s!"post-mortem milk (chalav meisah) of {src.pretty}{st.suffix}"
  | .maleAnimalMilk src st => s!"male animal milk (chalav zachar) of {src.pretty}{st.suffix}"
  | .rawWheyNesiuvai       => "raw first-drainage cheese whey (nesiuvai d'chalva)"
  | .boiledClearWheyWater  => "twice-boiled clear whey water"
  | .stomachMilkTzalul     => "clear liquid milk found in slaughtered animal's stomach (tzalul)"
  | .stomachMilkKarush     => "curdled milk found in slaughtered animal's stomach (karush / pirsha)"
  | .pareveSubstitute      => "pareve milk substitute (e.g., almond/oat/soy milk)"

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

def TransferredFlavor.pretty : TransferredFlavor → String
  | .none                         => "none (pareve)"
  | .directResidue k              => s!"direct residue b'ein ({k.pretty})"
  | .fullDegreeFromCharif k       => s!"full-degree flavor via Davar Charif ({k.pretty})"
  | .secondDegreeNatBarNat k      => s!"second-degree Nat bar Nat ({k.pretty})"
  | .lifgamStale k                => s!"stale / impaired Nat Lifgam ({k.pretty})"

def IngredientStatus.pretty : IngredientStatus → String
  | .permitted => "permitted"
  | .forbidden iss .doraisa   => s!"forbidden ({iss.pretty}, D'Oraisa)"
  | .forbidden iss .derabanan => s!"forbidden ({iss.pretty}, D'Rabbanan)"

end HalachaLib
