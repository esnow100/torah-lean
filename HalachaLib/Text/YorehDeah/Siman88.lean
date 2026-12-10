import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman88

/-!
# `HalachaLib.Text.YorehDeah.Siman88` — Display Helpers, Dispute Labels, Primary-Source Anchors & Scope Cards

All human-readable prose, `.pretty` formatters, `TableScenario.toScenarioFacts`, citation cards
(`SourceAnchor`), dispute metadata (`DisputeMeta`), receipt scope boundaries, and the thin
`evalSiman88Verdict` citation adapter for SA & Rema YD 88:1–2 + Shach s.k. 1–8 + Taz.
Strictly separated from `Spec/YorehDeah/Siman88.lean` and `Proofs/YorehDeah/Siman88.lean`
for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman88

open HalachaLib

/-! ## 1. Display Helpers (Rule A Exhaustive) -/

def TableRole.pretty : TableRole → String
  | .eatingTable        => "eating table (shulchan she'ochel alav, SA YD 88:1)"
  | .prepOrStagingTable => "prep / staging table (shulchan she'soder alav ha'tavshil, SA YD 88:1)"

def TableMeatPresence.pretty : TableMeatPresence → String
  | .none            => "none"
  | .kosherLivestock => "kosher livestock meat (basar behemah)"
  | .chayahOrOf      => "kosher wild game or poultry (basar chayah v'of)"
  | .pareveOrFish    => "pareve food or fish (excluded from Basar B'Chalav)"

def TableDairyPresence.pretty : TableDairyPresence → String
  | .none  => "none"
  | .dairy => "dairy / cheese (gevinah / chalav)"

def DinerSetup.pretty : DinerSetup → String
  | .singleDiner                    => "single diner alone at the table (yachid, Ba'er Heitev 88:1)"
  | .twoStrangers                   => "two strangers who do not know each other (achsanai'im, SA YD 88:2)"
  | .twoAcquainted                  => "two acquainted diners (makirim zeh es zeh, SA YD 88:2)"
  | .twoAcquaintedStrictNonSiblings => "two acquainted non-siblings who are strict with each other (makpidin, SA 88:2 vs. Maharshal)"

def TableHeker.pretty : TableHeker → String
  | .none                      => "none (no Heker)"
  | .separateTablecloths       => "separate tablecloths / placemats (kol echad ochel al mapah shelo, SA YD 88:2)"
  | .dedicatedUnusedBread      => "dedicated unused bread loaf placed between diners (pas l'hekera, SA & Rema YD 88:2)"
  | .breadBeingEaten           => "bread loaf being eaten from during the meal (NOT a valid Heker, Rema YD 88:2)"
  | .unusualDrinkingVesselUsed => "unusual drinking vessel not normally on table (e.g., pitcher / individual vessel — not a single shared cup), drunk from during meal (Rema/Shach vs. Bach YD 88:2)"
  | .objectNotNormallyThere    => "distinct object not normally on the table (e.g., unusual menorah/pitcher, Rema & Shach s.k. 7)"
  | .objectNormallyThere       => "object normally present on the table (NOT a valid Heker, Shach s.k. 7 & Taz YD 88:2)"

def SharedConsumables.pretty (sh : SharedConsumables) : String :=
  let items : List String :=
    (if sh.sharedCup then ["shared drinking cup (kli echad)"] else []) ++
    (if sh.sharedBread then ["shared bread loaf (pas echad)"] else []) ++
    (if sh.sharedSaltDish then ["shared salt dish (kli shel melach)"] else [])
  if items.isEmpty then "none (separate cup, bread, and salt)"
  else String.intercalate ", " items

/-- Render a `TableScenario` into deterministic `PsakReceipt.scenarioFacts`.
Omits `Diner Setup` and `Table Heker` on a prep/staging table (`prepOrStagingTable`),
and omits `Table Heker` when there is no meat-dairy conflict on the table. -/
def TableScenario.toScenarioFacts (sc : TableScenario) : List (String × String) :=
  let base :=
    [ ("Table Role", sc.role.pretty)
    , ("Meat on Table", sc.meat.pretty)
    , ("Dairy on Table", sc.dairy.pretty) ]
  let eatingRows :=
    match sc.role with
    | .prepOrStagingTable => []
    | .eatingTable =>
      if !Seif01.hasMeatDairyConflict sc.meat sc.dairy then
        [ ("Diner Setup", sc.diners.pretty) ]
      else
        [ ("Diner Setup", sc.diners.pretty)
        , ("Table Heker", sc.heker.pretty) ]
  base ++ eatingRows ++ [ ("Shared Consumables (YD 88:2)", sc.shared.pretty) ]

/-! ## 2. Active *Machlokes* Display Metadata (`DisputeMeta`, 3 Axes) -/

def disputeSingleDinerHeker : DisputeMeta :=
  { id           := "YD88:1.singleDinerHeker"
    title        := "Single Diner Alone at Table With a Valid Heker (Yachid B'Heker)"
    source       := "Chochmas Adam (Klal 40:11) vs. Ba'er Heitev (88:2 s.k. 1) & Aruch HaShulchan (88:8)"
    trueLabel    := "Valid Heker permits even a single diner alone at the table"
    trueAnchors  := ["Chochmas Adam (Klal 40:11)"]
    falseLabel   := "Heker does NOT help a lone diner (no second person to remind them)"
    falseAnchors := ["Ba'er Heitev (88:2 s.k. 1 / Beis Hillel)", "Aruch HaShulchan (88:8)", "Hafla'ah / Sfas Emes", "Darchei Teshuvah (s.k. 18)", "Kaf HaChaim (s.k. 16)"] }

def disputeStrictNonSiblingsRequireHeker : DisputeMeta :=
  { id           := "YD88:2.strictNonSiblingsRequireHeker"
    title        := "Acquainted Non-Siblings Who Are Strict With Each Other (Makpidin Zeh Al Zeh)"
    source       := "SA YD 88:2, Shach (s.k. 4) & Taz vs. Maharshal"
    trueLabel    := "Heker required even when acquainted non-siblings are strict (makpidin) with each other"
    trueAnchors  := ["Mechaber (SA YD 88:2)", "Rema", "Shach (s.k. 4)", "Taz"]
    falseLabel   := "Permitted without Heker when non-siblings are strict (makpidin) with each other"
    falseAnchors := ["Maharshal (cited in Shach YD 88:2 s.k. 4)"] }

def disputeUnusualDrinkingVesselHeker : DisputeMeta :=
  { id           := "YD88:2.unusualDrinkingVesselHeker"
    title        := "Unusual Drinking Vessel Used During Meal as Table Heker"
    source       := "Rema & Beis Yosef (OC 173 / YD 88:2) & Shach (s.k. 6) vs. Bach"
    trueLabel    := "Valid Heker even while drinking from it (pitcher/individual vessel, not a shared cup)"
    trueAnchors  := ["Rema (YD 88:2)", "Beis Yosef (OC 173)", "Shach (s.k. 6)"]
    falseLabel   := "Not a valid Heker if drunk from during meal (even pitcher/individual vessel, not a shared cup)"
    falseAnchors := ["Bach (cited in Shach YD 88:2 s.k. 6)"] }

/-- Map a `Shita88` bundle to a dispute valuation `String → Bool`. -/
def Shita88.toValuation (s : Shita88) (id : String) : Bool :=
  if id == disputeSingleDinerHeker.id then s.singleDinerHeker.hekerHelps
  else if id == disputeStrictNonSiblingsRequireHeker.id then s.strictNonSiblings.requiresHeker
  else if id == disputeUnusualDrinkingVesselHeker.id then s.unusualDrinkingVessel.isValid
  else false

/-! ## 3. Primary-Source Citation Anchors (`SourceAnchor`, 17 Cards by Se'if) -/

def Seif01.anchorNoConflict : SourceAnchor :=
  { id        := "SA.YD.88.1.no_conflict"
    corpus    := .shulchanAruch
    division  := "YD"
    ref       := "SA YD 88:1"
    principle := "No simultaneous meat (livestock/chayah/of) and dairy presence on the table -> table separation decree does not apply" }

def Seif01.anchorPrepTable : SourceAnchor :=
  { id        := "SA.YD.88.1.prep_table"
    corpus    := .shulchanAruch
    division  := "YD"
    ref       := "SA YD 88:1"
    principle := "On a prep/staging table where dishes are arranged rather than eaten (shulchan she'soder alav ha'tavshil), placing meat and dairy side by side is permitted" }

def Seif01.anchorSingleDiner : SourceAnchor :=
  { id        := "SA.YD.88.1.single_diner"
    corpus    := .shulchanAruch
    division  := "YD"
    ref       := "SA YD 88:1, Ba'er Heitev (88:2 s.k. 1) & Chochmas Adam (40:11)"
    principle := "A single diner eating meat or dairy without a valid Heker may not have the opposite food on the eating table (Assur D'Rabbanan L'Kuli Alma), lest they forget and eat both together" }

def Seif02.anchorSingleDinerHekerStrict : SourceAnchor :=
  { id        := "BAER_HEITEV.YD.88.1.single_diner_heker_strict"
    corpus    := .noseiKeilim
    division  := "YD"
    ref       := "Ba'er Heitev (88:2 s.k. 1), Aruch HaShulchan (88:8), Hafla'ah, Sfas Emes, Darchei Teshuvah (s.k. 18) & Kaf HaChaim (s.k. 16)"
    principle := "A Table Heker does NOT permit a lone diner to have meat and dairy on the same eating table (Assur D'Rabbanan), because no second diner is present to remind them" }

def Seif02.anchorSingleDinerHekerChochmasAdam : SourceAnchor :=
  { id        := "CHOCHMAS_ADAM.YD.88.1.single_diner_heker"
    corpus    := .noseiKeilim
    division  := "YD"
    ref       := "Chochmas Adam (Klal 40:11)"
    principle := "Chochmas Adam permits even a single diner eating alone to have meat and dairy on the same table provided a valid Table Heker separates them" }

def Seif02.anchorStrangers : SourceAnchor :=
  { id        := "SA.YD.88.2.strangers"
    corpus    := .shulchanAruch
    division  := "YD"
    ref       := "SA YD 88:2"
    principle := "Two strangers who do not know each other (achsanai'im) may eat meat and dairy at the same table without a Heker (provided they do not share cup, bread, or salt)" }

def Seif02.anchorAcquaintedRequiresHeker : SourceAnchor :=
  { id        := "SA.YD.88.2.acquainted_requires_heker"
    corpus    := .shulchanAruch
    division  := "YD"
    ref       := "SA YD 88:2"
    principle := "Two acquainted diners (makirim zeh es zeh) eating meat and dairy on the same table require a valid Heker" }

def Seif02.anchorStrictNonSiblingsRequiresHeker : SourceAnchor :=
  { id        := "SA.YD.88.2.strict_non_siblings_requires_heker"
    corpus    := .shulchanAruch
    division  := "YD"
    ref       := "SA YD 88:2, Shach (s.k. 4) & Taz"
    principle := "Acquainted non-siblings strict with each other (makpidin zeh al zeh) still require a valid Heker per SA, Shach (s.k. 4) & Taz" }

def Seif02.anchorStrictNonSiblingsSA : SourceAnchor :=
  { id        := "SA.YD.88.2.strict_non_siblings_sa"
    corpus    := .shulchanAruch
    division  := "YD"
    ref       := "SA YD 88:2, Shach (s.k. 4) & Taz"
    principle := "Acquainted diners require a Heker even if they are non-siblings strict with each other (makpidin zeh al zeh) -> Assur D'Rabbanan without a valid Heker" }

def Seif02.anchorStrictNonSiblingsMaharshal : SourceAnchor :=
  { id        := "MAHARSHAL.YD.88.2.strict_non_siblings"
    corpus    := .noseiKeilim
    division  := "YD"
    ref       := "Maharshal (Shach YD 88:2 s.k. 4)"
    principle := "Maharshal permits acquainted non-siblings who are strict with each other (makpidin) to eat meat and dairy at the same table without a Heker" }

def Seif02.anchorHekerValid : SourceAnchor :=
  { id        := "SA.YD.88.2.heker_valid"
    corpus    := .shulchanAruch
    division  := "YD"
    ref       := "SA & Rema YD 88:2"
    principle := "A valid Heker (separate tablecloths, dedicated unused bread, or an object not normally on the table) permits acquainted diners to eat meat and dairy on the same table" }

def Seif02.anchorBreadEatenNotHeker : SourceAnchor :=
  { id        := "REMA.YD.88.2.bread_eaten_not_heker"
    corpus    := .rema
    division  := "YD"
    ref       := "Rema YD 88:2"
    principle := "Bread that diners are eating from during the meal is NOT a valid Heker (since meal bread is normally on the table anyway) -> Assur D'Rabbanan" }

def Seif02.anchorDrinkingVesselHeker : SourceAnchor :=
  { id        := "REMA.YD.88.2.drinking_vessel_heker"
    corpus    := .rema
    division  := "YD"
    ref       := "Rema YD 88:2, Beis Yosef (OC 173) & Shach (s.k. 6)"
    principle := "An unusual drinking vessel not normally placed on the table (e.g., pitcher / individual vessel — not a single shared cup) serves as a valid Heker even if diners drink from it during the meal" }

def Seif02.anchorDrinkingVesselNotHeker : SourceAnchor :=
  { id        := "BACH.YD.88.2.drinking_vessel_not_heker"
    corpus    := .noseiKeilim
    division  := "YD"
    ref       := "Bach (Shach YD 88:2 s.k. 6)"
    principle := "Bach rules that a drinking vessel drunk from during the meal (even an unusual pitcher / individual vessel, not a shared cup) is NOT a valid Heker -> Assur D'Rabbanan" }

def Seif02.anchorUsualObjectNotHeker : SourceAnchor :=
  { id        := "SHACH_TAZ.YD.88.2.usual_object_not_heker"
    corpus    := .noseiKeilim
    division  := "YD"
    ref       := "Shach (s.k. 7) & Taz YD 88:2"
    principle := "An object normally kept on the table (e.g., a standard candelabra/menorah) is NOT a valid Heker -> Assur D'Rabbanan" }

def Seif02.anchorNoHeker : SourceAnchor :=
  { id        := "SA.YD.88.2.no_heker"
    corpus    := .shulchanAruch
    division  := "YD"
    ref       := "SA YD 88:2"
    principle := "Two acquainted diners eating meat and dairy on the same table without a Heker are forbidden D'Rabbanan" }

def Seif02.anchorSharedConsumable : SourceAnchor :=
  { id        := "REMA_SHACH.YD.88.2.shared_consumable"
    corpus    := .rema
    division  := "YD"
    ref       := "Rema & Shach (s.k. 8) YD 88:2"
    principle := "Sharing a drinking cup, bread loaf, or salt dish between meat and dairy diners is Assur D'Rabbanan L'Kuli Alma—even on separate tables and even for two strangers (food residue adheres)" }

/-! ## 4. Scope Cards (TCB Domain Boundaries) & Citation Adapter -/

def siman88CheckedDomains : List String :=
  [ "Meat & Dairy on the Same Table / Table Heker (SA, Rema, Shach & Taz YD 88:1–2)" ]

def siman88UncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav Cooking, Eating & Mar'is Ayin (SA & Rema YD 87:1–11)"
  , "Waiting Times Between Meat & Dairy (SA YD 89)"
  , "Utensil Bliyos & Nat bar Nat (SA YD 95–96, 103)"
  , "Ta'aruvos & Bitul b'Shishim (SA YD 92, 98–101)"
  , "Bishul Akum, Chalav Akum & Tevilas Keilim (SA YD 113–120)" ]

def siman88AssumedMetzius : List String :=
  [ "Meat and dairy foods are otherwise kosher and physically separate (not touching or mixing directly)."
  , "Table role (eating vs. prep/staging), diner relationship, Heker item, and shared consumables reflect verified physical metzius."
  , "No hot steam transfer or direct splashing occurs between the meat and dairy dishes." ]

/-- Exhaustive anchor selector when `evalTableOutcome` returns `.hekerValidPermitted` (Rule A). -/
def anchorForValidHeker : TableHeker → SourceAnchor
  | .unusualDrinkingVesselUsed => Seif02.anchorDrinkingVesselHeker
  | .none | .separateTablecloths | .dedicatedUnusedBread
  | .breadBeingEaten | .objectNotNormallyThere | .objectNormallyThere =>
    Seif02.anchorHekerValid

/-- Exhaustive anchor selector when `evalTableOutcome` returns `.missingOrInvalidHekerForbidden` (Rule A). -/
def anchorForInvalidHeker (diners : DinerSetup) (heker : TableHeker) : SourceAnchor :=
  match heker with
  | .breadBeingEaten           => Seif02.anchorBreadEatenNotHeker
  | .unusualDrinkingVesselUsed => Seif02.anchorDrinkingVesselNotHeker
  | .objectNormallyThere       => Seif02.anchorUsualObjectNotHeker
  | .none | .separateTablecloths | .dedicatedUnusedBread | .objectNotNormallyThere =>
    match diners with
    | .twoAcquaintedStrictNonSiblings => Seif02.anchorStrictNonSiblingsSA
    | .singleDiner | .twoStrangers | .twoAcquainted => Seif02.anchorNoHeker

/-- Citation-bearing evaluation mapping pure `evalTableOutcome` to a `ScopedVerdict`. -/
def evalSiman88Verdict
    [SingleDinerHekerHelpsRule]
    [StrictNonSiblingsRequireHekerRule]
    [UnusualDrinkingVesselValidHekerRule]
    (sc : TableScenario) : ScopedVerdict :=
  match evalTableOutcome sc with
  | .noConflict =>
    .notApplicable .basarBeChalav Seif01.anchorNoConflict.toCitation
  | .prepTablePermitted =>
    .notApplicable .basarBeChalav Seif01.anchorPrepTable.toCitation
  | .sharedConsumableForbidden =>
    .applies .basarBeChalav .derabanan Seif02.anchorSharedConsumable.toCitation
  | .singleDinerForbidden =>
    .applies .basarBeChalav .derabanan Seif01.anchorSingleDiner.toCitation
  | .singleDinerHekerStrictForbidden =>
    .applies .basarBeChalav .derabanan Seif02.anchorSingleDinerHekerStrict.toCitation
  | .singleDinerHekerPermittedChochmasAdam =>
    .notApplicable .basarBeChalav Seif02.anchorSingleDinerHekerChochmasAdam.toCitation
  | .strangersPermitted =>
    .notApplicable .basarBeChalav Seif02.anchorStrangers.toCitation
  | .strictNonSiblingsPermittedMaharshal =>
    .notApplicable .basarBeChalav Seif02.anchorStrictNonSiblingsMaharshal.toCitation
  | .hekerValidPermitted =>
    .notApplicable .basarBeChalav (anchorForValidHeker sc.heker).toCitation
  | .missingOrInvalidHekerForbidden =>
    .applies .basarBeChalav .derabanan (anchorForInvalidHeker sc.diners sc.heker).toCitation

end HalachaLib.YorehDeah.Siman88
