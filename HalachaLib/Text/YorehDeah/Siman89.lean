import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman89

/-!
# `HalachaLib.Text.YorehDeah.Siman89` — Display Helpers, Dispute Labels, Primary-Source Anchors & Scope Cards

All human-readable prose, `.pretty` formatters, `toScenarioFacts`, citation cards (`SourceAnchor`),
dispute metadata (`DisputeMeta`), receipt scope boundaries, and thin citation adapters for
SA & Rema YD 89:1–4 + Shach + Taz. Strictly separated from `Spec/YorehDeah/Siman89.lean` and
`Proofs/YorehDeah/Siman89.lean` for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman89

open HalachaLib

/-! ## 1. Display Helpers (Rule A Exhaustive) -/

def PriorMeatItem.pretty : PriorMeatItem → String
  | .none                       => "none"
  | .solidMeatLivestockOrChayah => "solid livestock or wild-game meat (basar behemah / chayah)"
  | .solidMeatPoultry           => "solid poultry meat (basar of, SA YD 89:1)"
  | .chewedMeatForInfant        => "chewed meat for an infant without swallowing (ha'lo'es l'tinok, SA YD 89:1)"
  | .meatFat                    => "meat or poultry fat (shuman shel basar, Rema YD 89:3)"
  | .meatDishOrBroth            => "meat dish or broth cooked with meat (tavshil shel basar, SA & Rema YD 89:3)"
  | .pareveCookedInMeatPot      => "pareve food cooked in a meat pot without meat (b'kedeirah shel basar, Rema YD 89:3)"

def PriorDairyItem.pretty : PriorDairyItem → String
  | .none             => "none"
  | .softCheeseOrMilk => "regular milk or soft cheese (gevinah rachah / chalav, SA YD 89:2)"
  | .hardAgedCheese   => "hard aged or wormy cheese (gevinah kashah — ≥ 6 months / wormy, Rema YD 89:2 & Shach/Taz)"
  | .dairyDishTavshil => "dairy dish or broth (tavshil shel gevinah / chalav, SA & Rema YD 89:3)"

def NextMeatTarget.pretty : NextMeatTarget → String
  | .livestockOrChayah => "livestock or wild-game meat (basar behemah / chayah)"
  | .poultry           => "poultry meat (basar of)"

def NextDairyTarget.pretty : NextDairyTarget → String
  | .actualCheeseOrMilk => "actual cheese or milk (gevinah / chalav atzmah)"
  | .dairyTavshil       => "dairy dish / broth (tavshil shel gevinah)"

def KinuachFood.pretty : KinuachFood → String
  | .none                 => "none (no kinuach performed)"
  | .breadOrValidSolid    => "bread or valid cleansing solid (pas / valid kinuach, SA YD 89:2)"
  | .flourDatesOrLeafyVeg => "flour, dates, or leafy vegetables (INVALID for kinuach — kimcha, temari, yarka, SA YD 89:2)"

def HandCleanState.pretty : HandCleanState → String
  | .unwashedUninspected      => "neither inspected nor washed"
  | .inspectedCleanDaytime    => "inspected clean by daytime light (SA YD 89:2)"
  | .inspectedCleanNighttime  => "inspected at night only (INSUFFICIENT — SA YD 89:2 requires washing at night)"
  | .washedWithWater          => "washed with water (netilas yadayim b'mayim, SA YD 89:2 & Shach s.k. 6)"
  | .washedWithNonWaterLiquid => "washed with non-water liquid (INSUFFICIENT — Shach YD 89:2 s.k. 6 requires water)"

def AfterMeatScenario.toScenarioFacts (sc : AfterMeatScenario) : List (String × String) :=
  [ ("Prior Meat Item", sc.priorMeat.pretty)
  , ("Next Dairy Item", sc.nextDairy.pretty)
  , ("Minutes Elapsed", s!"{sc.minutesElapsed} min")
  , ("Cleared & Bentched (Siluk & Birkas HaMazon)", if sc.clearedAndBentched then "yes" else "no")
  , ("Kinuach / Hadachah", s!"kinuach={sc.didKinuach}, hadachah={sc.didHadachah}")
  , ("Meat Between Teeth", s!"remaining={sc.meatBetweenTeethRemaining}, removed={sc.removedMeatFromTeeth}, rinsedAfterRemoval={sc.rinsedAfterRemovingTeethMeat}")
  , ("Hands Washed", if sc.handsWashed then "yes" else "no") ]

def AfterDairyScenario.toScenarioFacts (sc : AfterDairyScenario) : List (String × String) :=
  [ ("Prior Dairy Item", sc.priorDairy.pretty)
  , ("Next Meat Target", sc.nextMeat.pretty)
  , ("Minutes Elapsed", s!"{sc.minutesElapsed} min")
  , ("Cleared & Bentched", if sc.clearedAndBentched then "yes" else "no")
  , ("Hands State", sc.hands.pretty)
  , ("Kinuach Food", sc.kinuach.pretty)
  , ("Hadachah (Water/Wine Rinse)", if sc.hadachahWaterOrWine then "yes" else "no")
  , ("Touched By Hand", if sc.touchedByHand then "yes" else "no")
  , ("Server (Shamash) Only", if sc.isServerShamashOnly then "yes" else "no") ]

def SurfaceOrKnifeQuery.pretty : SurfaceOrKnifeQuery → String
  | .leftoverDairyBreadOnTableBeforeMeat cleared =>
    s!"Leftover bread eaten with cheese on table before meat (cleared={cleared})"
  | .eatOppositeOnUsedTablecloth changed =>
    s!"Eating opposite food on tablecloth used for meat/dairy (changed={changed})"
  | .cutColdOppositeFoodWithUsedKnife stuck =>
    s!"Cutting cold opposite food with meat/dairy knife (stuckInHardGround={stuck})"
  | .cutBreadForDairyWithMeatKnife stuck =>
    s!"Cutting bread for dairy meal with a meat knife (stuckInHardGround={stuck})"

def SurfaceOrKnifeQuery.toScenarioFacts (q : SurfaceOrKnifeQuery) : List (String × String) :=
  [ ("Surface / Knife Query (SA YD 89:4)", q.pretty) ]

/-! ## 2. Active *Machlokes* Display Metadata (`DisputeMeta`, 6 Axes) -/

def disputeWaitSixHours : DisputeMeta :=
  { id           := "YD89:1.waitSixHours"
    title        := "Waiting Six Hours vs. Shorter Waiting Period After Meat"
    source       := "SA YD 89:1, Rambam (MA 9:28), Rif & Rema (v'chein nachon) vs. Rema (minhag pashut 1h) / Tosafos"
    trueLabel    := "Six full hours (360 min) required after meat before dairy"
    trueAnchors  := ["Mechaber (SA YD 89:1)", "Rambam (MA 9:28)", "Rif", "Shach", "Rema (v'chein nachon la'asos)"]
    falseLabel   := "Less than six hours suffices (1 hour + Birkas HaMazon per Rema minhag, or immediate per Tosafos)"
    falseAnchors := ["Rema (minhag pashut — 1 hour + Birkas HaMazon)", "Tosafos & Mordechai (immediate after siluk & bentching)"] }

def disputeOneHourVsTosafos : DisputeMeta :=
  { id           := "YD89:1.oneHourVsTosafos"
    title        := "One-Hour Custom + Birkas HaMazon vs. Immediate After Siluk & Kinuach"
    source       := "Rema YD 89:1 (minhag pashut) vs. Tosafos, Mordechai & Raavyah (Chullin 105a)"
    trueLabel    := "One hour (60 min) plus Birkas HaMazon required after meat"
    trueAnchors  := ["Rema (YD 89:1 — minhag pashut b'medinos eilu)"]
    falseLabel   := "Immediate dairy permitted after siluk, Birkas HaMazon, kinuach, and hadachah"
    falseAnchors := ["Tosafos (Chullin 105a d\"h l'seudasa)", "Mordechai", "Raavyah"] }

def disputeHardCheeseWait : DisputeMeta :=
  { id           := "YD89:2.hardCheeseWait"
    title        := "Waiting After Hard Aged Cheese (Gevinah Kashah) Before Meat"
    source       := "Rema YD 89:2 (v'chein nohagin) & Shach/Taz vs. SA YD 89:2 / Yeish Mekilin"
    trueLabel    := "Hard aged cheese (≥ 6 months / wormy) requires full meat-style wait even before poultry"
    trueAnchors  := ["Rema (YD 89:2 — v'chein nohagin)", "Shach (s.k. 15)", "Taz (s.k. 4 on wormy/strong aged cheese)"]
    falseLabel   := "Kinuach, hadachah, and handwashing suffice even after hard cheese"
    falseAnchors := ["Mechaber (SA YD 89:2)", "Yeish Mekilin (cited in Rema YD 89:2)"] }

def disputeTavshilShelBasar : DisputeMeta :=
  { id           := "YD89:3.tavshilShelBasar"
    title        := "Waiting After a Meat Dish or Broth (Tavshil Shel Basar)"
    source       := "Rema & Beis Yosef (OC 173 / YD 89:3) vs. Strict Letter of SA YD 89:3"
    trueLabel    := "Universal custom requires full waiting after a meat dish/broth just like solid meat (ein l'shanos)"
    trueAnchors  := ["Rema (YD 89:3)", "Beis Yosef (OC 173:1)", "Issur V'Heter HaAroch", "Shach"]
    falseLabel   := "Strict letter of SA permits dairy after meat tavshil with handwashing"
    falseAnchors := ["Strict SA text (YD 89:3)", "Tosafos / earlier Rishonim"] }

def disputeShamashHandwash : DisputeMeta :=
  { id           := "YD89:3.shamashHandwash"
    title        := "Server (Shamash) Touching Both Meat and Dairy Dishes"
    source       := "Shach (YD 89:3 s.k. 21) vs. Rema (YD 89:3 citing BY/Rashi)"
    trueLabel    := "Server touching food by hand must wash hands between meat and dairy dishes"
    trueAnchors  := ["Shach (YD 89:3 s.k. 21)"]
    falseLabel   := "Server (shamash) is exempt from intermediate handwashing (enacted only for diners)"
    falseAnchors := ["Rema (YD 89:3)", "Beis Yosef (citing Rashi)"] }

def disputeKnifeNeitzah : DisputeMeta :=
  { id           := "YD89:4.knifeNeitzah"
    title        := "Cutting Cold Opposite Food After Sticking Knife in Hard Earth (Ne'itzah)"
    source       := "Rema YD 89:4 (universal custom of two marked knives) vs. Strict Ikkar HaDin (Ne'itzah)"
    trueLabel    := "Sticking knife in hard ground (ne'itzah b'karka kashah) permits cold cutting m'ikar hadin"
    trueAnchors  := ["Beis Yosef (citing Orchos Chaim & Kol Bo — ikkar hadin)"]
    falseLabel   := "Universal Israel custom mandates two dedicated marked knives — ein l'shanos minhag Yisrael"
    falseAnchors := ["Rema (YD 89:4)", "Mechaber (SA YD 89:4)", "Shach"] }

def Shita89.toValuation (s : Shita89) (id : String) : Bool :=
  if id == disputeWaitSixHours.id then s.waitSixHours.requiresSixHours
  else if id == disputeOneHourVsTosafos.id then s.oneHourVsTosafos.requiresOneHour
  else if id == disputeHardCheeseWait.id then s.hardCheeseWait.requiresWait
  else if id == disputeTavshilShelBasar.id then s.tavshilBasarWait.requiresWait
  else if id == disputeShamashHandwash.id then s.shamashWash.requiresWash
  else if id == disputeKnifeNeitzah.id then s.knifeNeitzah.permitsInPractice
  else false

/-! ## 3. Primary-Source Citation Anchors (`SourceAnchor`, by Se'if) -/

def Seif01.anchorNoConflict : SourceAnchor :=
  { id := "SA.YD.89.1.no_conflict", corpus := .shulchanAruch, division := "YD", ref := "SA YD 89:1"
    principle := "No prior conflicting meat or dairy item -> waiting/cleansing decree does not apply" }

def Seif01.anchorSixHoursSatisfied : SourceAnchor :=
  { id := "SA.YD.89.1.six_hours_ok", corpus := .shulchanAruch, division := "YD", ref := "SA YD 89:1 & Rambam MA 9:28"
    principle := "Six full hours elapsed after meat (with no meat remaining between teeth) -> dairy is permitted" }

def Seif01.anchorOneHourSatisfiedRema : SourceAnchor :=
  { id := "REMA.YD.89.1.one_hour_ok", corpus := .rema, division := "YD", ref := "Rema YD 89:1 (minhag pashut)"
    principle := "Under the 1-hour Ashkenaz custom recorded by Rema, waiting 60 minutes plus Birkas HaMazon permits dairy" }

def Seif01.anchorTosafosImmediateOk : SourceAnchor :=
  { id := "TOSAFOS.YD.89.1.immediate_ok", corpus := .noseiKeilim, division := "YD", ref := "Tosafos (Chullin 105a) & Rema YD 89:1 (Yeish Omrim)"
    principle := "Under Tosafos & Mordechai (Yeish Omrim in Rema 89:1), siluk, Birkas HaMazon, kinuach, and hadachah permit dairy immediately" }

def Seif01.anchorWaitInsufficient : SourceAnchor :=
  { id := "SA.YD.89.1.wait_insufficient", corpus := .shulchanAruch, division := "YD", ref := "SA & Rema YD 89:1"
    principle := "Required waiting period (or meal separation) after meat/poultry/chewed meat has not been completed -> Assur D'Rabbanan" }

def Seif01.anchorOneHourNeedsBentching : SourceAnchor :=
  { id := "REMA.YD.89.1.one_hour_needs_bentching", corpus := .rema, division := "YD", ref := "Rema YD 89:1"
    principle := "Under the 1-hour custom, waiting one hour WITHOUT Birkas HaMazon is ineffective (b'lo Birkas HaMazon lo mehani) -> Assur D'Rabbanan" }

def Seif01.anchorMeatBetweenTeeth : SourceAnchor :=
  { id := "SA.YD.89.1.meat_between_teeth", corpus := .shulchanAruch, division := "YD", ref := "SA YD 89:1"
    principle := "Meat remaining between the teeth must be removed even after waiting the full period -> Assur D'Rabbanan until removed" }

def Seif01.anchorTeethRemovalNeedsRinse : SourceAnchor :=
  { id := "REMA.YD.89.1.teeth_rinse", corpus := .rema, division := "YD", ref := "Rema YD 89:1 (citing Ran)"
    principle := "After removing meat found between the teeth, one must rinse the mouth (hadachah; Shach adds kinuach) before eating dairy -> Assur D'Rabbanan" }

def Seif02.anchorPoultryAfterSoftDairyExempt : SourceAnchor :=
  { id := "SA.YD.89.2.poultry_exempt", corpus := .shulchanAruch, division := "YD", ref := "SA YD 89:2"
    principle := "Eating poultry after regular soft cheese or milk requires neither kinuach, hadachah, nor netilas yadayim" }

def Seif02.anchorSoftDairyClearsValid : SourceAnchor :=
  { id := "SA.YD.89.2.clears_valid", corpus := .shulchanAruch, division := "YD", ref := "SA YD 89:2"
    principle := "Eating livestock or chayah meat immediately after soft dairy is permitted once hands are clean/washed, valid kinuach is chewed, and mouth is rinsed (hadachah)" }

def Seif02.anchorSoftDairyNeedsHands : SourceAnchor :=
  { id := "SA.YD.89.2.needs_hands", corpus := .shulchanAruch, division := "YD", ref := "SA YD 89:2 & Shach (s.k. 6)"
    principle := "Eating livestock/chayah meat after cheese requires inspecting hands clean by day or washing them specifically with water (mandatory at night) -> Assur D'Rabbanan" }

def Seif02.anchorSoftDairyNeedsKinuach : SourceAnchor :=
  { id := "SA.YD.89.2.needs_kinuach", corpus := .shulchanAruch, division := "YD", ref := "SA YD 89:2"
    principle := "Eating livestock/chayah meat after cheese requires chewing valid solid food (bread, etc.; NOT flour, dates, or leafy vegetables) for kinuach -> Assur D'Rabbanan" }

def Seif02.anchorSoftDairyNeedsHadachah : SourceAnchor :=
  { id := "SA.YD.89.2.needs_hadachah", corpus := .shulchanAruch, division := "YD", ref := "SA YD 89:2"
    principle := "Eating livestock/chayah meat after cheese requires rinsing the mouth with water or wine (hadachah) -> Assur D'Rabbanan" }

def Seif02.anchorHardCheeseWaitOk : SourceAnchor :=
  { id := "REMA.YD.89.2.hard_cheese_wait_ok", corpus := .rema, division := "YD", ref := "Rema YD 89:2"
    principle := "Waiting period after hard aged cheese (gevinah kashah) has been completed -> eating meat is permitted" }

def Seif02.anchorHardCheeseWaitAssur : SourceAnchor :=
  { id := "REMA.YD.89.2.hard_cheese_wait_assur", corpus := .rema, division := "YD", ref := "Rema YD 89:2, Shach (s.k. 15) & Taz (s.k. 4)"
    principle := "Custom (Rema YD 89:2) requires waiting after hard aged cheese (≥ 6 months / wormy) even before poultry, just like after meat -> Assur D'Rabbanan" }

def Seif02.anchorHardCheeseLenientOk : SourceAnchor :=
  { id := "SA.YD.89.2.hard_cheese_lenient_ok", corpus := .shulchanAruch, division := "YD", ref := "SA YD 89:2 & Rema (Yeish Mekilin)"
    principle := "Under SA and the lenient opinion cited by Rema, thorough kinuach, hadachah, and handwashing with water permit meat after hard cheese" }

def Seif03.anchorPareveInMeatPotOk : SourceAnchor :=
  { id := "REMA.YD.89.3.pareve_meat_pot_ok", corpus := .rema, division := "YD", ref := "Rema YD 89:3"
    principle := "Pareve food cooked in a meat pot with no actual meat inside requires NO waiting before eating dairy (ein bo minhag l'hachmir)" }

def Seif03.anchorMeatTavshilWaitAssur : SourceAnchor :=
  { id := "REMA.YD.89.3.meat_tavshil_wait", corpus := .rema, division := "YD", ref := "Rema & Beis Yosef YD 89:3"
    principle := "Universal custom requires full waiting after a meat dish/broth (tavshil shel basar) just like meat itself (ein l'shanos v'lifrotz geder) -> Assur D'Rabbanan" }

def Seif03.anchorMeatTavshilSAOk : SourceAnchor :=
  { id := "SA.YD.89.3.meat_tavshil_ok", corpus := .shulchanAruch, division := "YD", ref := "SA YD 89:3"
    principle := "Under strict letter of SA YD 89:3, dairy after a meat tavshil is permitted (with handwashing before actual cheese)" }

def Seif03.anchorMeatTavshilSANeedsHands : SourceAnchor :=
  { id := "SA.YD.89.3.meat_tavshil_needs_hands", corpus := .shulchanAruch, division := "YD", ref := "SA YD 89:3"
    principle := "Eating actual cheese after a meat tavshil requires handwashing even under strict SA YD 89:3 -> Assur D'Rabbanan" }

def Seif03.anchorDairyTavshilOk : SourceAnchor :=
  { id := "SA_REMA.YD.89.3.dairy_tavshil_ok", corpus := .rema, division := "YD", ref := "SA & Rema YD 89:3"
    principle := "Eating meat after a dairy tavshil is permitted once hands are washed (if touched) and mouth is cleansed for livestock/chayah" }

def Seif03.anchorDairyTavshilNeedsHands : SourceAnchor :=
  { id := "SA_REMA.YD.89.3.dairy_tavshil_needs_hands", corpus := .rema, division := "YD", ref := "SA & Rema YD 89:3"
    principle := "After touching a dairy tavshil by hand, one must wash hands with water before eating meat -> Assur D'Rabbanan" }

def Seif03.anchorShamashExempt : SourceAnchor :=
  { id := "REMA.YD.89.3.shamash_exempt", corpus := .rema, division := "YD", ref := "Rema YD 89:3 (citing BY & Rashi)"
    principle := "A server (shamash) who is not eating is exempt from intermediate handwashing between meat and dairy dishes" }

def Seif03.anchorShamashMustWash : SourceAnchor :=
  { id := "SHACH.YD.89.3.shamash_must_wash", corpus := .shach, division := "YD", ref := "Shach YD 89:3 (s.k. 21)"
    principle := "Shach rules that a server touching food by hand must wash hands between meat and dairy dishes just like a diner -> Assur D'Rabbanan" }

def Seif04.anchorBreadClearedOk : SourceAnchor :=
  { id := "SA.YD.89.4.bread_cleared", corpus := .shulchanAruch, division := "YD", ref := "SA YD 89:4"
    principle := "Leftover bread eaten with cheese has been cleared from the table -> permitted to serve meat" }

def Seif04.anchorBreadUncleanAssur : SourceAnchor :=
  { id := "SA.YD.89.4.bread_unclean", corpus := .shulchanAruch, division := "YD", ref := "SA YD 89:4"
    principle := "Must remove leftover bread eaten with cheese from the table before eating meat -> Assur D'Rabbanan" }

def Seif04.anchorTableclothCleanOk : SourceAnchor :=
  { id := "SA.YD.89.4.tablecloth_clean", corpus := .shulchanAruch, division := "YD", ref := "SA YD 89:4"
    principle := "Fresh/separate tablecloth used between meat and dairy meals -> permitted" }

def Seif04.anchorTableclothReusedAssur : SourceAnchor :=
  { id := "SA_REMA.YD.89.4.tablecloth_reused", corpus := .shulchanAruch, division := "YD", ref := "SA & Rema YD 89:4"
    principle := "Forbidden to eat dairy on a tablecloth used for meat (and vice versa per Rema) -> Assur D'Rabbanan" }

def Seif04.anchorKnifeNeitzahOk : SourceAnchor :=
  { id := "BY.YD.89.4.knife_neitzah", corpus := .noseiKeilim, division := "YD", ref := "Beis Yosef & Rema YD 89:4 (ikkar hadin)"
    principle := "M'ikar hadin, sticking a knife in hard ground (ne'itzah b'karka kashah) cleanses it for cutting cold opposite food" }

def Seif04.anchorKnifeCustomAssur : SourceAnchor :=
  { id := "SA_REMA.YD.89.4.knife_custom", corpus := .rema, division := "YD", ref := "SA & Rema YD 89:4"
    principle := "Forbidden to cut cold cheese (or bread for cheese) with a meat knife and vice versa; universal custom mandates two marked knives (ein l'shanos minhag Yisrael) -> Assur D'Rabbanan" }

/-! ## 4. Scope Cards & Citation Adapter -/

def siman89CheckedDomains : List String :=
  [ "Waiting Times Between Meat & Dairy, Mouth/Hand Cleansing, Tavshil & Table/Knife Separation (SA, Rema, Shach & Taz YD 89:1–4)" ]

def siman89UncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav Cooking, Eating & Mar'is Ayin (SA & Rema YD 87:1–11)"
  , "Meat & Dairy on the Same Table / Table Heker (SA & Rema YD 88:1–2)"
  , "Utensil Bliyos & Nat bar Nat (SA YD 95–96, 103)"
  , "Ta'aruvos & Bitul b'Shishim (SA YD 92, 98–101)"
  , "Bishul Akum, Chalav Akum & Tevilas Keilim (SA YD 113–120)" ]

def siman89AssumedMetzius : List String :=
  [ "All foods eaten are individually kosher and not cooked/mixed together directly."
  , "Elapsed time, mouth/hand cleansing actions, teeth residue, and knife/tablecloth state reflect verified physical metzius."
  , "Customary regional waiting practices outside SA/Rema 89:1 (e.g., 3-hour German custom or sick/children leniencies) require consulting a local posek." ]

/-- Exhaustive anchor + verdict mapping for `Siman89Outcome` (Rule A, zero wildcards). -/
def Siman89Outcome.toScopedVerdict : Siman89Outcome → ScopedVerdict
  | .noPriorConflictPermitted =>
    .notApplicable .basarBeChalav Seif01.anchorNoConflict.toCitation
  | .afterMeatWaitSatisfiedPermitted =>
    .notApplicable .basarBeChalav Seif01.anchorSixHoursSatisfied.toCitation
  | .afterMeatOneHourSatisfiedRema =>
    .notApplicable .basarBeChalav Seif01.anchorOneHourSatisfiedRema.toCitation
  | .afterMeatTosafosImmediatePermitted =>
    .notApplicable .basarBeChalav Seif01.anchorTosafosImmediateOk.toCitation
  | .afterMeatWaitInsufficientForbidden =>
    .applies .basarBeChalav .derabanan Seif01.anchorWaitInsufficient.toCitation
  | .afterMeatMissingBentchingForOneHourForbidden =>
    .applies .basarBeChalav .derabanan Seif01.anchorOneHourNeedsBentching.toCitation
  | .afterMeatBetweenTeethUnremovedForbidden =>
    .applies .basarBeChalav .derabanan Seif01.anchorMeatBetweenTeeth.toCitation
  | .afterMeatBetweenTeethNeedsRinseForbidden =>
    .applies .basarBeChalav .derabanan Seif01.anchorTeethRemovalNeedsRinse.toCitation
  | .pareveInMeatPotNoWaitPermitted =>
    .notApplicable .basarBeChalav Seif03.anchorPareveInMeatPotOk.toCitation
  | .meatTavshilStrictWaitRequiredForbidden =>
    .applies .basarBeChalav .derabanan Seif03.anchorMeatTavshilWaitAssur.toCitation
  | .meatTavshilSAHandwashSatisfiedPermitted =>
    .notApplicable .basarBeChalav Seif03.anchorMeatTavshilSAOk.toCitation
  | .meatTavshilSAHandwashMissingForbidden =>
    .applies .basarBeChalav .derabanan Seif03.anchorMeatTavshilSANeedsHands.toCitation
  | .afterSoftDairyPoultryExemptPermitted =>
    .notApplicable .basarBeChalav Seif02.anchorPoultryAfterSoftDairyExempt.toCitation
  | .afterSoftDairyClearsValidPermitted =>
    .notApplicable .basarBeChalav Seif02.anchorSoftDairyClearsValid.toCitation
  | .afterSoftDairyNeedsHandWashOrInspectionForbidden =>
    .applies .basarBeChalav .derabanan Seif02.anchorSoftDairyNeedsHands.toCitation
  | .afterSoftDairyNeedsValidKinuachForbidden =>
    .applies .basarBeChalav .derabanan Seif02.anchorSoftDairyNeedsKinuach.toCitation
  | .afterSoftDairyNeedsHadachahForbidden =>
    .applies .basarBeChalav .derabanan Seif02.anchorSoftDairyNeedsHadachah.toCitation
  | .afterHardCheeseWaitSatisfiedPermitted =>
    .notApplicable .basarBeChalav Seif02.anchorHardCheeseWaitOk.toCitation
  | .afterHardCheeseWaitInsufficientForbidden =>
    .applies .basarBeChalav .derabanan Seif02.anchorHardCheeseWaitAssur.toCitation
  | .afterHardCheeseLenientClearsPermitted =>
    .notApplicable .basarBeChalav Seif02.anchorHardCheeseLenientOk.toCitation
  | .afterDairyTavshilHandwashPermitted =>
    .notApplicable .basarBeChalav Seif03.anchorDairyTavshilOk.toCitation
  | .afterDairyTavshilHandwashMissingForbidden =>
    .applies .basarBeChalav .derabanan Seif03.anchorDairyTavshilNeedsHands.toCitation
  | .shamashServerExemptRemaPermitted =>
    .notApplicable .basarBeChalav Seif03.anchorShamashExempt.toCitation
  | .shamashServerMustWashShachForbidden =>
    .applies .basarBeChalav .derabanan Seif03.anchorShamashMustWash.toCitation
  | .tableBreadClearedPermitted =>
    .notApplicable .basarBeChalav Seif04.anchorBreadClearedOk.toCitation
  | .tableBreadUncleanForbidden =>
    .applies .basarBeChalav .derabanan Seif04.anchorBreadUncleanAssur.toCitation
  | .tableclothCleanPermitted =>
    .notApplicable .basarBeChalav Seif04.anchorTableclothCleanOk.toCitation
  | .tableclothReusedForbidden =>
    .applies .basarBeChalav .derabanan Seif04.anchorTableclothReusedAssur.toCitation
  | .knifeNeitzahPermittedIkkarHadin =>
    .notApplicable .basarBeChalav Seif04.anchorKnifeNeitzahOk.toCitation
  | .knifeDedicatedCustomForbidden =>
    .applies .basarBeChalav .derabanan Seif04.anchorKnifeCustomAssur.toCitation

def evalAfterMeatVerdict
    [WaitSixHoursAfterMeatRule] [OneHourMinhagVsTosafosRule] [TavshilShelBasarRequiresWaitRule]
    (sc : AfterMeatScenario) : ScopedVerdict :=
  (evalAfterMeatOutcome sc).toScopedVerdict

def evalAfterDairyVerdict
    [WaitSixHoursAfterMeatRule] [OneHourMinhagVsTosafosRule]
    [HardCheeseRequiresWaitRule] [ShamashRequiresHandwashRule]
    (sc : AfterDairyScenario) : ScopedVerdict :=
  (evalAfterDairyOutcome sc).toScopedVerdict

def evalSurfaceOrKnifeVerdict
    [KnifeNeitzahPermitsInPracticeRule]
    (q : SurfaceOrKnifeQuery) : ScopedVerdict :=
  (evalSurfaceOrKnifeOutcome q).toScopedVerdict

end HalachaLib.YorehDeah.Siman89
