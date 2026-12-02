import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Issurim.BasicKashrus

/-!
# `HalachaLib.YorehDeah.Siman87` — Shulchan Aruch Yoreh De'ah Siman 87 (Se'ifim 1–11)

Upgraded Step-1 formalization of *Hilchos Basar B'Chalav* (Mechaber + Rema, 87:1–11):
1. **Multi-Issur Safety**: `evalBasarBeChalavVerdict` returns a `ScopedVerdict`
   scoped *only* to *Basar B'Chalav* / *Mar'is Ayin*, and `evalFullPsak` composes it
   with `BasicKashrus` via `combineVerdicts` so pork-in-milk and blood-in-milk NEVER
   evaluate to `MUTAR` for eating.
2. **All 4 Atomic *Machlokes* Typeclasses**:
   - `MarisAyinOnTemeahRule` (87:3 Mechaber vs. 87:4 Rema)
   - `MaleAnimalMilkRule` (87:6 Mechaber *patur aval assur* vs. Rema *yesh omrim* *mutar*)
   - `RawWheyRule` (87:8 Rambam/Rif vs. Mechaber/Tosafos/Rema)
   - `LiquidStomachMilkRule` (87:9 Rambam/Rif/Mechaber vs. Tosafos/Rosh/Rema)
3. **Inductive Derivation Relation + Soundness & Completeness Theorem**:
   `BasarBeChalavProhibits` declares the halachic inference rules as an inductive
   `Prop`, and `evalBasarBeChalav_iff_prohibits` proves exact equivalence (`↔`)
   between the executable evaluator and the declarative proof system!
4. **Exact Volume Arithmetic & *Posek* Boundary in Se'if 10–11**:
   Rennet evaluation uses exact `Nat` volumes for 60× *bitul* and emits a
   `ScopedVerdict.needsPosek` boundary when *Zeh V'Zeh Gorem* sufficiency is
   uncertain (*Shach* vs. *Taz* YD 87:11).
-/

namespace HalachaLib.YorehDeah.Siman87

open HalachaLib
open HalachaLib.Issurim

/-! ## 1. Atomic *Machlokes* Typeclasses & *Posek* Registry -/

/-- Dispute A (87:3 Mechaber vs. 87:4 Rema): Does *Mar'is Ayin* forbid cooking
kosher livestock in non-kosher milk (or non-kosher flesh in kosher milk) *l'chatchila*? -/
class MarisAyinOnTemeahRule where
  forbidsCookingLchatchila : Bool

/-- Dispute B (87:6 Mechaber vs. Rema *yesh omrim*): Is *chalav zachar* (male animal
milk) treated as Rabbinic milk (`true`, Mechaber: *patur aval assur*) or not milk at
all (`false`, Rema: *mutar afilu b'achilah*)? -/
class MaleAnimalMilkRule where
  isRabbinicMilk : Bool

/-- Dispute C (87:8 *Yesh Mi She'omer*): Is raw first-drainage cheese whey
(`rawWheyNesiuvai`) forbidden *D'Oraisa* (`true`) or only *D'Rabbanan* (`false`)? -/
class RawWheyRule where
  isDoraisa : Bool

/-- Dispute D (87:9 Rif/Rambam/Mechaber vs. Tosafos/Rosh/Rema): Is clear liquid
milk found in a slaughtered kosher animal's stomach (`stomachMilkTzalul`) forbidden? -/
class LiquidStomachMilkRule where
  forbidsLiquidStomachMilk : Bool

/-- Bundled *Posek* configuration for Siman 87 (avoids repetitive `letI` boilerplate
when mapping the spectrum across named *Poskim*, while keeping core functions
parameterized only by the atomic typeclasses they actually touch!). -/
structure Shita87 where
  marisOnDerabanan : MarisAyinOnDerabananRule
  marisOnTemeah    : MarisAyinOnTemeahRule
  maleMilk         : MaleAnimalMilkRule
  rawWhey          : RawWheyRule
  stomachMilk      : LiquidStomachMilkRule

namespace ShitaRambamRif
scoped instance instMarisDerabanan : MarisAyinOnDerabananRule := ⟨false⟩
scoped instance instMarisTemeah    : MarisAyinOnTemeahRule    := ⟨false⟩
scoped instance instMaleMilk       : MaleAnimalMilkRule       := ⟨true⟩
scoped instance instRawWhey        : RawWheyRule              := ⟨false⟩
scoped instance instStomachMilk    : LiquidStomachMilkRule    := ⟨false⟩

def bundle : Shita87 :=
  ⟨instMarisDerabanan, instMarisTemeah, instMaleMilk, instRawWhey, instStomachMilk⟩
end ShitaRambamRif

namespace ShitaTosafosRosh
scoped instance instMarisDerabanan : MarisAyinOnDerabananRule := ⟨false⟩
scoped instance instMarisTemeah    : MarisAyinOnTemeahRule    := ⟨false⟩
scoped instance instMaleMilk       : MaleAnimalMilkRule       := ⟨true⟩
scoped instance instRawWhey        : RawWheyRule              := ⟨true⟩
scoped instance instStomachMilk    : LiquidStomachMilkRule    := ⟨true⟩

def bundle : Shita87 :=
  ⟨instMarisDerabanan, instMarisTemeah, instMaleMilk, instRawWhey, instStomachMilk⟩
end ShitaTosafosRosh

namespace ShitaMechaber
scoped instance instMarisDerabanan : MarisAyinOnDerabananRule := ⟨false⟩
scoped instance instMarisTemeah    : MarisAyinOnTemeahRule    := ⟨false⟩
scoped instance instMaleMilk       : MaleAnimalMilkRule       := ⟨true⟩
scoped instance instRawWhey        : RawWheyRule              := ⟨true⟩
scoped instance instStomachMilk    : LiquidStomachMilkRule    := ⟨false⟩

def bundle : Shita87 :=
  ⟨instMarisDerabanan, instMarisTemeah, instMaleMilk, instRawWhey, instStomachMilk⟩
end ShitaMechaber

namespace ShitaRema
scoped instance instMarisDerabanan : MarisAyinOnDerabananRule := ⟨false⟩
scoped instance instMarisTemeah    : MarisAyinOnTemeahRule    := ⟨true⟩
scoped instance instMaleMilk       : MaleAnimalMilkRule       := ⟨false⟩
scoped instance instRawWhey        : RawWheyRule              := ⟨true⟩
scoped instance instStomachMilk    : LiquidStomachMilkRule    := ⟨true⟩

def bundle : Shita87 :=
  ⟨instMarisDerabanan, instMarisTemeah, instMaleMilk, instRawWhey, instStomachMilk⟩
end ShitaRema

/-- Named *Poskim* in the Siman 87 spectrum registry. -/
inductive NamedPosek where
  | rambamRif
  | mechaber
  | tosafosRosh
  | rema
  deriving DecidableEq, Repr

def NamedPosek.shita87 : NamedPosek → Shita87
  | .rambamRif   => ShitaRambamRif.bundle
  | .mechaber    => ShitaMechaber.bundle
  | .tosafosRosh => ShitaTosafosRosh.bundle
  | .rema        => ShitaRema.bundle

/-! ## 2. Conceptual Classification Layer (`MeatBasarClass` × `MilkTier`) -/

/-- Halachic *Basar B'Chalav* classification of a `MeatPortion` (SA YD 87:2–7). -/
inductive MeatBasarClass where
  | torahLivestockFlesh -- 87:2, 87:7: Kosher livestock flesh or *shalil* fetus
  | rabbinicMeat        -- 87:3, 87:5–7: *Chayah*, *of*, unfinished egg, livestock bones/hide/blood
  | excluded            -- 87:3, 87:5: Non-kosher animal, fish, locusts, finished egg
  deriving DecidableEq, Repr

/-- Classify a `MeatPortion` for *Basar B'Chalav* purposes (SA YD 87:2–7).
Uses exhaustive matching on `AnimalKind` × `AnimalPart` (no wildcard catch-alls)
so adding any new species or anatomical part requires an explicit ruling.
Note: Animal blood (`blood`) is excluded from *Basar B'Chalav* per SA YD 87:6
(*patur*) and *Nosei Keilim*; its *D'Oraisa* eating prohibition is enforced
independently by `BasicKashrus` (*Dam*, YD 66:1). -/
def classifyMeat (m : MeatPortion) : MeatBasarClass :=
  match m.kind, m.part with
  | .behemahTehorah _, .flesh                 => .torahLivestockFlesh
  | .behemahTehorah _, .shalilFetus           => .torahLivestockFlesh
  | .behemahTehorah _, .nonFleshStructural    => .rabbinicMeat
  | .behemahTehorah _, .blood                 => .excluded
  | .behemahTehorah _, .eggFinished           => .excluded
  | .behemahTehorah _, .eggUnfinishedYolkOnly => .excluded
  | .chayahTehorah,    .flesh                 => .rabbinicMeat
  | .chayahTehorah,    .shalilFetus           => .rabbinicMeat
  | .chayahTehorah,    .nonFleshStructural    => .excluded
  | .chayahTehorah,    .blood                 => .excluded
  | .chayahTehorah,    .eggFinished           => .excluded
  | .chayahTehorah,    .eggUnfinishedYolkOnly => .excluded
  | .ofTahor,          .flesh                 => .rabbinicMeat
  | .ofTahor,          .eggUnfinishedYolkOnly => .rabbinicMeat
  | .ofTahor,          .eggFinished           => .excluded
  | .ofTahor,          .shalilFetus           => .excluded
  | .ofTahor,          .nonFleshStructural    => .excluded
  | .ofTahor,          .blood                 => .excluded
  | .behemahTemeah,    _                      => .excluded
  | .dagTahor,         _                      => .excluded
  | .chagavTahor,      _                      => .excluded
  | .human,            _                      => .excluded

/-- Halachic *Basar B'Chalav* classification of a `MilkSubstance` (SA YD 87:2–9). -/
inductive MilkTier where
  | torahMilk     -- 87:2–3, 87:8: Live kosher livestock milk, or raw whey (when d'oraisa)
  | rabbinicMilk  -- 87:6, 87:8–9: Dead/male milk, boiled whey, liquid stomach milk (per shita)
  | chayahMilk    -- 87:3: Kosher wild game milk (Rabbinic in eating only, mutar in cooking/hana'ah)
  | nonMilk       -- 87:3–4, 87:9: Non-kosher milk, human milk, curdled stomach milk, pareve substitute
  deriving DecidableEq, Repr

/-- Classify a `MilkSubstance` for *Basar B'Chalav* purposes.
Requests ONLY `[MaleAnimalMilkRule]`, `[RawWheyRule]`, and `[LiquidStomachMilkRule]`.
Matches exhaustively on every `MilkSubstance` and `AnimalKind`. -/
def classifyMilk
    [male : MaleAnimalMilkRule]
    [whey : RawWheyRule]
    [stom : LiquidStomachMilkRule] : MilkSubstance → MilkTier
  | .liveAnimalMilk (.behemahTehorah _) _ => .torahMilk
  | .liveAnimalMilk .chayahTehorah _      => .chayahMilk
  | .liveAnimalMilk .behemahTemeah _      => .nonMilk
  | .liveAnimalMilk .ofTahor _            => .nonMilk
  | .liveAnimalMilk .dagTahor _           => .nonMilk
  | .liveAnimalMilk .chagavTahor _        => .nonMilk
  | .liveAnimalMilk .human _              => .nonMilk
  | .rawWheyNesiuvai                      => if whey.isDoraisa then .torahMilk else .rabbinicMilk
  | .deadAnimalMilk (.behemahTehorah _)   => .rabbinicMilk
  | .deadAnimalMilk .chayahTehorah        => .nonMilk
  | .deadAnimalMilk .behemahTemeah        => .nonMilk
  | .deadAnimalMilk .ofTahor              => .nonMilk
  | .deadAnimalMilk .dagTahor             => .nonMilk
  | .deadAnimalMilk .chagavTahor          => .nonMilk
  | .deadAnimalMilk .human                => .nonMilk
  | .boiledClearWheyWater                 => .rabbinicMilk
  | .maleAnimalMilk (.behemahTehorah _)   => if male.isRabbinicMilk then .rabbinicMilk else .nonMilk
  | .maleAnimalMilk .chayahTehorah        => .nonMilk
  | .maleAnimalMilk .behemahTemeah        => .nonMilk
  | .maleAnimalMilk .ofTahor              => .nonMilk
  | .maleAnimalMilk .dagTahor             => .nonMilk
  | .maleAnimalMilk .chagavTahor          => .nonMilk
  | .maleAnimalMilk .human                => .nonMilk
  | .stomachMilkTzalul                    => if stom.forbidsLiquidStomachMilk then .rabbinicMilk else .nonMilk
  | .stomachMilkKarush                    => .nonMilk
  | .pareveSubstitute                     => .nonMilk

/-- Whether an action constitutes fire-cooked *derech bishul* (SA YD 87:1). -/
def isFireCookedAction : MixtureAction → Bool
  | .cook .fire                => true
  | .eat (.cooked .fire)       => true
  | .benefit (.cooked .fire)   => true
  | _                          => false

/-! ## 3. Intrinsic *Basar B'Chalav* Evaluator (SA YD 87:1–9) -/

/-- Intrinsic *Basar B'Chalav* ruling (before *Mar'is Ayin*).
Note:
- `eggUnfinishedYolkOnly` is classified as `.rabbinicMeat` alongside `.ofTahor`,
  so it is `.assur .derabanan` to eat and `.mutar` to cook or benefit from (consistent with *of*!).
- `.cook` carries a `CookingMethod`, eliminating the impossible cold-cooking state. -/
def intrinsicBasarBeChalav
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction) : Ruling :=
  match classifyMeat mix.meat, classifyMilk mix.liquid with
  | .excluded, _ | _, .nonMilk => .mutar
  | .torahLivestockFlesh, .torahMilk =>
    if isFireCookedAction act then
      .assur .doraisa
    else
      match act with
      | .cook _ | .eat _ => .assur .derabanan
      | .benefit _       => .mutar
  | .torahLivestockFlesh, .rabbinicMilk =>
    match act with
    | .cook _ | .eat _ => .assur .derabanan
    | .benefit _       => .mutar
  | .torahLivestockFlesh, .chayahMilk =>
    match act with
    | .eat _             => .assur .derabanan
    | .cook _ | .benefit _ => .mutar
  | .rabbinicMeat, .torahMilk
  | .rabbinicMeat, .rabbinicMilk
  | .rabbinicMeat, .chayahMilk =>
    match act with
    | .eat _             => .assur .derabanan
    | .cook _ | .benefit _ => .mutar

/-! ## 4. Visual *Mar'is Ayin* Layer (Rema 87:3 & Mechaber/Rema 87:4) -/

/-- Look-alike assessment for *l'chatchila* actions:
Returns `(resembledRuling, hekerEffective, citation)`.
Fixes:
1. Almond milk (`pareveSubstitute`) on BOTH `.cook _` AND `.eat _` resembles
   fire-cooked milk (Rema YD 87:3) and accepts a visible *heker* (almonds).
2. Human milk (`liveAnimalMilk .human _`) sets `hekerEffective := false`
   (87:4 does not allow cooking/eating meat with human milk via *heker*).
3. Non-kosher animal milk / flesh cooking checks `tem.forbidsCookingLchatchila`
   with `hekerEffective := false` (Rema 87:4), delegating to `intrinsicBasarBeChalav`. -/
def resembledTorahDish
    [tem : MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction) : Option (Ruling × Bool × Citation) :=
  match mix.ctx with
  | .bdieved => none
  | .lchatchila =>
    let kosherCowMilk : MilkSubstance := .liveAnimalMilk (.behemahTehorah .shor) false
    let kosherBeef : MeatPortion := ⟨.behemahTehorah .shor, .flesh⟩
    match mix.liquid, act with
    | .pareveSubstitute, .cook _ =>
      let resembled := intrinsicBasarBeChalav { mix with liquid := kosherCowMilk } (.cook .fire)
      some (resembled, true,
        ⟨"Rema YD 87:3", "Cooking beef in pareve milk substitute (almond milk) requires a visible Heker (almonds) for Mar'is Ayin"⟩)
    | .pareveSubstitute, .eat _ =>
      let resembled := intrinsicBasarBeChalav { mix with liquid := kosherCowMilk } (.eat (.cooked .fire))
      some (resembled, true,
        ⟨"Rema YD 87:3", "Pareve milk substitute (almond milk) with beef requires a visible Heker (almonds) for Mar'is Ayin"⟩)
    | .liveAnimalMilk .human _, .cook _ =>
      let resembled := intrinsicBasarBeChalav { mix with liquid := kosherCowMilk } (.cook .fire)
      some (resembled, false,
        ⟨"SA YD 87:4", "Cooking meat in human milk is forbidden l'chatchila due to Mar'is Ayin"⟩)
    | .liveAnimalMilk .human _, .eat _ =>
      let resembled := intrinsicBasarBeChalav { mix with liquid := kosherCowMilk } (.eat (.cooked .fire))
      some (resembled, false,
        ⟨"SA YD 87:4", "Eating meat with human milk is forbidden l'chatchila due to Mar'is Ayin"⟩)
    | .liveAnimalMilk .behemahTemeah _, .cook _
    | .deadAnimalMilk .behemahTemeah, .cook _
    | .maleAnimalMilk .behemahTemeah, .cook _ =>
      if tem.forbidsCookingLchatchila then
        let resembled := intrinsicBasarBeChalav { mix with liquid := kosherCowMilk } (.cook .fire)
        some (resembled, false,
          ⟨"Rema YD 87:4", "Cooking kosher livestock meat in non-kosher milk is forbidden l'chatchila due to Mar'is Ayin"⟩)
      else
        none
    | .liveAnimalMilk (.behemahTehorah _) _, .cook _
    | .rawWheyNesiuvai, .cook _ =>
      if tem.forbidsCookingLchatchila && mix.meat.kind == .behemahTemeah && mix.meat.part == .flesh then
        let resembled := intrinsicBasarBeChalav { mix with meat := kosherBeef } (.cook .fire)
        some (resembled, false,
          ⟨"Rema YD 87:4", "Cooking non-kosher animal flesh in kosher milk is forbidden l'chatchila due to Mar'is Ayin"⟩)
      else
        none
    | _, _ => none

/-- Pure *Basar B'Chalav* + *Mar'is Ayin* `Ruling` (scoped ONLY to Siman 87!). -/
def evalBasarBeChalavRuling
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction) : Ruling :=
  let base := intrinsicBasarBeChalav mix act
  match resembledTorahDish mix act with
  | none => base
  | some (resembled, hekerEff, _) =>
    applyMarisAyin base (some resembled) mix.hasHeker hekerEff

/-- Specific se'if-level citation for intrinsic *Basar B'Chalav* rulings (SA YD 87:1–9). -/
private def intrinsicCitation
    [male : MaleAnimalMilkRule]
    [whey : RawWheyRule]
    [stom : LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction)
    (r : Ruling) : Citation :=
  match r with
  | .assur .doraisa =>
    match mix.liquid with
    | .rawWheyNesiuvai =>
      ⟨"SA YD 87:8 (Yesh Mi She'omer)", "Raw first-drainage cheese whey (nesiuvai) is treated as Torah-tier milk"⟩
    | _ =>
      match mix.meat.part with
      | .shalilFetus =>
        ⟨"SA YD 87:7", "Fetus found inside a slaughtered kosher animal (shalil) has full Torah meat status"⟩
      | _ =>
        ⟨"SA YD 87:1–2", "Fire-cooked kosher livestock flesh with kosher livestock milk is Assur D'Oraisa"⟩
  | .assur .derabanan =>
    match mix.liquid with
    | .maleAnimalMilk (.behemahTehorah _) =>
      ⟨"SA YD 87:6 (Mechaber)", "Male animal milk (chalav zachar) is exempt from lashes (patur) but Assur D'Rabbanan"⟩
    | .deadAnimalMilk (.behemahTehorah _) =>
      ⟨"SA YD 87:6", "Dead animal milk (chalav meisah) is Assur D'Rabbanan with kosher livestock"⟩
    | .rawWheyNesiuvai =>
      ⟨"Rambam / Rif (YD 87:8)", "Raw whey is treated as Rabbinic milk rather than Torah-tier milk"⟩
    | .boiledClearWheyWater =>
      ⟨"SA YD 87:6 & 87:8", "Twice-boiled clear whey water is Assur D'Rabbanan"⟩
    | .stomachMilkTzalul =>
      ⟨"Tosafos / Rosh / Rema YD 87:9", "Clear liquid milk found in a slaughtered animal's stomach is Assur D'Rabbanan"⟩
    | .liveAnimalMilk .chayahTehorah _ =>
      ⟨"SA YD 87:3", "Wild game (chayah) milk is Assur D'Rabbanan to eat with meat"⟩
    | _ =>
      match mix.meat with
      | ⟨.chayahTehorah, .flesh⟩ =>
        ⟨"SA YD 87:3", "Wild game (chayah) is Assur D'Rabbanan to eat with milk"⟩
      | ⟨.ofTahor, .flesh⟩ =>
        ⟨"SA YD 87:3", "Poultry (of) is Assur D'Rabbanan to eat with milk"⟩
      | ⟨.ofTahor, .eggUnfinishedYolkOnly⟩ =>
        ⟨"SA YD 87:5", "Unfinished yolk-only egg inside a hen is Assur D'Rabbanan to eat with milk"⟩
      | ⟨.behemahTehorah _, .nonFleshStructural⟩ =>
        ⟨"SA YD 87:7", "Non-flesh parts (bones, hide, sinews, placenta) are Assur D'Rabbanan to eat with milk"⟩
      | _ =>
        match act with
        | .cook .smoked | .eat (.cooked .smoked) =>
          ⟨"SA YD 87:6", "Smoking (me'ushan) is not Torah derech bishul -> Assur D'Rabbanan"⟩
        | .cook .hotSprings | .eat (.cooked .hotSprings) =>
          ⟨"SA YD 87:6", "Hot springs (Chamei Teveryah) is not Torah derech bishul -> Assur D'Rabbanan"⟩
        | .eat .cold =>
          ⟨"SA YD 87:1", "Eating un-cooked meat and milk together is Assur D'Rabbanan"⟩
        | _ =>
          ⟨"SA YD 87:1–9", "Rabbinic Basar B'Chalav applies"⟩
  | .mutar =>
    match mix.liquid with
    | .maleAnimalMilk (.behemahTehorah _) =>
      if !male.isRabbinicMilk then
        ⟨"Rema YD 87:6 (Yesh Omrim)", "Male animal milk is not considered milk at all -> permitted even to eat"⟩
      else
        ⟨"SA YD 87:6 & Rema 87:1", "Rabbinic male animal milk is permitted in hana'ah"⟩
    | .stomachMilkTzalul =>
      if !stom.forbidsLiquidStomachMilk then
        ⟨"SA / Rambam / Rif YD 87:9", "Liquid milk found in a slaughtered animal's stomach is not halachic milk -> permitted"⟩
      else
        ⟨"Rema YD 87:1 & 87:9", "Rabbinic liquid stomach milk is permitted in hana'ah"⟩
    | .stomachMilkKarush =>
      ⟨"SA YD 87:9", "Curdled stomach milk (karush) is mere pirsha -> permitted"⟩
    | _ =>
      match mix.meat with
      | ⟨.behemahTemeah, _⟩ =>
        ⟨"SA YD 87:3", "Non-kosher animal (behemah temeah) is excluded from Basar B'Chalav (Ma'achalos Asuros evaluated separately)"⟩
      | ⟨_, .blood⟩ =>
        ⟨"SA YD 87:6", "Blood is excluded from Basar B'Chalav (Dam D'Oraisa evaluated separately by BasicKashrus)"⟩
      | ⟨.dagTahor, _⟩ | ⟨.chagavTahor, _⟩ =>
        ⟨"SA YD 87:3", "Fish and kosher locusts are excluded from Basar B'Chalav"⟩
      | ⟨.ofTahor, .eggFinished⟩ =>
        ⟨"SA YD 87:5", "Fully formed egg (white + yolk) is pareve -> excluded from Basar B'Chalav"⟩
      | _ =>
        match act with
        | .benefit _ =>
          ⟨"Rema YD 87:1", "Any Basar B'Chalav mixture that is not Assur D'Oraisa is permitted in hana'ah"⟩
        | _ =>
          let _ := whey
          ⟨"SA YD 87:1–9", "Basar B'Chalav prohibition does not apply to this combination/action"⟩

/-- Citation-bearing `ScopedVerdict` for Siman 87 (*Basar B'Chalav* & its *Mar'is Ayin*).
Never claims global permissibility—returns `.notApplicable` when Siman 87 does not forbid. -/
def evalBasarBeChalavVerdict
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction) : ScopedVerdict :=
  let base := intrinsicBasarBeChalav mix act
  match base with
  | .assur tier =>
    .applies .basarBeChalav tier (intrinsicCitation mix act (.assur tier))
  | .mutar =>
    match resembledTorahDish mix act with
    | none =>
      .notApplicable .basarBeChalav (intrinsicCitation mix act .mutar)
    | some (resembled, hekerEff, cite) =>
      match applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff with
      | .mutar =>
        .notApplicable .marisAyin
          ⟨cite.source, "Mar'is Ayin does not prohibit here (Heker present or resembled case is not D'Oraisa)"⟩
      | .assur tier =>
        .applies .marisAyin tier cite

/-! ## 5. Declarative Inductive Proof System + Soundness & Completeness Theorem -/

/-- Declarative halachic derivation relation (`Prop`) for Siman 87:1–9.
Each constructor corresponds directly to a substantive halachic rule in Shulchan Aruch
rather than a hardcoded lookup table. -/
inductive BasarBeChalavProhibits
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction) : NormTier → Prop where
  | torah_fire_cooked :
      classifyMeat mix.meat = .torahLivestockFlesh →
      classifyMilk mix.liquid = .torahMilk →
      isFireCookedAction act = true →
      BasarBeChalavProhibits mix act .doraisa
  | rabbinic_non_fire_livestock :
      classifyMeat mix.meat = .torahLivestockFlesh →
      classifyMilk mix.liquid = .torahMilk →
      isFireCookedAction act = false →
      (match act with | .benefit _ => False | _ => True) →
      BasarBeChalavProhibits mix act .derabanan
  | rabbinic_milk_with_livestock :
      classifyMeat mix.meat = .torahLivestockFlesh →
      classifyMilk mix.liquid = .rabbinicMilk →
      (match act with | .benefit _ => False | _ => True) →
      BasarBeChalavProhibits mix act .derabanan
  | rabbinic_chayah_milk_eat :
      classifyMeat mix.meat = .torahLivestockFlesh →
      classifyMilk mix.liquid = .chayahMilk →
      (∃ s, act = .eat s) →
      BasarBeChalavProhibits mix act .derabanan
  | rabbinic_meat_eat :
      classifyMeat mix.meat = .rabbinicMeat →
      classifyMilk mix.liquid ≠ .nonMilk →
      (∃ s, act = .eat s) →
      BasarBeChalavProhibits mix act .derabanan
  | maris_ayin_rule
      (resembled : Ruling) (hekerEff : Bool) (cite : Citation) (t : NormTier) :
      intrinsicBasarBeChalav mix act = .mutar →
      resembledTorahDish mix act = some (resembled, hekerEff, cite) →
      applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff = .assur t →
      BasarBeChalavProhibits mix act t

/-- Helper: `intrinsicBasarBeChalav` is sound & complete with respect to the
non-*Mar'is Ayin* constructors of `BasarBeChalavProhibits`. -/
private theorem intrinsic_eq_assur_implies_prohibits
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture) (act : MixtureAction) (t : NormTier)
    (h : intrinsicBasarBeChalav mix act = .assur t) :
    BasarBeChalavProhibits mix act t := by
  unfold intrinsicBasarBeChalav at h
  cases hm : classifyMeat mix.meat <;> cases hl : classifyMilk mix.liquid <;>
    simp only [hm, hl] at h
  · -- torahLivestockFlesh, torahMilk
    cases hf : isFireCookedAction act
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      cases act with
      | cook m =>
        cases h
        exact .rabbinic_non_fire_livestock hm hl hf trivial
      | eat s =>
        cases h
        exact .rabbinic_non_fire_livestock hm hl hf trivial
      | benefit s => cases h
    · simp only [hf, ↓reduceIte] at h
      cases h
      exact .torah_fire_cooked hm hl hf
  · -- torahLivestockFlesh, rabbinicMilk
    cases act with
    | cook m =>
      cases h
      exact .rabbinic_milk_with_livestock hm hl trivial
    | eat s =>
      cases h
      exact .rabbinic_milk_with_livestock hm hl trivial
    | benefit s => cases h
  · -- torahLivestockFlesh, chayahMilk
    cases act with
    | cook m => cases h
    | eat s =>
      cases h
      exact .rabbinic_chayah_milk_eat hm hl ⟨s, rfl⟩
    | benefit s => cases h
  · cases h
  · -- rabbinicMeat, torahMilk
    cases act with
    | cook m => cases h
    | eat s =>
      cases h
      exact .rabbinic_meat_eat hm (by rw [hl]; decide) ⟨s, rfl⟩
    | benefit s => cases h
  · -- rabbinicMeat, rabbinicMilk
    cases act with
    | cook m => cases h
    | eat s =>
      cases h
      exact .rabbinic_meat_eat hm (by rw [hl]; decide) ⟨s, rfl⟩
    | benefit s => cases h
  · -- rabbinicMeat, chayahMilk
    cases act with
    | cook m => cases h
    | eat s =>
      cases h
      exact .rabbinic_meat_eat hm (by rw [hl]; decide) ⟨s, rfl⟩
    | benefit s => cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h

/-- **Soundness & Completeness Theorem for Siman 87:**
The executable evaluator `evalBasarBeChalavRuling` forbids at tier `t`
**if and only if** there exists a valid halachic derivation `BasarBeChalavProhibits mix act t`!
Holds universally across EVERY `FoodMixture`, `MixtureAction`, and *machlokes* combination. -/
theorem evalBasarBeChalav_iff_prohibits
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture) (act : MixtureAction) (t : NormTier) :
    evalBasarBeChalavRuling mix act = .assur t ↔ BasarBeChalavProhibits mix act t := by
  constructor
  · intro h_eval
    unfold evalBasarBeChalavRuling at h_eval
    cases hb : intrinsicBasarBeChalav mix act with
    | assur t' =>
      cases hr : resembledTorahDish mix act with
      | none =>
        simp only [hb, hr] at h_eval
        cases h_eval
        exact intrinsic_eq_assur_implies_prohibits mix act t hb
      | some val =>
        rcases val with ⟨resembled, hekerEff, cite⟩
        simp only [hb, hr, applyMarisAyin] at h_eval
        cases h_eval
        exact intrinsic_eq_assur_implies_prohibits mix act t hb
    | mutar =>
      cases hr : resembledTorahDish mix act with
      | none =>
        simp only [hb, hr] at h_eval
        cases h_eval
      | some val =>
        rcases val with ⟨resembled, hekerEff, cite⟩
        simp only [hb, hr] at h_eval
        exact .maris_ayin_rule resembled hekerEff cite t hb hr h_eval
  · intro h_deriv
    unfold evalBasarBeChalavRuling
    cases h_deriv with
    | torah_fire_cooked hm hl hf =>
      have hb : intrinsicBasarBeChalav mix act = .assur .doraisa := by
        simp [intrinsicBasarBeChalav, hm, hl, hf]
      cases hr : resembledTorahDish mix act with
      | none => simp [hb]
      | some val =>
        rcases val with ⟨r, he, c⟩
        simp [hb, applyMarisAyin]
    | rabbinic_non_fire_livestock hm hl hf hnotben =>
      have hb : intrinsicBasarBeChalav mix act = .assur .derabanan := by
        cases act with
        | cook _ => simp [intrinsicBasarBeChalav, hm, hl, hf]
        | eat _ => simp [intrinsicBasarBeChalav, hm, hl, hf]
        | benefit _ => exact False.elim hnotben
      cases hr : resembledTorahDish mix act with
      | none => simp [hb]
      | some val =>
        rcases val with ⟨r, he, c⟩
        simp [hb, applyMarisAyin]
    | rabbinic_milk_with_livestock hm hl hnotben =>
      have hb : intrinsicBasarBeChalav mix act = .assur .derabanan := by
        cases act with
        | cook _ => simp [intrinsicBasarBeChalav, hm, hl]
        | eat _ => simp [intrinsicBasarBeChalav, hm, hl]
        | benefit _ => exact False.elim hnotben
      cases hr : resembledTorahDish mix act with
      | none => simp [hb]
      | some val =>
        rcases val with ⟨r, he, c⟩
        simp [hb, applyMarisAyin]
    | rabbinic_chayah_milk_eat hm hl heat =>
      rcases heat with ⟨s, rfl⟩
      have hb : intrinsicBasarBeChalav mix (.eat s) = .assur .derabanan := by
        simp [intrinsicBasarBeChalav, hm, hl]
      cases hr : resembledTorahDish mix (.eat s) with
      | none => simp [hb]
      | some val =>
        rcases val with ⟨r, he, c⟩
        simp [hb, applyMarisAyin]
    | rabbinic_meat_eat hm hlne heat =>
      rcases heat with ⟨s, rfl⟩
      have hb : intrinsicBasarBeChalav mix (.eat s) = .assur .derabanan := by
        cases hl : classifyMilk mix.liquid with
        | nonMilk => exact False.elim (hlne hl)
        | torahMilk => simp [intrinsicBasarBeChalav, hm, hl]
        | rabbinicMilk => simp [intrinsicBasarBeChalav, hm, hl]
        | chayahMilk => simp [intrinsicBasarBeChalav, hm, hl]
      cases hr : resembledTorahDish mix (.eat s) with
      | none => simp [hb]
      | some val =>
        rcases val with ⟨r, he, c⟩
        simp [hb, applyMarisAyin]
    | maris_ayin_rule resembled hekerEff cite t' hb hr hma =>
      simp [hb, hr, hma]

/-! ## 6. Full Multi-Issur Psak & Posek Spectrum Mapper -/

/-- **Full Combined Psak**: Evaluates BOTH baseline kashrus (*Ma'achalos Asuros* &
*Dam*) AND Siman 87 (*Basar B'Chalav* + *Mar'is Ayin*) and merges them safely via
`combineVerdicts` with complete citation receipts! -/
def evalFullPsak
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction) : PsakResult :=
  combineVerdicts (evalBasicKashrus mix act ++ [evalBasarBeChalavVerdict mix act])

/-- Evaluate a `FoodMixture` and `MixtureAction` under a specific `Shita87` bundle. -/
def evalFullPsakWithShita (s : Shita87) (mix : FoodMixture) (act : MixtureAction) : PsakResult :=
  letI := s.marisOnDerabanan
  letI := s.marisOnTemeah
  letI := s.maleMilk
  letI := s.rawWhey
  letI := s.stomachMilk
  evalFullPsak mix act

/-- Evaluate a `FoodMixture` and `MixtureAction` for a `NamedPosek`. -/
def evalFullPsakForPosek (p : NamedPosek) (mix : FoodMixture) (act : MixtureAction) : PsakResult :=
  evalFullPsakWithShita p.shita87 mix act

/-- All registered *Poskim* in our Siman 87 spectrum registry. -/
def allNamedPoskim : List NamedPosek :=
  [.rambamRif, .mechaber, .tosafosRosh, .rema]

/-- Returns all named *Poskim* in our registry who rule fully `MUTAR` on `(mix, act)`. -/
def poskimWhoPermit (mix : FoodMixture) (act : MixtureAction) : List NamedPosek :=
  allNamedPoskim.filter (fun p => (evalFullPsakForPosek p mix act).ruling.isPermitted)

/-- Returns all named *Poskim* in our registry who forbid `(mix, act)`. -/
def poskimWhoForbid (mix : FoodMixture) (act : MixtureAction) : List NamedPosek :=
  allNamedPoskim.filter (fun p => !(evalFullPsakForPosek p mix act).ruling.isPermitted)

/-! ### Dispute-Driven Resolution (`evalResolution`) & Universal *L'Kuli Alma* Proof -/

def disputeMarisAyinOnDerabanan : DisputeMeta :=
  { id           := "Core.marisAyinOnDerabanan"
    title        := "Mar'is Ayin on D'Rabbanan Prohibitions"
    source       := "Rema YD 87:3 & Nosei Keilim"
    trueLabel    := "Mar'is Ayin applies even when resembled case is D'Rabbanan"
    trueAnchors  := ["Stringent meta-rule (Yeish Mar'is Ayin b'Derabanan)"]
    falseLabel   := "Ein Mar'is Ayin b'Derabanan (no Mar'is Ayin for Rabbinic cases)"
    falseAnchors := ["Rema (YD 87:3)", "Shach", "Pri Chadash"] }

def disputeMarisAyinOnTemeah : DisputeMeta :=
  { id           := "YD87:4.marisAyinOnTemeah"
    title        := "Cooking Non-Kosher Meat/Milk L'Chatchila (Mar'is Ayin)"
    source       := "SA YD 87:3 vs. Rema YD 87:4"
    trueLabel    := "Forbidden l'chatchila due to Mar'is Ayin (kal v'chomer from human milk)"
    trueAnchors  := ["Rema (YD 87:4)"]
    falseLabel   := "Permitted to cook (no Basar B'Chalav and no Mar'is Ayin)"
    falseAnchors := ["Mechaber (SA 87:3)", "Rambam/Rif", "Tosafos/Rosh"] }

def disputeMaleAnimalMilk : DisputeMeta :=
  { id           := "YD87:6.maleAnimalMilk"
    title        := "Male Animal Milk (Chalav Zachar)"
    source       := "SA & Rema YD 87:6"
    trueLabel    := "Treated as Rabbinic milk (patur aval assur D'Rabbanan)"
    trueAnchors  := ["Mechaber (SA 87:6)", "Rambam/Rif", "Tosafos/Rosh"]
    falseLabel   := "Not halachic milk at all (mutar even to eat)"
    falseAnchors := ["Rema (YD 87:6 Yesh Omrim)"] }

def disputeRawWhey : DisputeMeta :=
  { id           := "YD87:8.rawWheyNesiuvai"
    title        := "Raw First-Drainage Cheese Whey (Nesiuvai d'Chalva)"
    source       := "SA YD 87:8 (Yesh Mi She'omer)"
    trueLabel    := "Torah-tier milk (Assur D'Oraisa)"
    trueAnchors  := ["Mechaber (SA 87:8)", "Tosafos/Rosh", "Rema"]
    falseLabel   := "Rabbinic-tier milk (Assur D'Rabbanan)"
    falseAnchors := ["Rambam/Rif"] }

def disputeLiquidStomachMilk : DisputeMeta :=
  { id           := "YD87:9.liquidStomachMilk"
    title        := "Liquid Milk Found in Slaughtered Animal's Stomach (Tzalul)"
    source       := "SA & Rema YD 87:9"
    trueLabel    := "Assur D'Rabbanan"
    trueAnchors  := ["Tosafos/Rosh", "Rema (YD 87:9)"]
    falseLabel   := "Not halachic milk (mutar)"
    falseAnchors := ["Mechaber (SA 87:9)", "Rambam/Rif"] }

/-- Map a `Shita87` bundle to a dispute valuation function `String → Bool`. -/
def Shita87.toValuation (s : Shita87) (id : String) : Bool :=
  if id == disputeMarisAyinOnDerabanan.id then s.marisOnDerabanan.appliesOnDerabanan
  else if id == disputeMarisAyinOnTemeah.id then s.marisOnTemeah.forbidsCookingLchatchila
  else if id == disputeMaleAnimalMilk.id then s.maleMilk.isRabbinicMilk
  else if id == disputeRawWhey.id then s.rawWhey.isDoraisa
  else if id == disputeLiquidStomachMilk.id then s.stomachMilk.forbidsLiquidStomachMilk
  else false

/-- Lazily query ONLY the single milk *machlokes* axis (0 or 1 axis!) relevant
to `liq`, matching exhaustively over `MilkSubstance` and `AnimalKind`. -/
def askMilkShita (liq : MilkSubstance) :
    DisputeTree (MaleAnimalMilkRule × RawWheyRule × LiquidStomachMilkRule) :=
  match liq with
  | .rawWheyNesiuvai => do
    let b ← DisputeTree.ask disputeRawWhey
    pure (⟨true⟩, ⟨b⟩, ⟨false⟩)
  | .maleAnimalMilk (.behemahTehorah _) => do
    let b ← DisputeTree.ask disputeMaleAnimalMilk
    pure (⟨b⟩, ⟨true⟩, ⟨false⟩)
  | .stomachMilkTzalul => do
    let b ← DisputeTree.ask disputeLiquidStomachMilk
    pure (⟨true⟩, ⟨true⟩, ⟨b⟩)
  | .liveAnimalMilk (.behemahTehorah _) _
  | .liveAnimalMilk .chayahTehorah _
  | .liveAnimalMilk .behemahTemeah _
  | .liveAnimalMilk .ofTahor _
  | .liveAnimalMilk .dagTahor _
  | .liveAnimalMilk .chagavTahor _
  | .liveAnimalMilk .human _
  | .deadAnimalMilk (.behemahTehorah _)
  | .deadAnimalMilk .chayahTehorah
  | .deadAnimalMilk .behemahTemeah
  | .deadAnimalMilk .ofTahor
  | .deadAnimalMilk .dagTahor
  | .deadAnimalMilk .chagavTahor
  | .deadAnimalMilk .human
  | .boiledClearWheyWater
  | .maleAnimalMilk .chayahTehorah
  | .maleAnimalMilk .behemahTemeah
  | .maleAnimalMilk .ofTahor
  | .maleAnimalMilk .dagTahor
  | .maleAnimalMilk .chagavTahor
  | .maleAnimalMilk .human
  | .stomachMilkKarush
  | .pareveSubstitute =>
    pure (⟨true⟩, ⟨true⟩, ⟨false⟩)

/-- Whether evaluating `resembledTorahDish mix act` actually consults
`MarisAyinOnTemeahRule` (true only for *l'chatchila* cooking of non-kosher
milk or non-kosher flesh with kosher milk). -/
private def consultsMarisAyinOnTemeah (mix : FoodMixture) (act : MixtureAction) : Bool :=
  match mix.ctx with
  | .bdieved => false
  | .lchatchila =>
    match act with
    | .eat _ | .benefit _ => false
    | .cook _ =>
      match mix.liquid with
      | .liveAnimalMilk .behemahTemeah _
      | .deadAnimalMilk .behemahTemeah
      | .maleAnimalMilk .behemahTemeah => true
      | .liveAnimalMilk (.behemahTehorah _) _
      | .rawWheyNesiuvai =>
        mix.meat.kind == .behemahTemeah && mix.meat.part == .flesh
      | .liveAnimalMilk .chayahTehorah _
      | .liveAnimalMilk .ofTahor _
      | .liveAnimalMilk .dagTahor _
      | .liveAnimalMilk .chagavTahor _
      | .liveAnimalMilk .human _
      | .deadAnimalMilk (.behemahTehorah _)
      | .deadAnimalMilk .chayahTehorah
      | .deadAnimalMilk .ofTahor
      | .deadAnimalMilk .dagTahor
      | .deadAnimalMilk .chagavTahor
      | .deadAnimalMilk .human
      | .maleAnimalMilk (.behemahTehorah _)
      | .maleAnimalMilk .chayahTehorah
      | .maleAnimalMilk .ofTahor
      | .maleAnimalMilk .dagTahor
      | .maleAnimalMilk .chagavTahor
      | .maleAnimalMilk .human
      | .boiledClearWheyWater
      | .stomachMilkTzalul
      | .stomachMilkKarush
      | .pareveSubstitute => false

/-- Trace-guided `DisputeTree` evaluator for Siman 87 (*Basar B'Chalav* + *Mar'is Ayin*).
Queries ONLY the atomic *machlokes* axis(es) actually reached by control flow:
0 axes on settled cases (standard beef+milk, pork+milk eating/hana'ah, chicken+milk,
fish, eggs), and 1 axis on contested cases — completely eliminating $O(2^N)$
`allShita87Configs` enumeration! -/
def evalBasarBeChalavVerdictTree (mix : FoodMixture) (act : MixtureAction) :
    DisputeTree ScopedVerdict := do
  let mws ← askMilkShita mix.liquid
  letI := mws.1
  letI := mws.2.1
  letI := mws.2.2
  let base := intrinsicBasarBeChalav mix act
  match base with
  | .assur tier =>
    pure (.applies .basarBeChalav tier (intrinsicCitation mix act (.assur tier)))
  | .mutar => do
    let tem ←
      if consultsMarisAyinOnTemeah mix act then do
        let b ← DisputeTree.ask disputeMarisAyinOnTemeah
        pure (MarisAyinOnTemeahRule.mk b)
      else
        pure (MarisAyinOnTemeahRule.mk false)
    letI := tem
    match resembledTorahDish mix act with
    | none =>
      pure (.notApplicable .basarBeChalav (intrinsicCitation mix act .mutar))
    | some (resembled, hekerEff, cite) => do
      let maRule ←
        match resembled with
        | .assur .derabanan => do
          let b ← DisputeTree.ask disputeMarisAyinOnDerabanan
          pure (MarisAyinOnDerabananRule.mk b)
        | .assur .doraisa | .mutar =>
          pure (MarisAyinOnDerabananRule.mk false)
      letI := maRule
      match applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff with
      | .mutar =>
        pure (.notApplicable .marisAyin
          ⟨cite.source, "Mar'is Ayin does not prohibit here (Heker present or resembled case is not D'Oraisa)"⟩)
      | .assur tier =>
        pure (.applies .marisAyin tier cite)

private theorem askMilkShita_eval_rawWhey (v : String → Bool) :
    (askMilkShita .rawWheyNesiuvai).eval v = (⟨true⟩, ⟨v disputeRawWhey.id⟩, ⟨false⟩) := by
  simp [askMilkShita, Bind.bind, Pure.pure]

private theorem askMilkShita_eval_maleMilk (s : KosherLivestock) (v : String → Bool) :
    (askMilkShita (.maleAnimalMilk (.behemahTehorah s))).eval v =
      (⟨v disputeMaleAnimalMilk.id⟩, ⟨true⟩, ⟨false⟩) := by
  simp [askMilkShita, Bind.bind, Pure.pure]

private theorem askMilkShita_eval_stomachMilk (v : String → Bool) :
    (askMilkShita .stomachMilkTzalul).eval v =
      (⟨true⟩, ⟨true⟩, ⟨v disputeLiquidStomachMilk.id⟩) := by
  simp [askMilkShita, Bind.bind, Pure.pure]

private theorem classifyMilk_askMilkShita (liq : MilkSubstance) (v : String → Bool) :
    @classifyMilk
      ((askMilkShita liq).eval v).1
      ((askMilkShita liq).eval v).2.1
      ((askMilkShita liq).eval v).2.2
      liq =
    @classifyMilk
      ⟨v disputeMaleAnimalMilk.id⟩
      ⟨v disputeRawWhey.id⟩
      ⟨v disputeLiquidStomachMilk.id⟩
      liq := by
  cases liq with
  | liveAnimalMilk src _ | deadAnimalMilk src =>
    cases src <;> rfl
  | maleAnimalMilk src =>
    cases src with
    | behemahTehorah s =>
      rw [askMilkShita_eval_maleMilk]; rfl
    | chayahTehorah | behemahTemeah | ofTahor | dagTahor | chagavTahor | human =>
      rfl
  | rawWheyNesiuvai =>
    rw [askMilkShita_eval_rawWhey]; rfl
  | stomachMilkTzalul =>
    rw [askMilkShita_eval_stomachMilk]; rfl
  | boiledClearWheyWater | stomachMilkKarush | pareveSubstitute =>
    rfl

private theorem intrinsicBasarBeChalav_askMilkShita
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool) :
    @intrinsicBasarBeChalav
      ((askMilkShita mix.liquid).eval v).1
      ((askMilkShita mix.liquid).eval v).2.1
      ((askMilkShita mix.liquid).eval v).2.2
      mix act =
    @intrinsicBasarBeChalav
      ⟨v disputeMaleAnimalMilk.id⟩
      ⟨v disputeRawWhey.id⟩
      ⟨v disputeLiquidStomachMilk.id⟩
      mix act := by
  simp only [intrinsicBasarBeChalav, classifyMilk_askMilkShita]

private theorem intrinsicCitation_askMilkShita
    (mix : FoodMixture) (act : MixtureAction) (r : Ruling) (v : String → Bool) :
    @intrinsicCitation
      ((askMilkShita mix.liquid).eval v).1
      ((askMilkShita mix.liquid).eval v).2.1
      ((askMilkShita mix.liquid).eval v).2.2
      mix act r =
    @intrinsicCitation
      ⟨v disputeMaleAnimalMilk.id⟩
      ⟨v disputeRawWhey.id⟩
      ⟨v disputeLiquidStomachMilk.id⟩
      mix act r := by
  cases r with
  | assur t =>
    cases t <;> rfl
  | mutar =>
    rcases mix with ⟨meat, liq, heker, ctx⟩
    cases liq with
    | liveAnimalMilk src _ | deadAnimalMilk src =>
      cases src <;> rfl
    | maleAnimalMilk src =>
      cases src with
      | behemahTehorah s =>
        rw [askMilkShita_eval_maleMilk]; rfl
      | chayahTehorah | behemahTemeah | ofTahor | dagTahor | chagavTahor | human =>
        rfl
    | rawWheyNesiuvai =>
      rw [askMilkShita_eval_rawWhey]; rfl
    | stomachMilkTzalul =>
      rw [askMilkShita_eval_stomachMilk]; rfl
    | boiledClearWheyWater | stomachMilkKarush | pareveSubstitute =>
      rfl

private theorem resembledTorahDish_ask
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool) :
    @resembledTorahDish
      ⟨if consultsMarisAyinOnTemeah mix act then v disputeMarisAyinOnTemeah.id else false⟩
      ((askMilkShita mix.liquid).eval v).1
      ((askMilkShita mix.liquid).eval v).2.1
      ((askMilkShita mix.liquid).eval v).2.2
      mix act =
    @resembledTorahDish
      ⟨v disputeMarisAyinOnTemeah.id⟩
      ⟨v disputeMaleAnimalMilk.id⟩
      ⟨v disputeRawWhey.id⟩
      ⟨v disputeLiquidStomachMilk.id⟩
      mix act := by
  rcases mix with ⟨meat, liq, heker, ctx⟩
  cases ctx with
  | bdieved => rfl
  | lchatchila =>
    cases act with
    | benefit _ =>
      cases liq <;> simp [resembledTorahDish]
    | eat _ =>
      cases liq with
      | pareveSubstitute =>
        simp [resembledTorahDish, intrinsicBasarBeChalav, classifyMilk]
      | liveAnimalMilk src _ =>
        cases src <;> simp [resembledTorahDish, intrinsicBasarBeChalav, classifyMilk]
      | deadAnimalMilk _ | maleAnimalMilk _ | rawWheyNesiuvai
      | boiledClearWheyWater | stomachMilkTzalul | stomachMilkKarush =>
        simp [resembledTorahDish]
    | cook _ =>
      cases liq with
      | pareveSubstitute =>
        simp [resembledTorahDish, intrinsicBasarBeChalav, classifyMilk]
      | rawWheyNesiuvai =>
        rw [askMilkShita_eval_rawWhey]
        simp only [resembledTorahDish, consultsMarisAyinOnTemeah]
        by_cases hk : (meat.kind == .behemahTemeah) = true <;>
        by_cases hp : (meat.part == .flesh) = true <;>
          simp [hk, hp] <;>
          rfl
      | boiledClearWheyWater | stomachMilkTzalul | stomachMilkKarush =>
        simp [resembledTorahDish]
      | liveAnimalMilk src _ =>
        cases src with
        | behemahTehorah _ =>
          simp only [resembledTorahDish, consultsMarisAyinOnTemeah]
          by_cases hk : (meat.kind == .behemahTemeah) = true <;>
          by_cases hp : (meat.part == .flesh) = true <;>
            simp [hk, hp, intrinsicBasarBeChalav, classifyMilk]
        | behemahTemeah =>
          simp [resembledTorahDish, consultsMarisAyinOnTemeah, intrinsicBasarBeChalav, classifyMilk]
        | human =>
          simp [resembledTorahDish, intrinsicBasarBeChalav, classifyMilk]
        | chayahTehorah | ofTahor | dagTahor | chagavTahor =>
          simp [resembledTorahDish]
      | deadAnimalMilk src | maleAnimalMilk src =>
        cases src with
        | behemahTemeah =>
          simp [resembledTorahDish, consultsMarisAyinOnTemeah, intrinsicBasarBeChalav, classifyMilk]
        | behemahTehorah _ | chayahTehorah | ofTahor | dagTahor | chagavTahor | human =>
          simp [resembledTorahDish]

private theorem resembledTorahDish_ask_false
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool)
    (h : consultsMarisAyinOnTemeah mix act = false) :
    @resembledTorahDish
      ⟨false⟩
      ((askMilkShita mix.liquid).eval v).1
      ((askMilkShita mix.liquid).eval v).2.1
      ((askMilkShita mix.liquid).eval v).2.2
      mix act =
    @resembledTorahDish
      ⟨v disputeMarisAyinOnTemeah.id⟩
      ⟨v disputeMaleAnimalMilk.id⟩
      ⟨v disputeRawWhey.id⟩
      ⟨v disputeLiquidStomachMilk.id⟩
      mix act := by
  have hr := resembledTorahDish_ask mix act v
  rw [h] at hr
  exact hr

private theorem resembledTorahDish_ask_true
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool)
    (h : consultsMarisAyinOnTemeah mix act = true) :
    @resembledTorahDish
      ⟨v disputeMarisAyinOnTemeah.id⟩
      ((askMilkShita mix.liquid).eval v).1
      ((askMilkShita mix.liquid).eval v).2.1
      ((askMilkShita mix.liquid).eval v).2.2
      mix act =
    @resembledTorahDish
      ⟨v disputeMarisAyinOnTemeah.id⟩
      ⟨v disputeMaleAnimalMilk.id⟩
      ⟨v disputeRawWhey.id⟩
      ⟨v disputeLiquidStomachMilk.id⟩
      mix act := by
  have hr := resembledTorahDish_ask mix act v
  rw [h] at hr
  exact hr

/-- **Exact Trace Equivalence Theorem (`Siman87`):**
Evaluating `evalBasarBeChalavVerdictTree mix act` under ANY valuation `v` yields
the EXACT same `ScopedVerdict` as `evalBasarBeChalavVerdict mix act` under the
corresponding 5 typeclass instances! -/
theorem evalBasarBeChalavVerdictTree_eval
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool) :
    (evalBasarBeChalavVerdictTree mix act).eval v =
      @evalBasarBeChalavVerdict
        ⟨v disputeMarisAyinOnDerabanan.id⟩
        ⟨v disputeMarisAyinOnTemeah.id⟩
        ⟨v disputeMaleAnimalMilk.id⟩
        ⟨v disputeRawWhey.id⟩
        ⟨v disputeLiquidStomachMilk.id⟩
        mix act := by
  unfold evalBasarBeChalavVerdictTree evalBasarBeChalavVerdict
  simp only [Bind.bind, Pure.pure, DisputeTree.eval_bind]
  have h_intr := intrinsicBasarBeChalav_askMilkShita mix act v
  have h_cite := intrinsicCitation_askMilkShita mix act
  rw [h_intr]
  cases hbase : @intrinsicBasarBeChalav
      ⟨v disputeMaleAnimalMilk.id⟩
      ⟨v disputeRawWhey.id⟩
      ⟨v disputeLiquidStomachMilk.id⟩
      mix act with
  | assur tier =>
    simp only [DisputeTree.eval_leaf, h_cite (.assur tier)]
  | mutar =>
    cases htem : consultsMarisAyinOnTemeah mix act
    · simp only [Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_bind]
      rw [DisputeTree.eval_leaf, resembledTorahDish_ask_false mix act v htem]
      cases hre : @resembledTorahDish
          ⟨v disputeMarisAyinOnTemeah.id⟩
          ⟨v disputeMaleAnimalMilk.id⟩
          ⟨v disputeRawWhey.id⟩
          ⟨v disputeLiquidStomachMilk.id⟩
          mix act with
      | none =>
        simp only [DisputeTree.eval_leaf, h_cite .mutar]
      | some val =>
        rcases val with ⟨resembled, hekerEff, cite⟩
        cases resembled with
        | mutar => simp [applyMarisAyin]
        | assur t =>
          cases t with
          | doraisa =>
            cases mix.hasHeker <;> cases hekerEff <;> simp [applyMarisAyin]
          | derabanan =>
            simp only [DisputeTree.eval_bind, DisputeTree.eval_ask]
            rw [DisputeTree.eval_leaf]
            cases @applyMarisAyin ⟨v disputeMarisAyinOnDerabanan.id⟩ .mutar (some (.assur .derabanan)) mix.hasHeker hekerEff <;> rfl
    · simp only [↓reduceIte, DisputeTree.eval_bind, DisputeTree.eval_ask]
      rw [DisputeTree.eval_leaf, resembledTorahDish_ask_true mix act v htem]
      cases hre : @resembledTorahDish
          ⟨v disputeMarisAyinOnTemeah.id⟩
          ⟨v disputeMaleAnimalMilk.id⟩
          ⟨v disputeRawWhey.id⟩
          ⟨v disputeLiquidStomachMilk.id⟩
          mix act with
      | none =>
        simp only [DisputeTree.eval_leaf, h_cite .mutar]
      | some val =>
        rcases val with ⟨resembled, hekerEff, cite⟩
        cases resembled with
        | mutar => simp [applyMarisAyin]
        | assur t =>
          cases t with
          | doraisa =>
            cases mix.hasHeker <;> cases hekerEff <;> simp [applyMarisAyin]
          | derabanan =>
            simp only [DisputeTree.eval_bind, DisputeTree.eval_ask]
            rw [DisputeTree.eval_leaf]
            cases @applyMarisAyin ⟨v disputeMarisAyinOnDerabanan.id⟩ .mutar (some (.assur .derabanan)) mix.hasHeker hekerEff <;> rfl

/-- Trace-guided multi-issur `DisputeTree` combining `BasicKashrus` + `Siman87`. -/
def evalFullPsakTree (mix : FoodMixture) (act : MixtureAction) : DisputeTree PsakResult :=
  combineVerdictTrees
    ((evalBasicKashrus mix act).map DisputeTree.leaf ++ [evalBasarBeChalavVerdictTree mix act])

theorem evalFullPsakTree_eval_outcomeKey
    (s : Shita87) (mix : FoodMixture) (act : MixtureAction) :
    ((evalFullPsakTree mix act).eval s.toValuation).outcomeKey =
    (evalFullPsakWithShita s mix act).outcomeKey := by
  rcases s with ⟨⟨b1⟩, ⟨b2⟩, ⟨b3⟩, ⟨b4⟩, ⟨b5⟩⟩
  unfold evalFullPsakTree evalFullPsakWithShita evalFullPsak
  rw [combineVerdictTrees_eval_outcomeKey]
  have h1 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation disputeMarisAyinOnDerabanan.id = b1 := rfl
  have h2 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation disputeMarisAyinOnTemeah.id = b2 := rfl
  have h3 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation disputeMaleAnimalMilk.id = b3 := rfl
  have h4 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation disputeRawWhey.id = b4 := rfl
  have h5 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation disputeLiquidStomachMilk.id = b5 := rfl
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
             Function.comp_def, DisputeTree.eval_leaf, List.map_id',
             evalBasarBeChalavVerdictTree_eval]
  rw [h1, h2, h3, h4, h5]

/-- **Primary Dispute-Driven Query API (Trace-Guided `DisputeTree`):**
Returns a uniform `HalachicResolution` with ZERO `allConfigs` enumeration:
- If **no dispute** affects `(mix, act)` → `activeDisputes = []` and `positions`
  contains **1 unconditional entry** (*L'Kuli Alma*).
- If **1+ disputes** affect `(mix, act)` → `activeDisputes` names ONLY the
  sensitive dispute(s) reached on this path, with canonical anchor *Poskim*
  and full se'if-level receipts! -/
def evalResolution (mix : FoodMixture) (act : MixtureAction) : HalachicResolution :=
  (evalFullPsakTree mix act).toResolution

/-- **Universal *L'Kuli Alma* Soundness Theorem (Outcome & Boundaries):**
Whenever `evalResolution mix act` is *L'Kuli Alma* (`isKuliAlma = true`),
both `ruling` AND `posekBoundaries` (`outcomeKey`) are mathematically guaranteed
to be IDENTICAL across EVERY possible *shita* configuration `s1, s2 : Shita87`
— proved in 3 lines via `DisputeTree` without enumerating $2^5$ configs! -/
theorem evalResolution_kuliAlma_universal_outcome
    (mix : FoodMixture) (act : MixtureAction)
    (h_kuli : (evalResolution mix act).isKuliAlma = true)
    (s1 s2 : Shita87) :
    (evalFullPsakWithShita s1 mix act).outcomeKey =
    (evalFullPsakWithShita s2 mix act).outcomeKey := by
  rw [← evalFullPsakTree_eval_outcomeKey s1 mix act,
      ← evalFullPsakTree_eval_outcomeKey s2 mix act]
  exact DisputeTree.toResolution_kuliAlma_universal_outcome
    (evalFullPsakTree mix act) h_kuli s1.toValuation s2.toValuation

/-- **Universal *L'Kuli Alma* Soundness Theorem:**
Whenever `evalResolution mix act` is *L'Kuli Alma* (`isKuliAlma = true`),
the ruling is mathematically guaranteed to be IDENTICAL across EVERY possible
*shita* configuration `s1, s2 : Shita87` — not just a sample of named *Poskim*! -/
theorem evalResolution_kuliAlma_universal
    (mix : FoodMixture) (act : MixtureAction)
    (h_kuli : (evalResolution mix act).isKuliAlma = true)
    (s1 s2 : Shita87) :
    (evalFullPsakWithShita s1 mix act).ruling =
    (evalFullPsakWithShita s2 mix act).ruling :=
  congrArg Prod.fst (evalResolution_kuliAlma_universal_outcome mix act h_kuli s1 s2)

/-- SA YD 87:5: Unfinished yolk-only egg requires NO waiting before dairy! -/
def requiresWaitBeforeDairy : MeatPortion → Bool
  | ⟨.behemahTehorah _, .flesh⟩       => true
  | ⟨.behemahTehorah _, .shalilFetus⟩ => true
  | ⟨.chayahTehorah, .flesh⟩          => true
  | ⟨.ofTahor, .flesh⟩                => true
  | _                                 => false

/-! ## 7. Se'if 10 & Se'if 11: Rennet, Exact 60× Arithmetic & *Posek* Boundary -/

inductive CheeseRennet where
  | stomachMilkSaltedCurdledKarush  -- 87:10: *Karush* (pirsha) -> mutar
  | stomachMilkSaltedLiquidTzalul   -- 87:10: *Tzalul* salted -> needs 60x
  | kosherStomachSkinOrHaKeivah     -- 87:11: Kosher *ma'amid* -> nullified in 60x
  | forbiddenStomachSkinNeveilah    -- 87:11: Intrinsically forbidden *ma'amid* -> lo batel unless *Zeh V'Zeh Gorem*
  deriving DecidableEq, Repr

/-- Exact-volume evaluation of cheese rennet *b'dieved* (SA YD 87:10–11):
- Uses exact `Nat` volumes (`milkVol`, `rennetVol`) for 60× *Bitul*.
- When `forbiddenStomachSkinNeveilah` acts alongside a permitted coagulant
  (`hasPermittedCoagulantAlso = true`), `permittedAloneSufficient : Epistemic`
  models the classic *Shach* vs. *Taz* (YD 87:11) boundary:
  - `.vadaiTrue`  + 60× → *Zeh V'Zeh Gorem* permits *b'dieved* (Rema 87:11).
  - `.vadaiFalse` → permitted coagulant could not set the cheese alone; *neveilah* is the true *ma'amid* → *Assur D'Oraisa*.
  - `.safek`      → returns `ScopedVerdict.needsPosek` (*Asei Lecha Rav*!). -/
def evalSiman87CheeseRennetBdieved
    (rennet : CheeseRennet)
    (milkVol rennetVol : Nat)
    (hasPermittedCoagulantAlso : Bool)
    (permittedAloneSufficient : Epistemic := .vadaiTrue) : ScopedVerdict :=
  match rennet with
  | .stomachMilkSaltedCurdledKarush =>
    .notApplicable .basarBeChalav
      ⟨"SA YD 87:10", "Curdled stomach milk (karush) is mere pirsha; permitted even without 60x"⟩
  | .stomachMilkSaltedLiquidTzalul =>
    if hasSixtyFold milkVol rennetVol then
      .notApplicable .basarBeChalav
        ⟨"SA YD 87:10", "Salted liquid stomach milk is nullified in 60x milk"⟩
    else
      .applies .basarBeChalav .derabanan
        ⟨"SA YD 87:10", "Salted liquid stomach milk without 60x forbids the cheese D'Rabbanan"⟩
  | .kosherStomachSkinOrHaKeivah =>
    match applyMaamidAndBitul false true hasPermittedCoagulantAlso milkVol rennetVol .derabanan with
    | .mutar =>
      .notApplicable .basarBeChalav
        ⟨"SA YD 87:11", "Kosher stomach skin is not intrinsically forbidden, so it is nullified in 60x"⟩
    | .assur tier =>
      .applies .basarBeChalav tier
        ⟨"SA YD 87:11", "Kosher stomach skin without 60x imparts meat taste to the cheese"⟩
  | .forbiddenStomachSkinNeveilah =>
    if hasPermittedCoagulantAlso then
      match permittedAloneSufficient with
      | .vadaiTrue =>
        match applyMaamidAndBitul true true true milkVol rennetVol .doraisa with
        | .mutar =>
          .notApplicable .maachalosAsuros
            ⟨"Rema YD 87:11", "Zeh V'Zeh Gorem with independently sufficient permitted coagulant restores 60x bitul b'dieved"⟩
        | .assur tier =>
          .applies .maachalosAsuros tier
            ⟨"Rema YD 87:11", "Even with Zeh V'Zeh Gorem, fewer than 60x permitted volume forbids the cheese"⟩
      | .vadaiFalse =>
        .applies .maachalosAsuros .doraisa
          ⟨"SA & Shach YD 87:11", "Permitted coagulant could not set the cheese alone; forbidden neveilah skin remains active Ma'amid (lo batel)"⟩
      | .safek =>
        if rennetVol == 0 then
          .notApplicable .maachalosAsuros ⟨"SA YD 87:11", "Zero forbidden rennet volume"⟩
        else if !hasSixtyFold milkVol rennetVol then
          .applies .maachalosAsuros .doraisa
            ⟨"Rema YD 87:11", "Fewer than 60x milk against forbidden rennet: Assur D'Oraisa regardless of Zeh V'Zeh Gorem"⟩
        else
          .needsPosek .maachalosAsuros (.assur .doraisa)
            "60x milk is present, but it is uncertain whether the permitted coagulant alone could set the cheese (Shach vs. Taz YD 87:11; Hefsed Merubah) — fail-safe D'Oraisa unless a Posek rules leniently."
            ⟨"Shach & Taz YD 87:11", "Open boundary on Zeh V'Zeh Gorem when permitted coagulant sufficiency is uncertain"⟩
    else
      match applyMaamidAndBitul true true false milkVol rennetVol .doraisa with
      | .mutar =>
        .notApplicable .maachalosAsuros ⟨"SA YD 87:11", "Zero forbidden rennet volume"⟩
      | .assur tier =>
        .applies .maachalosAsuros tier
          ⟨"SA YD 87:11", "Intrinsically forbidden sole Ma'amid (neveilah stomach skin) is never nullified even in 1000x"⟩

/-! ## 8. Structural & Halachic Verification Theorems -/

/-- **Safety Theorem (Fixes v1 Pork-in-Milk Bug!):**
For ANY combination of all 5 halachic rule typeclasses, eating pork cooked in
kosher milk is ALWAYS `ASSUR (D'Oraisa)` under `evalFullPsak` — even though
*Basar B'Chalav* itself is `.notApplicable`! Meanwhile, deriving *hana'ah* from
it is `MUTAR` (SA YD 87:3). -/
theorem pork_cooked_in_milk_eat_always_doraisa_and_hanaah_mutar
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (s : KosherLivestock) (mom heker : Bool) (ctx : RulingContext) :
    let mix : FoodMixture :=
      ⟨⟨.behemahTemeah, .flesh⟩, .liveAnimalMilk (.behemahTehorah s) mom, heker, ctx⟩
    (evalFullPsak mix (.eat (.cooked .fire))).ruling = .assur .doraisa ∧
    (evalFullPsak mix (.benefit (.cooked .fire))).ruling = .mutar := by
  intro mix
  constructor
  · apply combineVerdicts_preserves_doraisa _ .maachalosAsuros
      ⟨"Vayikra 11 / SA YD 79", "Flesh/parts of a non-kosher animal are Assur D'Oraisa to eat"⟩
    simp [evalBasicKashrus, evalMeatBasicKashrus, mix]
  · cases ctx <;>
      simp [evalFullPsak, evalBasicKashrus, evalMeatBasicKashrus, evalMilkBasicKashrus,
            evalBasarBeChalavVerdict, intrinsicBasarBeChalav, classifyMeat, classifyMilk,
            resembledTorahDish, combineVerdicts, Ruling.combine, ScopedVerdict.floorRuling, mix]

/-- **Safety Theorem (Fixes v1 Blood-in-Milk Bug!):**
Eating beef blood cooked in kosher milk is ALWAYS `ASSUR (D'Oraisa)` (Kares,
from *Dam*), while deriving *hana'ah* is `MUTAR` (SA YD 87:6). -/
theorem blood_cooked_in_milk_eat_always_doraisa_and_hanaah_mutar
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (s1 s2 : KosherLivestock) (mom heker : Bool) (ctx : RulingContext) :
    let mix : FoodMixture :=
      ⟨⟨.behemahTehorah s1, .blood⟩, .liveAnimalMilk (.behemahTehorah s2) mom, heker, ctx⟩
    (evalFullPsak mix (.eat (.cooked .fire))).ruling = .assur .doraisa ∧
    (evalFullPsak mix (.benefit (.cooked .fire))).ruling = .mutar := by
  intro mix
  constructor
  · apply combineVerdicts_preserves_doraisa _ .dam
      ⟨"Vayikra 17:10 / SA YD 66:1", "Blood of beast, wild animal, or bird is Assur D'Oraisa (Kares) to eat"⟩
    simp [evalBasicKashrus, evalMeatBasicKashrus, mix]
  · cases ctx <;>
      simp [evalFullPsak, evalBasicKashrus, evalMeatBasicKashrus, evalMilkBasicKashrus,
            evalBasarBeChalavVerdict, intrinsicBasarBeChalav, classifyMeat, classifyMilk,
            resembledTorahDish, combineVerdicts, Ruling.combine, ScopedVerdict.floorRuling, mix]

/-- **Rema 87:1 Universal Invariant:**
Across EVERY possible `FoodMixture`, `MixtureState`, and *machlokes* setting,
whenever eating a mixture is NOT *Basar B'Chalav D'Oraisa*, deriving *hana'ah*
from it is permitted (`intrinsicBasarBeChalav mix (.benefit st) = .mutar`). -/
theorem rema_87_1_non_doraisa_permitted_in_hanaah
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (st : MixtureState)
    (h_not_doraisa : intrinsicBasarBeChalav mix (.eat st) ≠ .assur .doraisa) :
    intrinsicBasarBeChalav mix (.benefit st) = .mutar := by
  unfold intrinsicBasarBeChalav at *
  cases hm : classifyMeat mix.meat <;> cases hl : classifyMilk mix.liquid <;>
    simp only [hm, hl] at *
  · cases st with
    | cold => rfl
    | cooked m =>
      cases m with
      | fire => exact False.elim (h_not_doraisa rfl)
      | smoked => rfl
      | hotSprings => rfl
  all_goals rfl

/-- **87:2 Livestock & Mother's Milk Invariance:**
Cattle, sheep, goat, and whether milk is from the animal's own mother never alter
the *Basar B'Chalav* ruling. -/
theorem seif_87_2_invariance
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (s1 s2 s3 s4 : KosherLivestock)
    (heker : Bool) (ctx : RulingContext) (act : MixtureAction) :
    evalBasarBeChalavRuling ⟨⟨.behemahTehorah s1, .flesh⟩, .liveAnimalMilk (.behemahTehorah s3) true, heker, ctx⟩ act =
    evalBasarBeChalavRuling ⟨⟨.behemahTehorah s2, .flesh⟩, .liveAnimalMilk (.behemahTehorah s4) false, heker, ctx⟩ act := by
  cases ctx <;> cases act <;>
    simp [evalBasarBeChalavRuling, intrinsicBasarBeChalav, classifyMeat, classifyMilk, resembledTorahDish]

/-- **87:3 & 87:4 Spectrum Check (*Shach* s.k. 6):**
Cooking beef in non-kosher milk *l'chatchila*: permitted by `[rambamRif, mechaber, tosafosRosh]`,
forbidden only by `rema`; *b'dieved* all 4 permit; cooking poultry in non-kosher milk
is permitted by all 4! -/
theorem seif_87_3_vs_rema_87_4_spectrum (s : KosherLivestock) :
    poskimWhoPermit ⟨⟨.behemahTehorah s, .flesh⟩, .liveAnimalMilk .behemahTemeah false, false, .lchatchila⟩ (.cook .fire) =
      [.rambamRif, .mechaber, .tosafosRosh] ∧
    poskimWhoPermit ⟨⟨.behemahTehorah s, .flesh⟩, .liveAnimalMilk .behemahTemeah false, false, .bdieved⟩ (.cook .fire) =
      [.rambamRif, .mechaber, .tosafosRosh, .rema] ∧
    poskimWhoPermit ⟨⟨.ofTahor, .flesh⟩, .liveAnimalMilk .behemahTemeah false, false, .lchatchila⟩ (.cook .fire) =
      [.rambamRif, .mechaber, .tosafosRosh, .rema] := by
  cases s <;> decide

/-- **87:3 Rema Almond Milk Cold, Cooked & Cooking + 87:4 Human Milk + Heker Fix:**
1. Eating OR cooking beef in almond milk WITHOUT almonds triggers *Mar'is Ayin*
   (whether cooked or cold).
2. Adding almonds (`hasHeker = true`) resolves almond-milk *Mar'is Ayin* for both cooking and eating.
3. Chicken in almond milk needs NO almonds (under *Ein Mar'is Ayin b'Derabanan*).
4. Cooking beef in human milk *l'chatchila* is STILL forbidden even with `hasHeker = true`. -/
theorem seif_87_3_and_4_maris_ayin_fixes (s : KosherLivestock) :
    let beefAlmondNoHeker : FoodMixture := ⟨⟨.behemahTehorah s, .flesh⟩, .pareveSubstitute, false, .lchatchila⟩
    let beefAlmondHeker   : FoodMixture := ⟨⟨.behemahTehorah s, .flesh⟩, .pareveSubstitute, true, .lchatchila⟩
    let chickenAlmond     : FoodMixture := ⟨⟨.ofTahor, .flesh⟩, .pareveSubstitute, false, .lchatchila⟩
    let beefHumanHeker    : FoodMixture := ⟨⟨.behemahTehorah s, .flesh⟩, .liveAnimalMilk .human false, true, .lchatchila⟩
    (evalFullPsakForPosek .rema beefAlmondNoHeker (.cook .fire)).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .rema beefAlmondHeker (.cook .fire)).ruling = .mutar ∧
    (evalFullPsakForPosek .rema beefAlmondNoHeker (.eat (.cooked .fire))).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .rema beefAlmondNoHeker (.eat .cold)).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .rema beefAlmondHeker (.eat (.cooked .fire))).ruling = .mutar ∧
    (evalFullPsakForPosek .rema chickenAlmond (.eat (.cooked .fire))).ruling = .mutar ∧
    (evalFullPsakForPosek .rema beefHumanHeker (.cook .fire)).ruling = .assur .derabanan := by
  cases s <;> decide

/-- **87:5 Unfinished Egg Fix:**
Unfinished yolk-only egg is NOT stricter than chicken itself for cooking (`.cook` is `.mutar`),
is `.assur .derabanan` to eat with milk, and requires NO wait before dairy. -/
theorem seif_87_5_poultry_eggs_consistent (s : KosherLivestock) (mom : Bool) :
    let finishedEgg   : FoodMixture := ⟨⟨.ofTahor, .eggFinished⟩, .liveAnimalMilk (.behemahTehorah s) mom, false, .lchatchila⟩
    let unfinishedEgg : FoodMixture := ⟨⟨.ofTahor, .eggUnfinishedYolkOnly⟩, .liveAnimalMilk (.behemahTehorah s) mom, false, .lchatchila⟩
    (evalFullPsakForPosek .rema finishedEgg (.eat (.cooked .fire))).ruling = .mutar ∧
    (evalFullPsakForPosek .rema unfinishedEgg (.eat (.cooked .fire))).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .rema unfinishedEgg (.cook .fire)).ruling = .mutar ∧
    requiresWaitBeforeDairy ⟨.ofTahor, .eggUnfinishedYolkOnly⟩ = false ∧
    requiresWaitBeforeDairy ⟨.ofTahor, .flesh⟩ = true := by
  cases s <;> cases mom <;> decide

/-- **87:6 Male Animal Milk (*Chalav Zachar*) Machlokes Fix:**
Rema (*yesh omrim*) permits eating beef with male-animal milk, whereas Rambam,
Mechaber, and Tosafos forbid it *D'Rabbanan* (*patur aval assur*). -/
theorem seif_87_6_male_milk_machlokes (s1 s2 : KosherLivestock) :
    poskimWhoPermit ⟨⟨.behemahTehorah s1, .flesh⟩, .maleAnimalMilk (.behemahTehorah s2), false, .bdieved⟩ (.eat (.cooked .fire)) =
      [.rema] := by
  cases s1 <;> cases s2 <;> decide

/-- **87:9 Liquid vs. Curdled Stomach Milk Spectrum:** -/
theorem seif_87_9_stomach_milk_split (s : KosherLivestock) :
    poskimWhoPermit ⟨⟨.behemahTehorah s, .flesh⟩, .stomachMilkTzalul, false, .lchatchila⟩ (.cook .fire) =
      [.rambamRif, .mechaber] ∧
    poskimWhoPermit ⟨⟨.behemahTehorah s, .flesh⟩, .stomachMilkKarush, false, .lchatchila⟩ (.eat (.cooked .fire)) =
      [.rambamRif, .mechaber, .tosafosRosh, .rema] := by
  cases s <;> decide

/-- **87:10–11 Exact-Volume Rennet + *Posek* Boundary Theorems:**
1. Sole *neveilah* rennet forbids even in **1000×** milk volume (for ANY `rennetVol > 0`).
2. Adding an independently sufficient permitted coagulant with `≥ 60×` milk permits *b'dieved*.
3. When permitted coagulant sufficiency is `.safek`, the engine refuses to guess and
   surfaces a `ScopedVerdict.needsPosek` boundary (*Shach* vs. *Taz* YD 87:11). -/
theorem seif_87_11_neveilah_maamid_1000x_still_assur (r : Nat) (h_pos : 0 < r) :
    (evalSiman87CheeseRennetBdieved .forbiddenStomachSkinNeveilah (1000 * r) r false).floorRuling =
      .assur .doraisa := by
  unfold evalSiman87CheeseRennetBdieved
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [sole_assur_maamid_never_nullified (1000 * r) r h_pos .doraisa]
  rfl

theorem seif_87_11_zeh_vezeh_gorem_60x_permits (m r : Nat) (h_60 : m ≥ 60 * r) :
    (evalSiman87CheeseRennetBdieved .forbiddenStomachSkinNeveilah m r true .vadaiTrue).floorRuling =
      .mutar := by
  unfold evalSiman87CheeseRennetBdieved
  simp only [↓reduceIte]
  rw [zeh_vezeh_gorem_restores_bitul true true m r h_60 .doraisa]
  rfl

theorem seif_87_11_uncertain_sufficiency_with_60x_triggers_posek_boundary
    (m r : Nat) (h_pos : 0 < r) (h_60 : m ≥ 60 * r) :
    (combineVerdicts [evalSiman87CheeseRennetBdieved .forbiddenStomachSkinNeveilah m r true .safek]).isFullyFormal =
      false := by
  have h_ne : (r == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have h_sf : hasSixtyFold m r = true := by unfold hasSixtyFold; simp [h_60]
  simp [evalSiman87CheeseRennetBdieved, h_ne, h_sf, combineVerdicts, PsakResult.isFullyFormal]

theorem seif_87_11_uncertain_sufficiency_below_60x_is_formally_doraisa
    (m r : Nat) (h_pos : 0 < r) (h_lt : m < 60 * r) :
    let res := combineVerdicts [evalSiman87CheeseRennetBdieved .forbiddenStomachSkinNeveilah m r true .safek]
    res.ruling = .assur .doraisa ∧ res.isFullyFormal = true := by
  have h_ne : (r == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have h_sf : hasSixtyFold m r = false := below_sixty_fold_fails_bitul m r h_pos h_lt
  simp [evalSiman87CheeseRennetBdieved, h_ne, h_sf, combineVerdicts, PsakResult.isFullyFormal,
        ScopedVerdict.floorRuling, Ruling.combine]

/-- **Tier-Ceiling Invariant (SA YD 87:1):**
Cold eating or cold *hana'ah* NEVER triggers a *Basar B'Chalav D'Oraisa* ruling
under ANY mixture or *shita* combination. -/
theorem cold_mixture_never_basar_bechalav_doraisa
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture) :
    evalBasarBeChalavRuling mix (.eat .cold) ≠ .assur .doraisa ∧
    evalBasarBeChalavRuling mix (.benefit .cold) ≠ .assur .doraisa := by
  have maris_not_dor :
      ∀ (r : Ruling) (hk he : Bool),
        applyMarisAyin .mutar (some r) hk he ≠ .assur .doraisa := by
    intro r hk he
    unfold applyMarisAyin
    cases r with
    | mutar => simp
    | assur t =>
      cases t <;> cases hk <;> cases he <;>
        cases ‹MarisAyinOnDerabananRule›.appliesOnDerabanan <;> simp
  constructor
  · intro h
    have hp := (evalBasarBeChalav_iff_prohibits mix (.eat .cold) .doraisa).mp h
    cases hp with
    | torah_fire_cooked _ _ hf => simp [isFireCookedAction] at hf
    | maris_ayin_rule r he _ _ _ _ hma => exact maris_not_dor r mix.hasHeker he hma
  · intro h
    have hp := (evalBasarBeChalav_iff_prohibits mix (.benefit .cold) .doraisa).mp h
    cases hp with
    | torah_fire_cooked _ _ hf => simp [isFireCookedAction] at hf
    | maris_ayin_rule r he _ _ _ _ hma => exact maris_not_dor r mix.hasHeker he hma

/-- **Adversarial Safety Invariant (Human Flesh/Blood in Milk):**
Eating ANY human part in ANY liquid NEVER evaluates to `MUTAR` under `evalFullPsak`,
across EVERY *shita* configuration! -/
theorem human_part_in_milk_eat_never_mutar
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (part : AnimalPart) (liq : MilkSubstance) (heker : Bool)
    (ctx : RulingContext) (st : MixtureState) :
    let mix : FoodMixture := ⟨⟨.human, part⟩, liq, heker, ctx⟩
    (evalFullPsak mix (.eat st)).ruling ≠ .mutar := by
  intro mix
  cases part with
  | blood =>
    have h_step : (evalFullPsak mix (.eat st)).ruling.severity ≥ 1 := by
      unfold evalFullPsak evalBasicKashrus evalMeatBasicKashrus combineVerdicts
      simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, combineStep,
                 ScopedVerdict.floorRuling, Ruling.combine_mutar_left, mix]
      exact Nat.le_trans
        (Ruling.combine_never_weakens_left (.assur .derabanan) _)
        (Ruling.combine_never_weakens_left _ _)
    intro h_mut
    rw [h_mut] at h_step
    simp [Ruling.severity] at h_step
  | flesh | shalilFetus | nonFleshStructural | eggFinished | eggUnfinishedYolkOnly =>
    have h_dor : (evalFullPsak mix (.eat st)).ruling = .assur .doraisa := by
      apply combineVerdicts_preserves_doraisa_floor _ (evalMeatBasicKashrus mix.meat (.eat st))
      · simp [evalBasicKashrus]
      · rfl
    rw [h_dor]
    decide

/-- **Siman 87 Dispute-Detection Verification:**
Verifies that `evalResolution` isolates each Siman 87 *machlokes* axis cleanly
and returns *L'Kuli Alma* for standard fire-cooked beef and cow milk. -/
theorem evalResolution_detects_siman87_machlokos :
    (evalResolution ⟨⟨.behemahTehorah .shor, .flesh⟩, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩ (.eat (.cooked .fire))).isKuliAlma = true ∧
    (evalResolution ⟨⟨.behemahTehorah .shor, .flesh⟩, .maleAnimalMilk (.behemahTehorah .shor), false, .bdieved⟩ (.eat (.cooked .fire))).activeDisputes = [disputeMaleAnimalMilk] ∧
    (evalResolution ⟨⟨.behemahTehorah .shor, .flesh⟩, .rawWheyNesiuvai, false, .bdieved⟩ (.eat (.cooked .fire))).activeDisputes = [disputeRawWhey] ∧
    (evalResolution ⟨⟨.behemahTehorah .shor, .flesh⟩, .stomachMilkTzalul, false, .lchatchila⟩ (.cook .fire)).activeDisputes = [disputeLiquidStomachMilk] ∧
    (evalResolution ⟨⟨.behemahTehorah .shor, .flesh⟩, .liveAnimalMilk .behemahTemeah false, false, .lchatchila⟩ (.cook .fire)).activeDisputes = [disputeMarisAyinOnTemeah] := by
  decide

end HalachaLib.YorehDeah.Siman87
