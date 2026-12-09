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
    if rennetVol == 0 then
      .notApplicable .maachalosAsuros ⟨"SA YD 87:11", "Zero forbidden rennet volume"⟩
    else if hasPermittedCoagulantAlso then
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
        if !hasSixtyFold milkVol rennetVol then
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
  have h_ne : (r == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  unfold evalSiman87CheeseRennetBdieved
  simp only [h_ne, Bool.false_eq_true, ↓reduceIte]
  rw [sole_assur_maamid_never_nullified (1000 * r) r h_pos .doraisa]
  rfl

theorem seif_87_11_zeh_vezeh_gorem_60x_permits (m r : Nat) (h_60 : m ≥ 60 * r) :
    (evalSiman87CheeseRennetBdieved .forbiddenStomachSkinNeveilah m r true .vadaiTrue).floorRuling =
      .mutar := by
  unfold evalSiman87CheeseRennetBdieved
  cases hr : (r == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [zeh_vezeh_gorem_restores_bitul true true m r h_60 .doraisa]
    rfl
  · simp only [↓reduceIte, ScopedVerdict.floorRuling]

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

/-! ## 9. Proof-Carrying Constructive Derivations (`Type`), Anti-Drift Theorems & 4-Part `PsakReceipt`s -/

/-! ### 9.1 Canonical `SourceAnchor`s for Siman 87:1–11 -/

def anchorYD87_1_torah : SourceAnchor :=
  { id := "SA.YD.87.1.torah", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:1–2"
    principle := "Fire-cooked kosher livestock flesh with kosher livestock milk is Assur D'Oraisa (Lav — cooking, eating, and hana'ah)" }

def anchorYD87_1_cold : SourceAnchor :=
  { id := "SA.YD.87.1.cold", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:1"
    principle := "Eating uncooked meat and milk together is Assur D'Rabbanan" }

def anchorYD87_1_hanaah : SourceAnchor :=
  { id := "REMA.YD.87.1.hanaah", corpus := .rema, division := "YD"
    ref := "Rema YD 87:1"
    principle := "Any Basar B'Chalav mixture that is not Assur D'Oraisa is permitted in hana'ah" }

def anchorYD87_2_livestock : SourceAnchor :=
  { id := "SA.YD.87.2.livestock", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:2"
    principle := "Kosher domesticated livestock (shor, seh, ez) flesh and live milk carry Torah Basar B'Chalav status" }

def anchorYD87_3_chayah_of : SourceAnchor :=
  { id := "SA.YD.87.3.chayah_of", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:3"
    principle := "Wild game (chayah) and poultry (of) are Assur D'Rabbanan to eat with milk, and permitted in cooking and hana'ah" }

def anchorYD87_3_chayah_milk : SourceAnchor :=
  { id := "SA.YD.87.3.chayah_milk", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:3"
    principle := "Wild game (chayah) milk is Assur D'Rabbanan to eat with meat, and permitted in cooking and hana'ah" }

def anchorYD87_3_excluded : SourceAnchor :=
  { id := "SA.YD.87.3.excluded", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:3"
    principle := "Non-kosher animals, fish, kosher locusts, and human flesh/milk are excluded from intrinsic Basar B'Chalav" }

def anchorYD87_3_rema_almond : SourceAnchor :=
  { id := "REMA.YD.87.3.almond", corpus := .rema, division := "YD"
    ref := "Rema YD 87:3"
    principle := "Pareve milk substitute (almond milk) with kosher livestock requires a visible Heker (almonds) for Mar'is Ayin" }

def anchorYD87_3_rema_heker_resolved : SourceAnchor :=
  { id := "REMA.YD.87.3.maris_ayin_resolved", corpus := .rema, division := "YD"
    ref := "Rema YD 87:3"
    principle := "Mar'is Ayin does not prohibit when an effective Heker is present or under Ein Mar'is Ayin b'Derabanan" }

def anchorYD87_4_human_milk : SourceAnchor :=
  { id := "SA.YD.87.4.human_milk", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:4"
    principle := "Cooking or eating meat with human milk is forbidden l'chatchila due to Mar'is Ayin (no Heker overrides)" }

def anchorYD87_4_rema_temeah : SourceAnchor :=
  { id := "REMA.YD.87.4.temeah_cook", corpus := .rema, division := "YD"
    ref := "Rema YD 87:4"
    principle := "Cooking kosher livestock in non-kosher milk (or non-kosher flesh in kosher milk) is forbidden l'chatchila due to Mar'is Ayin" }

def anchorYD87_5_unfinished_egg : SourceAnchor :=
  { id := "SA.YD.87.5.unfinished_egg", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:5"
    principle := "Unfinished yolk-only egg found inside a hen is treated as Rabbinic poultry meat (Assur D'Rabbanan to eat with milk)" }

def anchorYD87_5_finished_egg : SourceAnchor :=
  { id := "SA.YD.87.5.finished_egg", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:5"
    principle := "Fully formed egg (white + yolk) is pareve and excluded from Basar B'Chalav" }

def anchorYD87_6_blood_excluded : SourceAnchor :=
  { id := "SA.YD.87.6.blood", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:6"
    principle := "Blood is excluded from Basar B'Chalav (Dam D'Oraisa — Kares is evaluated separately by BasicKashrus)" }

def anchorYD87_6_non_fire : SourceAnchor :=
  { id := "SA.YD.87.6.non_fire", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:6"
    principle := "Non-fire heating (smoking / Chamei Teveryah) is not Torah derech bishul -> Assur D'Rabbanan" }

def anchorYD87_6_dead_milk : SourceAnchor :=
  { id := "SA.YD.87.6.dead_milk", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:6"
    principle := "Post-mortem livestock milk (chalav meisah) is Assur D'Rabbanan with kosher livestock" }

def anchorYD87_6_male_mechaber : SourceAnchor :=
  { id := "SA.YD.87.6.male_mechaber", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:6 (Mechaber)"
    principle := "Male animal milk (chalav zachar) is patur from lashes but Assur D'Rabbanan" }

def anchorYD87_6_male_rema : SourceAnchor :=
  { id := "REMA.YD.87.6.male_rema", corpus := .rema, division := "YD"
    ref := "Rema YD 87:6 (Yesh Omrim)"
    principle := "Male animal milk is not halachic milk at all -> excluded from Basar B'Chalav" }

def anchorYD87_7_shalil : SourceAnchor :=
  { id := "SA.YD.87.7.shalil", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:7"
    principle := "Fetus found inside a slaughtered kosher livestock mother (shalil) has full Torah livestock meat status" }

def anchorYD87_7_non_flesh : SourceAnchor :=
  { id := "SA.YD.87.7.non_flesh", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:7"
    principle := "Livestock bones, hide, sinews, and placenta are Assur D'Rabbanan to eat with milk" }

def anchorYD87_8_raw_whey_doraisa : SourceAnchor :=
  { id := "SA.YD.87.8.whey_doraisa", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:8 (Yesh Mi She'omer)"
    principle := "Raw first-drainage cheese whey (nesiuvai) is treated as Torah-tier milk" }

def anchorYD87_8_raw_whey_derabanan : SourceAnchor :=
  { id := "RAMBAM.YD.87.8.whey_derabanan", corpus := .rambam, division := "Ma'achalos Asuros"
    ref := "Rambam / Rif (YD 87:8)"
    principle := "Raw whey is treated as Rabbinic milk rather than Torah-tier milk" }

def anchorYD87_8_boiled_whey : SourceAnchor :=
  { id := "SA.YD.87.8.boiled_whey", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:6 & 87:8"
    principle := "Twice-boiled clear whey water is Assur D'Rabbanan" }

def anchorYD87_9_tzalul_rema : SourceAnchor :=
  { id := "REMA.YD.87.9.tzalul", corpus := .rema, division := "YD"
    ref := "Tosafos / Rosh / Rema YD 87:9"
    principle := "Clear liquid milk found in a slaughtered animal's stomach is Assur D'Rabbanan" }

def anchorYD87_9_tzalul_mechaber : SourceAnchor :=
  { id := "SA.YD.87.9.tzalul", corpus := .shulchanAruch, division := "YD"
    ref := "SA / Rambam / Rif YD 87:9"
    principle := "Liquid milk found in a slaughtered animal's stomach is not halachic milk -> excluded" }

def anchorYD87_9_karush : SourceAnchor :=
  { id := "SA.YD.87.9.karush", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:9"
    principle := "Curdled stomach milk (karush) is mere pirsha -> excluded from Basar B'Chalav" }

def anchorYD87_3_pareve_sub : SourceAnchor :=
  { id := "REMA.YD.87.3.pareve_sub", corpus := .rema, division := "YD"
    ref := "Rema YD 87:3"
    principle := "Pareve milk substitute is not halachic milk (subject only to Mar'is Ayin when resembling a Torah dish)" }

def anchorYD87_10_karush_rennet : SourceAnchor :=
  { id := "SA.YD.87.10.karush", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:10"
    principle := "Curdled stomach milk (karush) is mere pirsha; permitted even without 60x" }

def anchorYD87_10_tzalul_ok : SourceAnchor :=
  { id := "SA.YD.87.10.tzalul_ok", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:10"
    principle := "Salted liquid stomach milk is nullified in 60x milk" }

def anchorYD87_10_tzalul_assur : SourceAnchor :=
  { id := "SA.YD.87.10.tzalul_assur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:10"
    principle := "Salted liquid stomach milk without 60x forbids the cheese D'Rabbanan" }

def anchorYD87_11_kosher_ok : SourceAnchor :=
  { id := "SA.YD.87.11.kosher_ok", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:11"
    principle := "Kosher stomach skin is not intrinsically forbidden, so it is nullified in 60x" }

def anchorYD87_11_kosher_assur : SourceAnchor :=
  { id := "SA.YD.87.11.kosher_assur", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:11"
    principle := "Kosher stomach skin without 60x imparts meat taste to the cheese (D'Rabbanan)" }

def anchorYD87_11_neveilah_zero : SourceAnchor :=
  { id := "SA.YD.87.11.zero", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:11"
    principle := "Zero forbidden rennet volume -> no prohibition" }

def anchorYD87_11_neveilah_maamid : SourceAnchor :=
  { id := "SA.YD.87.11.maamid", corpus := .shulchanAruch, division := "YD"
    ref := "SA YD 87:11"
    principle := "Forbidden neveilah stomach skin as sole Ma'amid is NEVER nullified (Davar HaMa'amid Lo Batel)" }

def anchorYD87_11_zvzg_ok : SourceAnchor :=
  { id := "REMA.YD.87.11.zvzg_ok", corpus := .rema, division := "YD"
    ref := "Rema YD 87:11"
    principle := "Zeh V'Zeh Gorem with independently sufficient permitted coagulant restores 60x bitul b'dieved" }

def anchorYD87_11_zvzg_below60 : SourceAnchor :=
  { id := "REMA.YD.87.11.zvzg_below60", corpus := .rema, division := "YD"
    ref := "Rema YD 87:11"
    principle := "Even with Zeh V'Zeh Gorem, fewer than 60x permitted volume forbids the cheese D'Oraisa" }

def anchorYD87_11_zvzg_insufficient : SourceAnchor :=
  { id := "SHACH.YD.87.11.insufficient", corpus := .shach, division := "YD"
    ref := "SA & Shach YD 87:11"
    principle := "Permitted coagulant could not set the cheese alone; forbidden neveilah skin remains active Ma'amid (lo batel)" }

def anchorYD87_11_zvzg_safek : SourceAnchor :=
  { id := "SHACH_TAZ.YD.87.11.safek", corpus := .noseiKeilim, division := "YD"
    ref := "Shach & Taz YD 87:11"
    principle := "Open boundary on Zeh V'Zeh Gorem when permitted coagulant sufficiency is uncertain" }

/-! ### 9.2 Constructive Classification Derivations (`MeatClassDeriv` & `MilkClassDeriv`) -/

/-- Constructive `Type`-valued derivation of `classifyMeat m`. -/
inductive MeatClassDeriv (m : MeatPortion) : MeatBasarClass → Type where
  | livestock_flesh (s : KosherLivestock) (h : m = ⟨.behemahTehorah s, .flesh⟩) :
      MeatClassDeriv m .torahLivestockFlesh
  | livestock_shalil (s : KosherLivestock) (h : m = ⟨.behemahTehorah s, .shalilFetus⟩) :
      MeatClassDeriv m .torahLivestockFlesh
  | livestock_non_flesh (s : KosherLivestock) (h : m = ⟨.behemahTehorah s, .nonFleshStructural⟩) :
      MeatClassDeriv m .rabbinicMeat
  | chayah_flesh (h : m = ⟨.chayahTehorah, .flesh⟩) :
      MeatClassDeriv m .rabbinicMeat
  | chayah_shalil (h : m = ⟨.chayahTehorah, .shalilFetus⟩) :
      MeatClassDeriv m .rabbinicMeat
  | of_flesh (h : m = ⟨.ofTahor, .flesh⟩) :
      MeatClassDeriv m .rabbinicMeat
  | of_unfinished_egg (h : m = ⟨.ofTahor, .eggUnfinishedYolkOnly⟩) :
      MeatClassDeriv m .rabbinicMeat
  | blood_excluded (h : m.part = .blood) :
      MeatClassDeriv m .excluded
  | finished_egg_excluded (h : m.part = .eggFinished) :
      MeatClassDeriv m .excluded
  | excluded_species
      (h : m.kind = .behemahTemeah ∨ m.kind = .dagTahor ∨ m.kind = .chagavTahor ∨ m.kind = .human) :
      MeatClassDeriv m .excluded
  | non_applicable_part (h : classifyMeat m = .excluded) :
      MeatClassDeriv m .excluded

def MeatClassDeriv.toDerivationNode {m : MeatPortion} {c : MeatBasarClass} :
    MeatClassDeriv m c → DerivationNode
  | .livestock_flesh _ _ =>
    .node "YD87.meat.livestock_flesh" "Meat classified as Torah livestock flesh"
      anchorYD87_2_livestock [("meat", m.pretty)] [] []
  | .livestock_shalil _ _ =>
    .node "YD87.meat.shalil" "Shalil fetus classified as Torah livestock flesh"
      anchorYD87_7_shalil [("meat", m.pretty)] [] []
  | .livestock_non_flesh _ _ =>
    .node "YD87.meat.livestock_non_flesh" "Livestock non-flesh part classified as Rabbinic meat"
      anchorYD87_7_non_flesh [("meat", m.pretty)] [] []
  | .chayah_flesh _ =>
    .node "YD87.meat.chayah_flesh" "Kosher wild game (chayah) flesh classified as Rabbinic meat"
      anchorYD87_3_chayah_of [("meat", m.pretty)] [] []
  | .chayah_shalil _ =>
    .node "YD87.meat.chayah_shalil" "Kosher wild game (chayah) fetus classified as Rabbinic meat"
      anchorYD87_3_chayah_of [("meat", m.pretty)] [] []
  | .of_flesh _ =>
    .node "YD87.meat.of_flesh" "Kosher poultry (of) flesh classified as Rabbinic meat"
      anchorYD87_3_chayah_of [("meat", m.pretty)] [] []
  | .of_unfinished_egg _ =>
    .node "YD87.meat.of_unfinished_egg" "Unfinished yolk-only egg classified as Rabbinic meat"
      anchorYD87_5_unfinished_egg [("meat", m.pretty)] [] []
  | .blood_excluded _ =>
    .node "YD87.meat.blood_excluded" "Blood excluded from Basar B'Chalav (evaluated under Dam YD 66)"
      anchorYD87_6_blood_excluded [("meat", m.pretty)] [] []
  | .finished_egg_excluded _ =>
    .node "YD87.meat.finished_egg_excluded" "Fully formed egg is pareve -> excluded from Basar B'Chalav"
      anchorYD87_5_finished_egg [("meat", m.pretty)] [] []
  | .excluded_species _ =>
    .node "YD87.meat.excluded_species" "Species excluded from intrinsic Basar B'Chalav (Ma'achalos Asuros checked separately)"
      anchorYD87_3_excluded [("meat", m.pretty)] [] []
  | .non_applicable_part _ =>
    .node "YD87.meat.non_applicable_part" "Anatomical part excluded from Basar B'Chalav for this species"
      anchorYD87_7_non_flesh [("meat", m.pretty)] [] []

/-- Exhaustive constructive deriver for `classifyMeat` (zero wildcards on `AnimalKind` × `AnimalPart`). -/
def deriveMeatClass (m : MeatPortion) : Σ c : MeatBasarClass, MeatClassDeriv m c :=
  match m with
  | ⟨.behemahTehorah s, .flesh⟩                 => ⟨.torahLivestockFlesh, .livestock_flesh s rfl⟩
  | ⟨.behemahTehorah s, .shalilFetus⟩           => ⟨.torahLivestockFlesh, .livestock_shalil s rfl⟩
  | ⟨.behemahTehorah s, .nonFleshStructural⟩    => ⟨.rabbinicMeat, .livestock_non_flesh s rfl⟩
  | ⟨.behemahTehorah _, .blood⟩                 => ⟨.excluded, .blood_excluded rfl⟩
  | ⟨.behemahTehorah _, .eggFinished⟩           => ⟨.excluded, .finished_egg_excluded rfl⟩
  | ⟨.behemahTehorah _, .eggUnfinishedYolkOnly⟩ => ⟨.excluded, .non_applicable_part rfl⟩
  | ⟨.chayahTehorah, .flesh⟩                    => ⟨.rabbinicMeat, .chayah_flesh rfl⟩
  | ⟨.chayahTehorah, .shalilFetus⟩              => ⟨.rabbinicMeat, .chayah_shalil rfl⟩
  | ⟨.chayahTehorah, .nonFleshStructural⟩       => ⟨.excluded, .non_applicable_part rfl⟩
  | ⟨.chayahTehorah, .blood⟩                    => ⟨.excluded, .blood_excluded rfl⟩
  | ⟨.chayahTehorah, .eggFinished⟩              => ⟨.excluded, .finished_egg_excluded rfl⟩
  | ⟨.chayahTehorah, .eggUnfinishedYolkOnly⟩    => ⟨.excluded, .non_applicable_part rfl⟩
  | ⟨.ofTahor, .flesh⟩                          => ⟨.rabbinicMeat, .of_flesh rfl⟩
  | ⟨.ofTahor, .eggUnfinishedYolkOnly⟩          => ⟨.rabbinicMeat, .of_unfinished_egg rfl⟩
  | ⟨.ofTahor, .eggFinished⟩                    => ⟨.excluded, .finished_egg_excluded rfl⟩
  | ⟨.ofTahor, .shalilFetus⟩                    => ⟨.excluded, .non_applicable_part rfl⟩
  | ⟨.ofTahor, .nonFleshStructural⟩             => ⟨.excluded, .non_applicable_part rfl⟩
  | ⟨.ofTahor, .blood⟩                          => ⟨.excluded, .blood_excluded rfl⟩
  | ⟨.behemahTemeah, .flesh⟩ | ⟨.behemahTemeah, .shalilFetus⟩
  | ⟨.behemahTemeah, .nonFleshStructural⟩ | ⟨.behemahTemeah, .blood⟩
  | ⟨.behemahTemeah, .eggFinished⟩ | ⟨.behemahTemeah, .eggUnfinishedYolkOnly⟩ =>
    ⟨.excluded, .excluded_species (Or.inl rfl)⟩
  | ⟨.dagTahor, .flesh⟩ | ⟨.dagTahor, .shalilFetus⟩
  | ⟨.dagTahor, .nonFleshStructural⟩ | ⟨.dagTahor, .blood⟩
  | ⟨.dagTahor, .eggFinished⟩ | ⟨.dagTahor, .eggUnfinishedYolkOnly⟩ =>
    ⟨.excluded, .excluded_species (Or.inr (Or.inl rfl))⟩
  | ⟨.chagavTahor, .flesh⟩ | ⟨.chagavTahor, .shalilFetus⟩
  | ⟨.chagavTahor, .nonFleshStructural⟩ | ⟨.chagavTahor, .blood⟩
  | ⟨.chagavTahor, .eggFinished⟩ | ⟨.chagavTahor, .eggUnfinishedYolkOnly⟩ =>
    ⟨.excluded, .excluded_species (Or.inr (Or.inr (Or.inl rfl)))⟩
  | ⟨.human, .flesh⟩ | ⟨.human, .shalilFetus⟩
  | ⟨.human, .nonFleshStructural⟩ | ⟨.human, .blood⟩
  | ⟨.human, .eggFinished⟩ | ⟨.human, .eggUnfinishedYolkOnly⟩ =>
    ⟨.excluded, .excluded_species (Or.inr (Or.inr (Or.inr rfl)))⟩

theorem deriveMeatClass_eq_classifyMeat (m : MeatPortion) :
    (deriveMeatClass m).1 = classifyMeat m := by
  rcases m with ⟨k, p⟩
  cases k <;> cases p <;> rfl

/-- Constructive `Type`-valued derivation of `classifyMilk liq`, recording the exact
*machlokes* `DisputeSide` whenever a shita axis is consulted. -/
inductive MilkClassDeriv
    [male : MaleAnimalMilkRule]
    [whey : RawWheyRule]
    [stom : LiquidStomachMilkRule]
    (liq : MilkSubstance) : MilkTier → Type where
  | live_livestock (s : KosherLivestock) (isMom : Bool) (h : liq = .liveAnimalMilk (.behemahTehorah s) isMom) :
      MilkClassDeriv liq .torahMilk
  | live_chayah (isMom : Bool) (h : liq = .liveAnimalMilk .chayahTehorah isMom) :
      MilkClassDeriv liq .chayahMilk
  | raw_whey_torah (h : liq = .rawWheyNesiuvai) (h_shita : whey.isDoraisa = true) :
      MilkClassDeriv liq .torahMilk
  | raw_whey_rabbinic (h : liq = .rawWheyNesiuvai) (h_shita : whey.isDoraisa = false) :
      MilkClassDeriv liq .rabbinicMilk
  | dead_livestock (s : KosherLivestock) (h : liq = .deadAnimalMilk (.behemahTehorah s)) :
      MilkClassDeriv liq .rabbinicMilk
  | boiled_whey (h : liq = .boiledClearWheyWater) :
      MilkClassDeriv liq .rabbinicMilk
  | male_livestock_rabbinic (s : KosherLivestock)
      (h : liq = .maleAnimalMilk (.behemahTehorah s)) (h_shita : male.isRabbinicMilk = true) :
      MilkClassDeriv liq .rabbinicMilk
  | male_livestock_non_milk (s : KosherLivestock)
      (h : liq = .maleAnimalMilk (.behemahTehorah s)) (h_shita : male.isRabbinicMilk = false) :
      MilkClassDeriv liq .nonMilk
  | stomach_tzalul_rabbinic (h : liq = .stomachMilkTzalul) (h_shita : stom.forbidsLiquidStomachMilk = true) :
      MilkClassDeriv liq .rabbinicMilk
  | stomach_tzalul_non_milk (h : liq = .stomachMilkTzalul) (h_shita : stom.forbidsLiquidStomachMilk = false) :
      MilkClassDeriv liq .nonMilk
  | stomach_karush (h : liq = .stomachMilkKarush) :
      MilkClassDeriv liq .nonMilk
  | pareve_substitute (h : liq = .pareveSubstitute) :
      MilkClassDeriv liq .nonMilk
  | excluded_source_non_milk (h : classifyMilk liq = .nonMilk) :
      MilkClassDeriv liq .nonMilk

def MilkClassDeriv.toDerivationNode
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    {liq : MilkSubstance} {t : MilkTier} :
    MilkClassDeriv liq t → DerivationNode
  | .live_livestock _ _ _ =>
    .node "YD87.milk.live_livestock" "Live kosher livestock milk classified as Torah-tier milk"
      anchorYD87_2_livestock [("liquid", liq.pretty)] [] []
  | .live_chayah _ _ =>
    .node "YD87.milk.live_chayah" "Kosher wild game (chayah) milk classified as chayah milk (Rabbinic eating only)"
      anchorYD87_3_chayah_milk [("liquid", liq.pretty)] [] []
  | .raw_whey_torah _ _ =>
    .node "YD87.milk.raw_whey_torah" "Raw whey classified as Torah-tier milk"
      anchorYD87_8_raw_whey_doraisa [("liquid", liq.pretty)]
      [⟨disputeRawWhey, true⟩] []
  | .raw_whey_rabbinic _ _ =>
    .node "YD87.milk.raw_whey_rabbinic" "Raw whey classified as Rabbinic-tier milk"
      anchorYD87_8_raw_whey_derabanan [("liquid", liq.pretty)]
      [⟨disputeRawWhey, false⟩] []
  | .dead_livestock _ _ =>
    .node "YD87.milk.dead_livestock" "Post-mortem livestock milk classified as Rabbinic milk"
      anchorYD87_6_dead_milk [("liquid", liq.pretty)] [] []
  | .boiled_whey _ =>
    .node "YD87.milk.boiled_whey" "Twice-boiled clear whey water classified as Rabbinic milk"
      anchorYD87_8_boiled_whey [("liquid", liq.pretty)] [] []
  | .male_livestock_rabbinic _ _ _ =>
    .node "YD87.milk.male_livestock_rabbinic" "Male animal milk classified as Rabbinic milk (patur aval assur)"
      anchorYD87_6_male_mechaber [("liquid", liq.pretty)]
      [⟨disputeMaleAnimalMilk, true⟩] []
  | .male_livestock_non_milk _ _ _ =>
    .node "YD87.milk.male_livestock_non_milk" "Male animal milk classified as non-milk (mutar even to eat)"
      anchorYD87_6_male_rema [("liquid", liq.pretty)]
      [⟨disputeMaleAnimalMilk, false⟩] []
  | .stomach_tzalul_rabbinic _ _ =>
    .node "YD87.milk.stomach_tzalul_rabbinic" "Clear liquid stomach milk classified as Rabbinic milk"
      anchorYD87_9_tzalul_rema [("liquid", liq.pretty)]
      [⟨disputeLiquidStomachMilk, true⟩] []
  | .stomach_tzalul_non_milk _ _ =>
    .node "YD87.milk.stomach_tzalul_non_milk" "Clear liquid stomach milk classified as non-milk"
      anchorYD87_9_tzalul_mechaber [("liquid", liq.pretty)]
      [⟨disputeLiquidStomachMilk, false⟩] []
  | .stomach_karush _ =>
    .node "YD87.milk.stomach_karush" "Curdled stomach milk (karush) is pirsha -> non-milk"
      anchorYD87_9_karush [("liquid", liq.pretty)] [] []
  | .pareve_substitute _ =>
    .node "YD87.milk.pareve_substitute" "Pareve milk substitute classified as non-milk"
      anchorYD87_3_pareve_sub [("liquid", liq.pretty)] [] []
  | .excluded_source_non_milk _ =>
    .node "YD87.milk.excluded_source_non_milk" "Liquid source excluded from halachic Basar B'Chalav milk"
      anchorYD87_3_excluded [("liquid", liq.pretty)] [] []

/-- Exhaustive constructive deriver for `classifyMilk` (zero wildcards). -/
def deriveMilkClass
    [male : MaleAnimalMilkRule]
    [whey : RawWheyRule]
    [stom : LiquidStomachMilkRule]
    (liq : MilkSubstance) : Σ t : MilkTier, MilkClassDeriv liq t :=
  match liq with
  | .liveAnimalMilk (.behemahTehorah s) isMom => ⟨.torahMilk, .live_livestock s isMom rfl⟩
  | .liveAnimalMilk .chayahTehorah isMom      => ⟨.chayahMilk, .live_chayah isMom rfl⟩
  | .liveAnimalMilk .behemahTemeah _          => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .liveAnimalMilk .ofTahor _                => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .liveAnimalMilk .dagTahor _               => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .liveAnimalMilk .chagavTahor _            => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .liveAnimalMilk .human _                  => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .rawWheyNesiuvai =>
    match h : whey.isDoraisa with
    | true  => ⟨.torahMilk, .raw_whey_torah rfl h⟩
    | false => ⟨.rabbinicMilk, .raw_whey_rabbinic rfl h⟩
  | .deadAnimalMilk (.behemahTehorah s)       => ⟨.rabbinicMilk, .dead_livestock s rfl⟩
  | .deadAnimalMilk .chayahTehorah            => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .deadAnimalMilk .behemahTemeah            => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .deadAnimalMilk .ofTahor                  => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .deadAnimalMilk .dagTahor                 => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .deadAnimalMilk .chagavTahor              => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .deadAnimalMilk .human                    => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .boiledClearWheyWater                     => ⟨.rabbinicMilk, .boiled_whey rfl⟩
  | .maleAnimalMilk (.behemahTehorah s) =>
    match h : male.isRabbinicMilk with
    | true  => ⟨.rabbinicMilk, .male_livestock_rabbinic s rfl h⟩
    | false => ⟨.nonMilk, .male_livestock_non_milk s rfl h⟩
  | .maleAnimalMilk .chayahTehorah            => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .maleAnimalMilk .behemahTemeah            => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .maleAnimalMilk .ofTahor                  => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .maleAnimalMilk .dagTahor                 => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .maleAnimalMilk .chagavTahor              => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .maleAnimalMilk .human                    => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .stomachMilkTzalul =>
    match h : stom.forbidsLiquidStomachMilk with
    | true  => ⟨.rabbinicMilk, .stomach_tzalul_rabbinic rfl h⟩
    | false => ⟨.nonMilk, .stomach_tzalul_non_milk rfl h⟩
  | .stomachMilkKarush                        => ⟨.nonMilk, .stomach_karush rfl⟩
  | .pareveSubstitute                         => ⟨.nonMilk, .pareve_substitute rfl⟩

theorem deriveMilkClass_eq_classifyMilk
    [male : MaleAnimalMilkRule] [whey : RawWheyRule] [stom : LiquidStomachMilkRule]
    (liq : MilkSubstance) :
    (deriveMilkClass liq).1 = classifyMilk liq := by
  cases liq with
  | liveAnimalMilk src _ | deadAnimalMilk src =>
    cases src <;> rfl
  | maleAnimalMilk src =>
    cases src with
    | behemahTehorah _ =>
      rcases male with ⟨b⟩
      cases b <;> rfl
    | chayahTehorah | behemahTemeah | ofTahor | dagTahor | chagavTahor | human => rfl
  | rawWheyNesiuvai =>
    rcases whey with ⟨b⟩
    cases b <;> rfl
  | stomachMilkTzalul =>
    rcases stom with ⟨b⟩
    cases b <;> rfl
  | boiledClearWheyWater | stomachMilkKarush | pareveSubstitute => rfl

/-! ### 9.3 Constructive Intrinsic & Full Siman 87 Derivations (`IntrinsicDeriv` & `Siman87Deriv`) -/

/-- Exhaustive non-benefit predicate on `MixtureAction` (zero wildcards). -/
def isCookOrEat : MixtureAction → Prop
  | .cook _    => True
  | .eat _     => True
  | .benefit _ => False

/-- Exhaustive anchor selector for non-fire/cold livestock + Torah milk (zero wildcards). -/
private def nonFireActionAnchor : MixtureAction → SourceAnchor
  | .eat .cold         => anchorYD87_1_cold
  | .eat (.cooked _)   => anchorYD87_6_non_fire
  | .cook _            => anchorYD87_6_non_fire
  | .benefit _         => anchorYD87_1_hanaah

/-- Specific primary anchor for `torah_fire_cooked`, preserving Se'if 87:8 (`rawWheyNesiuvai`)
and Se'if 87:7 (`shalilFetus`) specificity over the general 87:1–2 anchor. -/
private def torahFireAnchor
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    {m : MeatPortion} {l : MilkSubstance}
    (dm : MeatClassDeriv m .torahLivestockFlesh)
    (dl : MilkClassDeriv l .torahMilk) : SourceAnchor :=
  match dl with
  | .raw_whey_torah _ _ => anchorYD87_8_raw_whey_doraisa
  | .live_livestock _ _ _ =>
    match dm with
    | .livestock_shalil _ _ => anchorYD87_7_shalil
    | .livestock_flesh _ _  => anchorYD87_1_torah

/-- Constructive `Type`-valued derivation of `intrinsicBasarBeChalav mix act`.
Every `ASSUR` AND every `MUTAR` path has its own proof-checked constructor,
making citation drift structurally impossible! -/
inductive IntrinsicDeriv
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    (mix : FoodMixture) (act : MixtureAction) : Ruling → Type where
  | torah_fire_cooked
      (dm : MeatClassDeriv mix.meat .torahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .torahMilk)
      (h_fire : isFireCookedAction act = true) :
      IntrinsicDeriv mix act (.assur .doraisa)
  | rabbinic_non_fire_livestock
      (dm : MeatClassDeriv mix.meat .torahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .torahMilk)
      (h_not_fire : isFireCookedAction act = false)
      (h_not_ben : isCookOrEat act) :
      IntrinsicDeriv mix act (.assur .derabanan)
  | rabbinic_milk_with_livestock
      (dm : MeatClassDeriv mix.meat .torahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .rabbinicMilk)
      (h_not_ben : isCookOrEat act) :
      IntrinsicDeriv mix act (.assur .derabanan)
  | rabbinic_chayah_milk_eat
      (dm : MeatClassDeriv mix.meat .torahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .chayahMilk)
      (st : MixtureState) (h_act : act = .eat st) :
      IntrinsicDeriv mix act (.assur .derabanan)
  | rabbinic_meat_eat
      (dm : MeatClassDeriv mix.meat .rabbinicMeat)
      (ml : MilkTier) (dl : MilkClassDeriv mix.liquid ml)
      (h_milk : ml ≠ .nonMilk)
      (st : MixtureState) (h_act : act = .eat st) :
      IntrinsicDeriv mix act (.assur .derabanan)
  | excluded_meat
      (dm : MeatClassDeriv mix.meat .excluded)
      (ml : MilkTier) (dl : MilkClassDeriv mix.liquid ml) :
      IntrinsicDeriv mix act .mutar
  | non_milk
      (mc : MeatBasarClass) (dm : MeatClassDeriv mix.meat mc)
      (dl : MilkClassDeriv mix.liquid .nonMilk) :
      IntrinsicDeriv mix act .mutar
  | benefit_permitted_non_doraisa
      (mc : MeatBasarClass) (dm : MeatClassDeriv mix.meat mc)
      (ml : MilkTier) (dl : MilkClassDeriv mix.liquid ml)
      (st : MixtureState) (h_act : act = .benefit st)
      (h_not_torah_fire : ¬ (mc = .torahLivestockFlesh ∧ ml = .torahMilk ∧ isFireCookedAction act = true)) :
      IntrinsicDeriv mix act .mutar
  | cook_permitted_rabbinic_meat
      (dm : MeatClassDeriv mix.meat .rabbinicMeat)
      (ml : MilkTier) (dl : MilkClassDeriv mix.liquid ml)
      (cm : CookingMethod) (h_act : act = .cook cm) :
      IntrinsicDeriv mix act .mutar
  | cook_permitted_chayah_milk
      (dm : MeatClassDeriv mix.meat .torahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .chayahMilk)
      (cm : CookingMethod) (h_act : act = .cook cm) :
      IntrinsicDeriv mix act .mutar

def IntrinsicDeriv.anchor
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    {mix : FoodMixture} {act : MixtureAction} {r : Ruling} :
    IntrinsicDeriv mix act r → SourceAnchor
  | .torah_fire_cooked dm dl _            => torahFireAnchor dm dl
  | .rabbinic_non_fire_livestock _ _ _ _  => nonFireActionAnchor act
  | .rabbinic_milk_with_livestock _ dl _  => dl.toDerivationNode.anchor
  | .rabbinic_chayah_milk_eat _ _ _ _     => anchorYD87_3_chayah_milk
  | .rabbinic_meat_eat dm _ _ _ _ _       => dm.toDerivationNode.anchor
  | .excluded_meat dm _ _                 => dm.toDerivationNode.anchor
  | .non_milk _ _ dl                      => dl.toDerivationNode.anchor
  | .benefit_permitted_non_doraisa _ _ _ _ _ _ _ => anchorYD87_1_hanaah
  | .cook_permitted_rabbinic_meat dm _ _ _ _     => dm.toDerivationNode.anchor
  | .cook_permitted_chayah_milk _ _ _ _          => anchorYD87_3_chayah_milk

def IntrinsicDeriv.toDerivationNode
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    {mix : FoodMixture} {act : MixtureAction} {r : Ruling}
    (d : IntrinsicDeriv mix act r) : DerivationNode :=
  match d with
  | .torah_fire_cooked dm dl _ =>
    .node "YD87.intrinsic.torah_fire_cooked"
      "Intrinsic Basar B'Chalav -> ASSUR (D'Oraisa — Lav)"
      (torahFireAnchor dm dl) [("action", act.pretty), ("fireCooked", "true")] []
      [dm.toDerivationNode, dl.toDerivationNode]
  | .rabbinic_non_fire_livestock dm dl _ _ =>
    .node "YD87.intrinsic.rabbinic_non_fire_livestock"
      "Intrinsic Basar B'Chalav (non-fire/cold livestock + milk) -> ASSUR (D'Rabbanan)"
      (nonFireActionAnchor act) [("action", act.pretty), ("fireCooked", "false")] []
      [dm.toDerivationNode, dl.toDerivationNode]
  | .rabbinic_milk_with_livestock dm dl _ =>
    let dlNode := dl.toDerivationNode
    .node "YD87.intrinsic.rabbinic_milk_with_livestock"
      "Intrinsic Basar B'Chalav (livestock + Rabbinic milk) -> ASSUR (D'Rabbanan)"
      dlNode.anchor [("action", act.pretty)] []
      [dm.toDerivationNode, dlNode]
  | .rabbinic_chayah_milk_eat dm dl _ _ =>
    .node "YD87.intrinsic.rabbinic_chayah_milk_eat"
      "Intrinsic Basar B'Chalav (eating livestock with chayah milk) -> ASSUR (D'Rabbanan)"
      anchorYD87_3_chayah_milk [("action", act.pretty)] []
      [dm.toDerivationNode, dl.toDerivationNode]
  | .rabbinic_meat_eat dm _ dl _ _ _ =>
    let dmNode := dm.toDerivationNode
    .node "YD87.intrinsic.rabbinic_meat_eat"
      "Intrinsic Basar B'Chalav (eating Rabbinic meat with milk) -> ASSUR (D'Rabbanan)"
      dmNode.anchor [("action", act.pretty)] []
      [dmNode, dl.toDerivationNode]
  | .excluded_meat dm _ dl =>
    let dmNode := dm.toDerivationNode
    .node "YD87.intrinsic.excluded_meat"
      "Intrinsic Basar B'Chalav does not apply (meat portion is excluded from Basar B'Chalav)"
      dmNode.anchor [("action", act.pretty)] [] [dmNode, dl.toDerivationNode]
  | .non_milk _ dm dl =>
    let dlNode := dl.toDerivationNode
    .node "YD87.intrinsic.non_milk"
      "Intrinsic Basar B'Chalav does not apply (liquid is not halachic milk)"
      dlNode.anchor [("action", act.pretty)] [] [dm.toDerivationNode, dlNode]
  | .benefit_permitted_non_doraisa _ dm _ dl _ _ _ =>
    .node "YD87.intrinsic.benefit_permitted_non_doraisa"
      "Intrinsic Basar B'Chalav does not forbid hana'ah on non-D'Oraisa mixtures"
      anchorYD87_1_hanaah [("action", act.pretty)] []
      [dm.toDerivationNode, dl.toDerivationNode]
  | .cook_permitted_rabbinic_meat dm _ dl _ _ =>
    let dmNode := dm.toDerivationNode
    .node "YD87.intrinsic.cook_permitted_rabbinic_meat"
      "Intrinsic Basar B'Chalav does not forbid cooking Rabbinic meat (chayah/of/etc.) with milk"
      dmNode.anchor [("action", act.pretty)] []
      [dmNode, dl.toDerivationNode]
  | .cook_permitted_chayah_milk dm dl _ _ =>
    .node "YD87.intrinsic.cook_permitted_chayah_milk"
      "Intrinsic Basar B'Chalav does not forbid cooking with wild game (chayah) milk"
      anchorYD87_3_chayah_milk [("action", act.pretty)] []
      [dm.toDerivationNode, dl.toDerivationNode]

/-- Exhaustive constructive deriver for `intrinsicBasarBeChalav mix act`. -/
def deriveIntrinsic
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    (mix : FoodMixture) (act : MixtureAction) :
    Σ r : Ruling, IntrinsicDeriv mix act r :=
  match deriveMeatClass mix.meat, deriveMilkClass mix.liquid with
  | ⟨.excluded, dm⟩, ⟨ml, dl⟩ => ⟨.mutar, .excluded_meat dm ml dl⟩
  | ⟨mc, dm⟩, ⟨.nonMilk, dl⟩ => ⟨.mutar, .non_milk mc dm dl⟩
  | ⟨.torahLivestockFlesh, dm⟩, ⟨.torahMilk, dl⟩ =>
    match hf : isFireCookedAction act with
    | true => ⟨.assur .doraisa, .torah_fire_cooked dm dl hf⟩
    | false =>
      match act, hf with
      | .cook _, hf' =>
        ⟨.assur .derabanan, .rabbinic_non_fire_livestock dm dl hf' trivial⟩
      | .eat _, hf' =>
        ⟨.assur .derabanan, .rabbinic_non_fire_livestock dm dl hf' trivial⟩
      | .benefit st, hf' =>
        ⟨.mutar, .benefit_permitted_non_doraisa .torahLivestockFlesh dm .torahMilk dl st rfl
          (fun ⟨_, _, htrue⟩ => by rw [hf'] at htrue; cases htrue)⟩
  | ⟨.torahLivestockFlesh, dm⟩, ⟨.rabbinicMilk, dl⟩ =>
    match act with
    | .cook _ => ⟨.assur .derabanan, .rabbinic_milk_with_livestock dm dl trivial⟩
    | .eat _ => ⟨.assur .derabanan, .rabbinic_milk_with_livestock dm dl trivial⟩
    | .benefit st =>
      ⟨.mutar, .benefit_permitted_non_doraisa .torahLivestockFlesh dm .rabbinicMilk dl st rfl
        (fun ⟨_, hml, _⟩ => nomatch hml)⟩
  | ⟨.torahLivestockFlesh, dm⟩, ⟨.chayahMilk, dl⟩ =>
    match act with
    | .eat st => ⟨.assur .derabanan, .rabbinic_chayah_milk_eat dm dl st rfl⟩
    | .cook cm => ⟨.mutar, .cook_permitted_chayah_milk dm dl cm rfl⟩
    | .benefit st =>
      ⟨.mutar, .benefit_permitted_non_doraisa .torahLivestockFlesh dm .chayahMilk dl st rfl
        (fun ⟨_, hml, _⟩ => nomatch hml)⟩
  | ⟨.rabbinicMeat, dm⟩, ⟨.torahMilk, dl⟩ =>
    match act with
    | .eat st => ⟨.assur .derabanan, .rabbinic_meat_eat dm .torahMilk dl (fun h => nomatch h) st rfl⟩
    | .cook cm => ⟨.mutar, .cook_permitted_rabbinic_meat dm .torahMilk dl cm rfl⟩
    | .benefit st =>
      ⟨.mutar, .benefit_permitted_non_doraisa .rabbinicMeat dm .torahMilk dl st rfl
        (fun ⟨hmc, _, _⟩ => nomatch hmc)⟩
  | ⟨.rabbinicMeat, dm⟩, ⟨.rabbinicMilk, dl⟩ =>
    match act with
    | .eat st => ⟨.assur .derabanan, .rabbinic_meat_eat dm .rabbinicMilk dl (fun h => nomatch h) st rfl⟩
    | .cook cm => ⟨.mutar, .cook_permitted_rabbinic_meat dm .rabbinicMilk dl cm rfl⟩
    | .benefit st =>
      ⟨.mutar, .benefit_permitted_non_doraisa .rabbinicMeat dm .rabbinicMilk dl st rfl
        (fun ⟨hmc, _, _⟩ => nomatch hmc)⟩
  | ⟨.rabbinicMeat, dm⟩, ⟨.chayahMilk, dl⟩ =>
    match act with
    | .eat st => ⟨.assur .derabanan, .rabbinic_meat_eat dm .chayahMilk dl (fun h => nomatch h) st rfl⟩
    | .cook cm => ⟨.mutar, .cook_permitted_rabbinic_meat dm .chayahMilk dl cm rfl⟩
    | .benefit st =>
      ⟨.mutar, .benefit_permitted_non_doraisa .rabbinicMeat dm .chayahMilk dl st rfl
        (fun ⟨hmc, _, _⟩ => nomatch hmc)⟩

/-- **Exact Intrinsic Soundness Theorem:** `deriveIntrinsic` agrees identically with
`intrinsicBasarBeChalav` across every `FoodMixture`, `MixtureAction`, and shita. -/
theorem deriveIntrinsic_eq_eval
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    (mix : FoodMixture) (act : MixtureAction) :
    (deriveIntrinsic mix act).1 = intrinsicBasarBeChalav mix act := by
  unfold deriveIntrinsic intrinsicBasarBeChalav
  have hm := deriveMeatClass_eq_classifyMeat mix.meat
  have hl := deriveMilkClass_eq_classifyMilk mix.liquid
  rw [← hm, ← hl]
  rcases deriveMeatClass mix.meat with ⟨mc, dm⟩
  rcases deriveMilkClass mix.liquid with ⟨ml, dl⟩
  cases mc <;> cases ml <;> cases act with
  | cook m =>
    cases m <;> rfl
  | eat st =>
    cases st with
    | cold => rfl
    | cooked m => cases m <;> rfl
  | benefit st =>
    cases st with
    | cold => rfl
    | cooked m => cases m <;> rfl

/-- Exhaustive typed anchor lookup for `resembledTorahDish` cases (zero wildcards on `MilkSubstance`). -/
private def marisAyinAnchor (mix : FoodMixture) : SourceAnchor :=
  match mix.liquid with
  | .pareveSubstitute => anchorYD87_3_rema_almond
  | .liveAnimalMilk .human _ => anchorYD87_4_human_milk
  | .liveAnimalMilk (.behemahTehorah _) _
  | .liveAnimalMilk .behemahTemeah _
  | .liveAnimalMilk .chayahTehorah _
  | .liveAnimalMilk .ofTahor _
  | .liveAnimalMilk .dagTahor _
  | .liveAnimalMilk .chagavTahor _
  | .deadAnimalMilk _
  | .maleAnimalMilk _
  | .rawWheyNesiuvai
  | .boiledClearWheyWater
  | .stomachMilkTzalul
  | .stomachMilkKarush => anchorYD87_4_rema_temeah

/-- Exhaustive helper collecting all *Mar'is Ayin* `DisputeSide`s consulted on a lookalike path
(zero wildcards on `Ruling`). -/
private def marisAyinDisputes
    [maRule : MarisAyinOnDerabananRule] [tem : MarisAyinOnTemeahRule]
    (mix : FoodMixture) (act : MixtureAction) (resembled : Ruling) : List DisputeSide :=
  let temSide : List DisputeSide :=
    if consultsMarisAyinOnTemeah mix act then [⟨disputeMarisAyinOnTemeah, tem.forbidsCookingLchatchila⟩]
    else []
  let derabSide : List DisputeSide :=
    match resembled with
    | .assur .derabanan => [⟨disputeMarisAyinOnDerabanan, maRule.appliesOnDerabanan⟩]
    | .assur .doraisa   => []
    | .mutar            => []
  temSide ++ derabSide

/-- Constructive `Type`-valued derivation of the full Siman 87 verdict (intrinsic + *Mar'is Ayin*). -/
inductive Siman87Deriv
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    (mix : FoodMixture) (act : MixtureAction) : ScopedVerdict → Type where
  | intrinsic_prohibits
      (tier : NormTier)
      (di : IntrinsicDeriv mix act (.assur tier)) :
      Siman87Deriv mix act (.applies .basarBeChalav tier di.anchor.toCitation)
  | no_maris_ayin
      (di : IntrinsicDeriv mix act .mutar)
      (h_none : resembledTorahDish mix act = none) :
      Siman87Deriv mix act (.notApplicable .basarBeChalav di.anchor.toCitation)
  | maris_ayin_resolved
      (di : IntrinsicDeriv mix act .mutar)
      (resembled : Ruling) (hekerEff : Bool) (cite : Citation)
      (h_some : resembledTorahDish mix act = some (resembled, hekerEff, cite))
      (h_mutar : applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff = .mutar) :
      Siman87Deriv mix act
        (.notApplicable .marisAyin
          ⟨cite.source, "Mar'is Ayin does not prohibit here (Heker present or resembled case is not D'Oraisa)"⟩)
  | maris_ayin_prohibits
      (di : IntrinsicDeriv mix act .mutar)
      (resembled : Ruling) (hekerEff : Bool) (cite : Citation) (tier : NormTier)
      (h_some : resembledTorahDish mix act = some (resembled, hekerEff, cite))
      (h_assur : applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff = .assur tier) :
      Siman87Deriv mix act (.applies .marisAyin tier cite)

def Siman87Deriv.findings
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    {mix : FoodMixture} {act : MixtureAction} {v : ScopedVerdict} :
    Siman87Deriv mix act v → List IssurFinding
  | .intrinsic_prohibits .doraisa di =>
    [⟨.basarBeChalav, .doraisa .lav, di.anchor⟩]
  | .intrinsic_prohibits .derabanan di =>
    [⟨.basarBeChalav, .derabanan, di.anchor⟩]
  | .no_maris_ayin _ _ => []
  | .maris_ayin_resolved _ _ _ _ _ _ => []
  | .maris_ayin_prohibits _ _ _ _ .doraisa _ _ =>
    [⟨.marisAyin, .doraisa .lav, marisAyinAnchor mix⟩]
  | .maris_ayin_prohibits _ _ _ _ .derabanan _ _ =>
    [⟨.marisAyin, .derabanan, marisAyinAnchor mix⟩]

def Siman87Deriv.toDerivationNode
    [MarisAyinOnDerabananRule] [tem : MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    {mix : FoodMixture} {act : MixtureAction} {v : ScopedVerdict} :
    Siman87Deriv mix act v → DerivationNode
  | .intrinsic_prohibits .doraisa di =>
    .node "YD87.verdict.intrinsic_doraisa"
      "Siman 87 Basar B'Chalav applies -> ASSUR (D'Oraisa — Lav)"
      di.anchor [("issur", "Basar B'Chalav"), ("severity", "D'Oraisa — Lav (Malkos)")] []
      [di.toDerivationNode]
  | .intrinsic_prohibits .derabanan di =>
    .node "YD87.verdict.intrinsic_derabanan"
      "Siman 87 Basar B'Chalav applies -> ASSUR (D'Rabbanan)"
      di.anchor [("issur", "Basar B'Chalav"), ("severity", "D'Rabbanan")] []
      [di.toDerivationNode]
  | .no_maris_ayin di _ =>
    let ds : List DisputeSide :=
      if consultsMarisAyinOnTemeah mix act then [⟨disputeMarisAyinOnTemeah, tem.forbidsCookingLchatchila⟩]
      else []
    .node "YD87.verdict.not_applicable"
      "Siman 87 Basar B'Chalav & Mar'is Ayin do not apply -> Not Applicable"
      di.anchor [("marisAyinLookalike", "none")] ds [di.toDerivationNode]
  | .maris_ayin_resolved di resembled hekerEff _ _ _ =>
    let anc := marisAyinAnchor mix
    let ds := marisAyinDisputes mix act resembled
    let reason :=
      match resembled with
      | .mutar =>
        "Resembled dish is itself permitted under Basar B'Chalav (no Mar'is Ayin)"
      | .assur .derabanan =>
        if mix.hasHeker && hekerEff then "Visible Heker resolves Mar'is Ayin"
        else "Resembled dish is only D'Rabbanan (Ein Mar'is Ayin b'Derabanan)"
      | .assur .doraisa =>
        "Visible Heker resolves Mar'is Ayin"
    .node "YD87.verdict.maris_ayin_resolved"
      s!"Mar'is Ayin resolved ({reason}) -> Not Applicable"
      anc
      [("resembledRuling", resembled.pretty), ("hasHeker", toString mix.hasHeker),
       ("hekerEffective", toString hekerEff)]
      ds [di.toDerivationNode]
  | .maris_ayin_prohibits di resembled hekerEff _ tier _ _ =>
    let anc := marisAyinAnchor mix
    let ds := marisAyinDisputes mix act resembled
    .node "YD87.verdict.maris_ayin_prohibits"
      s!"Mar'is Ayin applies -> ASSUR ({Ruling.pretty (.assur tier)})"
      anc
      [("resembledRuling", resembled.pretty), ("hasHeker", toString mix.hasHeker),
       ("hekerEffective", toString hekerEff)]
      ds [di.toDerivationNode]

/-- Constructive deriver for Siman 87:1–9 returning both the `ScopedVerdict` and its
kernel-checked `Siman87Deriv` proof tree. -/
def deriveSiman87
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    (mix : FoodMixture) (act : MixtureAction) :
    Σ v : ScopedVerdict, Siman87Deriv mix act v :=
  match deriveIntrinsic mix act with
  | ⟨.assur tier, di⟩ => ⟨_, .intrinsic_prohibits tier di⟩
  | ⟨.mutar, di⟩ =>
    match hr : resembledTorahDish mix act with
    | none => ⟨_, .no_maris_ayin di hr⟩
    | some (resembled, hekerEff, cite) =>
      match hma : applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff with
      | .mutar => ⟨_, .maris_ayin_resolved di resembled hekerEff cite hr hma⟩
      | .assur tier => ⟨_, .maris_ayin_prohibits di resembled hekerEff cite tier hr hma⟩

/-- Convert `deriveSiman87` into a uniform `CertifiedStep`. -/
def deriveSiman87Step
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    (mix : FoodMixture) (act : MixtureAction) : CertifiedStep :=
  let d := deriveSiman87 mix act
  { verdict := d.1, findings := d.2.findings, derivation := d.2.toDerivationNode }

/-- **Soundness Theorem (`deriveSiman87` vs. `evalBasarBeChalavRuling`):**
The proof-carrying Siman 87 deriver ALWAYS yields the exact same floor ruling as
`evalBasarBeChalavRuling`, for every `FoodMixture`, `MixtureAction`, and shita. -/
theorem deriveSiman87_floorRuling_eq_eval
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    (mix : FoodMixture) (act : MixtureAction) :
    (deriveSiman87 mix act).1.floorRuling = evalBasarBeChalavRuling mix act := by
  unfold deriveSiman87 evalBasarBeChalavRuling
  have hi := deriveIntrinsic_eq_eval mix act
  rw [← hi]
  rcases deriveIntrinsic mix act with ⟨r, di⟩
  cases r with
  | assur tier =>
    dsimp only
    cases hr : resembledTorahDish mix act with
    | none => rfl
    | some val =>
      rcases val with ⟨resembled, hekerEff, cite⟩
      simp [ScopedVerdict.floorRuling, applyMarisAyin]
  | mutar =>
    dsimp only
    split
    · rename_i hr
      simp [hr, ScopedVerdict.floorRuling]
    · rename_i resembled hekerEff cite hr
      simp only [hr]
      split
      · rename_i hma
        simp [hma, ScopedVerdict.floorRuling]
      · rename_i tier hma
        simp [hma, ScopedVerdict.floorRuling]

/-- **Soundness & Completeness Bridge to `BasarBeChalavProhibits`:**
The constructive `Type`-valued derivation forbids at tier `t` iff `BasarBeChalavProhibits mix act t`. -/
theorem deriveSiman87_iff_prohibits
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    (mix : FoodMixture) (act : MixtureAction) (t : NormTier) :
    (deriveSiman87 mix act).1.floorRuling = .assur t ↔ BasarBeChalavProhibits mix act t := by
  rw [deriveSiman87_floorRuling_eq_eval]
  exact evalBasarBeChalav_iff_prohibits mix act t

/-- **Anti-Drift Regression Theorem 1 (Fixes Live `intrinsicCitation` Bug):**
Under Mechaber (`male.isRabbinicMilk = true`), cooking chicken in `maleAnimalMilk`
derives `YD87.intrinsic.cook_permitted_rabbinic_meat` (citing SA YD 87:3 — cooking
poultry with milk is permitted), NEVER citing *hana'ah*! -/
theorem chicken_cooked_in_male_milk_cites_cook_not_hanaah :
    letI := ShitaMechaber.instMarisDerabanan
    letI := ShitaMechaber.instMarisTemeah
    letI := ShitaMechaber.instMaleMilk
    letI := ShitaMechaber.instRawWhey
    letI := ShitaMechaber.instStomachMilk
    let mix : FoodMixture :=
      ⟨⟨.ofTahor, .flesh⟩, .maleAnimalMilk (.behemahTehorah .shor), false, .lchatchila⟩
    let step := deriveSiman87Step mix (.cook .fire)
    step.verdict.floorRuling = .mutar ∧
    step.verdict.citation.source = anchorYD87_3_chayah_of.ref ∧
    "YD87.intrinsic.cook_permitted_rabbinic_meat" ∈ step.derivation.collectRuleIds ∧
    "YD87.intrinsic.benefit_permitted_non_doraisa" ∉ step.derivation.collectRuleIds := by
  decide

/-- **Anti-Drift Regression Theorem 2 (Fixes Live `intrinsicCitation` Bug):**
Under Mechaber (`male.isRabbinicMilk = true`), eating pork in `maleAnimalMilk`
derives `YD87.intrinsic.excluded_meat` (citing SA YD 87:3 — non-kosher animal
excluded from *Basar B'Chalav*), NEVER citing *hana'ah*! -/
theorem pork_eaten_in_male_milk_cites_excluded_meat_not_hanaah :
    letI := ShitaMechaber.instMarisDerabanan
    letI := ShitaMechaber.instMarisTemeah
    letI := ShitaMechaber.instMaleMilk
    letI := ShitaMechaber.instRawWhey
    letI := ShitaMechaber.instStomachMilk
    let mix : FoodMixture :=
      ⟨⟨.behemahTemeah, .flesh⟩, .maleAnimalMilk (.behemahTehorah .shor), false, .lchatchila⟩
    let step := deriveSiman87Step mix (.eat (.cooked .fire))
    step.verdict.floorRuling = .mutar ∧
    step.verdict.citation.source = anchorYD87_3_excluded.ref ∧
    "YD87.intrinsic.excluded_meat" ∈ step.derivation.collectRuleIds ∧
    "YD87.intrinsic.benefit_permitted_non_doraisa" ∉ step.derivation.collectRuleIds := by
  decide

/-! ### 9.4 Trace-Guided `DisputeTree CertifiedStep` & 4-Part `PsakReceipt` for Siman 87:1–9 -/

/-- Helper packaging a `Siman87Deriv` into a `CertifiedStep`. -/
private def mkSiman87CertifiedStep
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    {mix : FoodMixture} {act : MixtureAction} {v : ScopedVerdict}
    (d : Siman87Deriv mix act v) : CertifiedStep :=
  { verdict := v, findings := d.findings, derivation := d.toDerivationNode }

/-- Trace-guided `DisputeTree CertifiedStep` for Siman 87:1–9, querying ONLY the
atomic *machlokes* axes reached by control flow. -/
def deriveSiman87StepTree (mix : FoodMixture) (act : MixtureAction) :
    DisputeTree CertifiedStep := do
  let mws ← askMilkShita mix.liquid
  letI := mws.1
  letI := mws.2.1
  letI := mws.2.2
  match deriveIntrinsic mix act with
  | ⟨.assur tier, di⟩ =>
    letI : MarisAyinOnDerabananRule := ⟨false⟩
    letI : MarisAyinOnTemeahRule := ⟨false⟩
    pure (mkSiman87CertifiedStep (.intrinsic_prohibits tier di))
  | ⟨.mutar, di⟩ => do
    let tem ←
      if consultsMarisAyinOnTemeah mix act then do
        let b ← DisputeTree.ask disputeMarisAyinOnTemeah
        pure (MarisAyinOnTemeahRule.mk b)
      else
        pure (MarisAyinOnTemeahRule.mk false)
    letI := tem
    match hr : resembledTorahDish mix act with
    | none =>
      letI : MarisAyinOnDerabananRule := ⟨false⟩
      pure (mkSiman87CertifiedStep (.no_maris_ayin di hr))
    | some (resembled, hekerEff, cite) => do
      let maRule ←
        match resembled with
        | .assur .derabanan => do
          let b ← DisputeTree.ask disputeMarisAyinOnDerabanan
          pure (MarisAyinOnDerabananRule.mk b)
        | .assur .doraisa | .mutar =>
          pure (MarisAyinOnDerabananRule.mk false)
      letI := maRule
      match hma : applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff with
      | .mutar =>
        pure (mkSiman87CertifiedStep (.maris_ayin_resolved di resembled hekerEff cite hr hma))
      | .assur tier =>
        pure (mkSiman87CertifiedStep (.maris_ayin_prohibits di resembled hekerEff cite tier hr hma))

/-- **Certified Trace-Equivalence Theorem:** Evaluating `deriveSiman87StepTree` under
ANY valuation `v` yields the EXACT same floor ruling AND no spurious `PosekBoundary`
compared to `evalBasarBeChalavVerdict` under `v`. -/
theorem deriveSiman87StepTree_eval_floorRuling
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool) :
    ((deriveSiman87StepTree mix act).eval v).verdict.floorRuling =
      (@evalBasarBeChalavVerdict
        ⟨v disputeMarisAyinOnDerabanan.id⟩
        ⟨v disputeMarisAyinOnTemeah.id⟩
        ⟨v disputeMaleAnimalMilk.id⟩
        ⟨v disputeRawWhey.id⟩
        ⟨v disputeLiquidStomachMilk.id⟩
        mix act).floorRuling ∧
    (∀ iss f q c, ((deriveSiman87StepTree mix act).eval v).verdict ≠ .needsPosek iss f q c) := by
  constructor
  · rw [← evalBasarBeChalavVerdictTree_eval mix act v]
    unfold deriveSiman87StepTree evalBasarBeChalavVerdictTree
    simp only [Bind.bind, Pure.pure, DisputeTree.eval_bind]
    let mws := (askMilkShita mix.liquid).eval v
    letI := mws.1
    letI := mws.2.1
    letI := mws.2.2
    have hi : (deriveIntrinsic mix act).1 = intrinsicBasarBeChalav mix act :=
      deriveIntrinsic_eq_eval mix act
    rw [← hi]
    rcases deriveIntrinsic mix act with ⟨r, di⟩
    cases r with
    | assur tier => rfl
    | mutar =>
      cases htem : consultsMarisAyinOnTemeah mix act
      · simp only [Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_bind, DisputeTree.eval_leaf]
        letI : MarisAyinOnTemeahRule := ⟨false⟩
        split
        · rename_i hr
          simp [hr, mkSiman87CertifiedStep, ScopedVerdict.floorRuling]
        · rename_i resembled hekerEff cite hr
          simp only [hr]
          cases resembled with
          | mutar =>
            simp only [DisputeTree.eval_bind, DisputeTree.eval_leaf]
            split <;> rename_i hma <;> simp [hma, mkSiman87CertifiedStep, ScopedVerdict.floorRuling]
          | assur t =>
            cases t with
            | doraisa =>
              simp only [DisputeTree.eval_bind, DisputeTree.eval_leaf]
              split <;> rename_i hma <;> simp [hma, mkSiman87CertifiedStep, ScopedVerdict.floorRuling]
            | derabanan =>
              simp only [DisputeTree.eval_bind, DisputeTree.eval_ask]
              split <;> rename_i hma <;> simp [hma, mkSiman87CertifiedStep, ScopedVerdict.floorRuling]
      · simp only [↓reduceIte, DisputeTree.eval_bind, DisputeTree.eval_ask]
        letI : MarisAyinOnTemeahRule := ⟨v disputeMarisAyinOnTemeah.id⟩
        split
        · rename_i hr
          simp [hr, mkSiman87CertifiedStep, ScopedVerdict.floorRuling]
        · rename_i resembled hekerEff cite hr
          simp only [hr]
          cases resembled with
          | mutar =>
            simp only [DisputeTree.eval_bind, DisputeTree.eval_leaf]
            split <;> rename_i hma <;> simp [hma, mkSiman87CertifiedStep, ScopedVerdict.floorRuling]
          | assur t =>
            cases t with
            | doraisa =>
              simp only [DisputeTree.eval_bind, DisputeTree.eval_leaf]
              split <;> rename_i hma <;> simp [hma, mkSiman87CertifiedStep, ScopedVerdict.floorRuling]
            | derabanan =>
              simp only [DisputeTree.eval_bind, DisputeTree.eval_ask]
              split <;> rename_i hma <;> simp [hma, mkSiman87CertifiedStep, ScopedVerdict.floorRuling]
  · intro iss f q c
    unfold deriveSiman87StepTree
    simp only [Bind.bind, Pure.pure, DisputeTree.eval_bind]
    let mws := (askMilkShita mix.liquid).eval v
    letI := mws.1
    letI := mws.2.1
    letI := mws.2.2
    rcases deriveIntrinsic mix act with ⟨r, di⟩
    cases r with
    | assur tier => simp [mkSiman87CertifiedStep]
    | mutar =>
      cases consultsMarisAyinOnTemeah mix act
      · simp only [Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_bind, DisputeTree.eval_leaf]
        split
        · simp [mkSiman87CertifiedStep]
        · rename_i resembled hekerEff cite hr
          cases resembled with
          | mutar =>
            simp only [DisputeTree.eval_bind, DisputeTree.eval_leaf]
            split <;> simp [mkSiman87CertifiedStep]
          | assur t =>
            cases t <;> simp only [DisputeTree.eval_bind, DisputeTree.eval_leaf, DisputeTree.eval_ask] <;>
              (split <;> simp [mkSiman87CertifiedStep])
      · simp only [↓reduceIte, DisputeTree.eval_bind, DisputeTree.eval_ask]
        split
        · simp [mkSiman87CertifiedStep]
        · rename_i resembled hekerEff cite hr
          cases resembled with
          | mutar =>
            simp only [DisputeTree.eval_bind, DisputeTree.eval_leaf]
            split <;> simp [mkSiman87CertifiedStep]
          | assur t =>
            cases t <;> simp only [DisputeTree.eval_bind, DisputeTree.eval_leaf, DisputeTree.eval_ask] <;>
              (split <;> simp [mkSiman87CertifiedStep])

/-- Multi-issur proof-carrying `DisputeTree CertifiedPsak` combining `BasicKashrus` + `Siman87`. -/
def evalSiman87CertifiedTree (mix : FoodMixture) (act : MixtureAction) :
    DisputeTree CertifiedPsak :=
  combineCertifiedTrees
    ((deriveBasicKashrusSteps mix act).map DisputeTree.leaf ++ [deriveSiman87StepTree mix act])

/-- **End-to-End Receipt-Tree Equivalence Theorem (`Siman87`):**
For EVERY `Shita87`, `FoodMixture`, and `MixtureAction`, the simplified proof-carrying
tree `evalSiman87CertifiedTree` produces the EXACT same `ruling` as `evalFullPsakWithShita`. -/
theorem evalSiman87CertifiedTree_eval_ruling
    (s : Shita87) (mix : FoodMixture) (act : MixtureAction) :
    (((evalSiman87CertifiedTree mix act).simplifyCertified).eval s.toValuation).result.ruling =
    (evalFullPsakWithShita s mix act).ruling := by
  have h1 := congrArg Prod.fst
    (DisputeTree.simplifyCertified_eval_outcomeKey s.toValuation (evalSiman87CertifiedTree mix act))
  dsimp only [CertifiedPsak.outcomeKey] at h1
  rw [h1]
  unfold evalSiman87CertifiedTree
  have h2 := congrArg Prod.fst
    (combineCertifiedTrees_eval_outcomeKey s.toValuation
      ((deriveBasicKashrusSteps mix act).map DisputeTree.leaf ++ [deriveSiman87StepTree mix act]))
  dsimp only [CertifiedPsak.outcomeKey] at h2
  rw [h2, combineCertifiedSteps_result_eq_combineVerdicts]
  rcases s with ⟨⟨b1⟩, ⟨b2⟩, ⟨b3⟩, ⟨b4⟩, ⟨b5⟩⟩
  unfold evalFullPsakWithShita evalFullPsak evalBasicKashrus deriveBasicKashrusSteps
  simp only [List.map_cons, List.map_nil,
             DisputeTree.eval_leaf, List.cons_append, List.nil_append,
             combineVerdicts, List.foldl_cons, List.foldl_nil, combineStep,
             deriveMeatBasicKashrus_eq_eval, deriveMilkBasicKashrus_eq_eval]
  have hstep := (deriveSiman87StepTree_eval_floorRuling mix act
    (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation).1
  have hv1 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation disputeMarisAyinOnDerabanan.id = b1 := rfl
  have hv2 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation disputeMarisAyinOnTemeah.id = b2 := rfl
  have hv3 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation disputeMaleAnimalMilk.id = b3 := rfl
  have hv4 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation disputeRawWhey.id = b4 := rfl
  have hv5 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation disputeLiquidStomachMilk.id = b5 := rfl
  rw [hv1, hv2, hv3, hv4, hv5] at hstep
  rw [hstep]

def siman87CheckedDomains : List String :=
  [ "Ma'achalos Asuros (SA YD 79, 81)"
  , "Dam / Blood (SA YD 66:1, 9–10)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)" ]

def siman87UncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Salting / Melichah & Blood Removal (SA YD 69–78)"
  , "Tola'im / Insects (SA YD 84)"
  , "Waiting Times Between Meat & Dairy (SA YD 89)"
  , "Ta'aruvos, Bitul b'Shishim & Chanan in Multi-Ingredient Pots (SA YD 92, 98–101)"
  , "Utensil Bliyos & Nat bar Nat (SA YD 95–96, 103)"
  , "Bishul Akum, Chalav Akum & Tevilas Keilim (SA YD 113–120)" ]

def siman87AssumedMetzius : List String :=
  [ "Input species, anatomical part, milk provenance, cooking method, and Heker reflect verified physical metzius."
  , "No unlisted forbidden ingredients, utensil bliyos, or unmodeled Nosei Keilim chumros apply."
  , "Fidelity of formal rules to primary SA/Rema texts is part of the human-reviewed model TCB." ]

/-- **Primary Phase-1 Receipt API (Siman 87:1–9 + `BasicKashrus`):**
Produces a complete 4-part `PsakReceipt` with constructive proof trees, fine-grained
`ProhibitionSeverity` rungs, all active *shemos issur*, and explicit TCB/scope boundaries. -/
def evalSiman87Receipt (title : String) (mix : FoodMixture) (act : MixtureAction) : PsakReceipt :=
  let tree := (evalSiman87CertifiedTree mix act).simplifyCertified
  { schemaVersion := 1
    title := title
    scenarioFacts := mix.toScenarioFacts act
    checkedDomains := siman87CheckedDomains
    uncheckedDomains := siman87UncheckedDomains
    assumedMetzius := siman87AssumedMetzius
    taintReasons := []
    positions := tree.toCertifiedPositions [] }

/-! ### 9.5 Constructive Se'if 10–11 Rennet Derivation (`RennetDeriv`) & Receipt -/

def CheeseRennet.pretty : CheeseRennet → String
  | .stomachMilkSaltedCurdledKarush => "salted curdled stomach milk (karush / pirsha, YD 87:10)"
  | .stomachMilkSaltedLiquidTzalul  => "salted liquid stomach milk (tzalul, YD 87:10)"
  | .kosherStomachSkinOrHaKeivah    => "kosher slaughtered stomach skin (or ha'keivah, YD 87:11)"
  | .forbiddenStomachSkinNeveilah   => "forbidden neveilah stomach skin (ma'amid d'issura, YD 87:11)"

def prettyEpistemic : Epistemic → String
  | .vadaiTrue  => "Certain: Yes (Vadai)"
  | .vadaiFalse => "Certain: No (Vadai)"
  | .safek      => "Uncertain (Safek)"

/-- Constructive `Type`-valued derivation for Se'if 10–11 cheese rennet evaluation,
carrying exact `Nat` 60× arithmetic witnesses! -/
inductive RennetDeriv
    (rennet : CheeseRennet) (milkVol rennetVol : Nat)
    (hasPermittedCoagulantAlso : Bool) (permittedAloneSufficient : Epistemic) :
    ScopedVerdict → Type where
  | karush_pirsha (h : rennet = .stomachMilkSaltedCurdledKarush) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.notApplicable .basarBeChalav anchorYD87_10_karush_rennet.toCitation)
  | tzalul_bitul_ok
      (h : rennet = .stomachMilkSaltedLiquidTzalul)
      (h60 : hasSixtyFold milkVol rennetVol = true) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.notApplicable .basarBeChalav anchorYD87_10_tzalul_ok.toCitation)
  | tzalul_below_60
      (h : rennet = .stomachMilkSaltedLiquidTzalul)
      (h60 : hasSixtyFold milkVol rennetVol = false) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.applies .basarBeChalav .derabanan anchorYD87_10_tzalul_assur.toCitation)
  | kosher_skin_bitul_ok
      (h : rennet = .kosherStomachSkinOrHaKeivah)
      (h60 : rennetVol = 0 ∨ hasSixtyFold milkVol rennetVol = true) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.notApplicable .basarBeChalav anchorYD87_11_kosher_ok.toCitation)
  | kosher_skin_below_60
      (h : rennet = .kosherStomachSkinOrHaKeivah)
      (hpos : rennetVol ≠ 0) (h60 : hasSixtyFold milkVol rennetVol = false) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.applies .basarBeChalav .derabanan anchorYD87_11_kosher_assur.toCitation)
  | neveilah_zero_vol
      (h : rennet = .forbiddenStomachSkinNeveilah) (h0 : rennetVol = 0) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.notApplicable .maachalosAsuros anchorYD87_11_neveilah_zero.toCitation)
  | neveilah_sole_maamid
      (h : rennet = .forbiddenStomachSkinNeveilah)
      (h_no_perm : hasPermittedCoagulantAlso = false) (hpos : rennetVol ≠ 0) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.applies .maachalosAsuros .doraisa anchorYD87_11_neveilah_maamid.toCitation)
  | neveilah_zvzg_sufficient_ok
      (h : rennet = .forbiddenStomachSkinNeveilah)
      (h_perm : hasPermittedCoagulantAlso = true)
      (h_suff : permittedAloneSufficient = .vadaiTrue)
      (hpos : rennetVol ≠ 0)
      (h60 : hasSixtyFold milkVol rennetVol = true) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.notApplicable .maachalosAsuros anchorYD87_11_zvzg_ok.toCitation)
  | neveilah_zvzg_below_60
      (h : rennet = .forbiddenStomachSkinNeveilah)
      (h_perm : hasPermittedCoagulantAlso = true)
      (h_suff : permittedAloneSufficient = .vadaiTrue ∨ permittedAloneSufficient = .safek)
      (hpos : rennetVol ≠ 0) (h60 : hasSixtyFold milkVol rennetVol = false) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.applies .maachalosAsuros .doraisa anchorYD87_11_zvzg_below60.toCitation)
  | neveilah_zvzg_insufficient
      (h : rennet = .forbiddenStomachSkinNeveilah)
      (h_perm : hasPermittedCoagulantAlso = true)
      (h_suff : permittedAloneSufficient = .vadaiFalse)
      (hpos : rennetVol ≠ 0) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.applies .maachalosAsuros .doraisa anchorYD87_11_zvzg_insufficient.toCitation)
  | neveilah_zvzg_safek_posek_boundary
      (h : rennet = .forbiddenStomachSkinNeveilah)
      (h_perm : hasPermittedCoagulantAlso = true)
      (h_suff : permittedAloneSufficient = .safek)
      (hpos : rennetVol ≠ 0) (h60 : hasSixtyFold milkVol rennetVol = true) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.needsPosek .maachalosAsuros (.assur .doraisa)
          "60x milk is present, but it is uncertain whether the permitted coagulant alone could set the cheese (Shach vs. Taz YD 87:11; Hefsed Merubah) — fail-safe D'Oraisa unless a Posek rules leniently."
          anchorYD87_11_zvzg_safek.toCitation)

def RennetDeriv.findings
    {rennet : CheeseRennet} {milkVol rennetVol : Nat}
    {hasPerm : Bool} {suff : Epistemic} {v : ScopedVerdict} :
    RennetDeriv rennet milkVol rennetVol hasPerm suff v → List IssurFinding
  | .karush_pirsha _                               => []
  | .tzalul_bitul_ok _ _                           => []
  | .tzalul_below_60 _ _                           => [⟨.basarBeChalav, .derabanan, anchorYD87_10_tzalul_assur⟩]
  | .kosher_skin_bitul_ok _ _                      => []
  | .kosher_skin_below_60 _ _ _                    => [⟨.basarBeChalav, .derabanan, anchorYD87_11_kosher_assur⟩]
  | .neveilah_zero_vol _ _                         => []
  | .neveilah_sole_maamid _ _ _                    => [⟨.maachalosAsuros, .doraisa .lav, anchorYD87_11_neveilah_maamid⟩]
  | .neveilah_zvzg_sufficient_ok _ _ _ _ _         => []
  | .neveilah_zvzg_below_60 _ _ _ _ _              => [⟨.maachalosAsuros, .doraisa .lav, anchorYD87_11_zvzg_below60⟩]
  | .neveilah_zvzg_insufficient _ _ _ _            => [⟨.maachalosAsuros, .doraisa .lav, anchorYD87_11_zvzg_insufficient⟩]
  | .neveilah_zvzg_safek_posek_boundary _ _ _ _ _  => [⟨.maachalosAsuros, .doraisa .lav, anchorYD87_11_zvzg_safek⟩]

def RennetDeriv.toDerivationNode
    {rennet : CheeseRennet} {milkVol rennetVol : Nat}
    {hasPerm : Bool} {suff : Epistemic} {v : ScopedVerdict} :
    RennetDeriv rennet milkVol rennetVol hasPerm suff v → DerivationNode
  | .karush_pirsha _ =>
    .node "YD87.rennet.karush_pirsha"
      "Curdled stomach milk (karush) is mere pirsha -> Not Applicable (no 60x needed)"
      anchorYD87_10_karush_rennet [("rennet", rennet.pretty)] [] []
  | .tzalul_bitul_ok _ _ =>
    .node "YD87.rennet.tzalul_bitul_ok"
      "Salted liquid stomach milk nullified in 60x -> Not Applicable"
      anchorYD87_10_tzalul_ok
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("threshold_60x", s!"60 * {rennetVol} = {60 * rennetVol}"),
       ("witness", s!"{milkVol} >= {60 * rennetVol}")] [] []
  | .tzalul_below_60 _ _ =>
    .node "YD87.rennet.tzalul_below_60"
      "Salted liquid stomach milk lacks 60x -> ASSUR (D'Rabbanan)"
      anchorYD87_10_tzalul_assur
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("threshold_60x", s!"60 * {rennetVol} = {60 * rennetVol}"),
       ("witness", s!"{milkVol} < {60 * rennetVol}")] [] []
  | .kosher_skin_bitul_ok _ _ =>
    .node "YD87.rennet.kosher_skin_bitul_ok"
      "Kosher stomach skin is nullified in 60x -> Not Applicable"
      anchorYD87_11_kosher_ok
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("threshold_60x", s!"60 * {rennetVol} = {60 * rennetVol}"),
       ("witness", s!"{milkVol} >= {60 * rennetVol}")] [] []
  | .kosher_skin_below_60 _ _ _ =>
    .node "YD87.rennet.kosher_skin_below_60"
      "Kosher stomach skin lacks 60x -> ASSUR (D'Rabbanan)"
      anchorYD87_11_kosher_assur
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("threshold_60x", s!"60 * {rennetVol} = {60 * rennetVol}"),
       ("witness", s!"{milkVol} < {60 * rennetVol}")] [] []
  | .neveilah_zero_vol _ _ =>
    .node "YD87.rennet.neveilah_zero_vol"
      "Zero forbidden rennet volume -> Not Applicable"
      anchorYD87_11_neveilah_zero [("rennetVol", "0")] [] []
  | .neveilah_sole_maamid _ _ _ =>
    .node "YD87.rennet.neveilah_sole_maamid"
      "Forbidden neveilah skin is sole active Ma'amid (lo batel even in 1000x) -> ASSUR (D'Oraisa — Lav)"
      anchorYD87_11_neveilah_maamid
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("hasPermittedCoagulantAlso", "false")] [] []
  | .neveilah_zvzg_sufficient_ok _ _ _ _ _ =>
    .node "YD87.rennet.neveilah_zvzg_sufficient_ok"
      "Zeh V'Zeh Gorem with independently sufficient permitted coagulant + 60x bitul -> Not Applicable (b'dieved)"
      anchorYD87_11_zvzg_ok
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("threshold_60x", s!"60 * {rennetVol} = {60 * rennetVol}"),
       ("witness", s!"{milkVol} >= {60 * rennetVol}"),
       ("permittedAloneSufficient", prettyEpistemic suff)] [] []
  | .neveilah_zvzg_below_60 _ _ _ _ _ =>
    .node "YD87.rennet.neveilah_zvzg_below_60"
      "Below 60x against forbidden rennet despite Zeh V'Zeh Gorem -> ASSUR (D'Oraisa — Lav)"
      anchorYD87_11_zvzg_below60
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("threshold_60x", s!"60 * {rennetVol} = {60 * rennetVol}"),
       ("witness", s!"{milkVol} < {60 * rennetVol}")] [] []
  | .neveilah_zvzg_insufficient _ _ _ _ =>
    .node "YD87.rennet.neveilah_zvzg_insufficient"
      "Permitted coagulant could not set cheese alone -> neveilah remains active Ma'amid (lo batel) -> ASSUR (D'Oraisa — Lav)"
      anchorYD87_11_zvzg_insufficient
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("permittedAloneSufficient", prettyEpistemic suff)] [] []
  | .neveilah_zvzg_safek_posek_boundary _ _ _ _ _ =>
    .node "YD87.rennet.neveilah_zvzg_safek_posek_boundary"
      "60x milk present, but permitted coagulant sufficiency is Safek -> POSEK BOUNDARY (Fail-safe D'Oraisa — Lav)"
      anchorYD87_11_zvzg_safek
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("threshold_60x", s!"60 * {rennetVol} = {60 * rennetVol}"),
       ("witness", s!"{milkVol} >= {60 * rennetVol}"),
       ("permittedAloneSufficient", prettyEpistemic suff)] [] []

/-- Exhaustive constructive deriver for Se'if 10–11 cheese rennet (*b'dieved*).
Always dispatches `rennetVol = 0` on `forbiddenStomachSkinNeveilah` to `neveilah_zero_vol`. -/
def deriveSiman87CheeseRennetBdieved
    (rennet : CheeseRennet) (milkVol rennetVol : Nat)
    (hasPermittedCoagulantAlso : Bool)
    (permittedAloneSufficient : Epistemic := .vadaiTrue) :
    Σ v : ScopedVerdict,
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient v :=
  match rennet with
  | .stomachMilkSaltedCurdledKarush => ⟨_, .karush_pirsha rfl⟩
  | .stomachMilkSaltedLiquidTzalul =>
    match h60 : hasSixtyFold milkVol rennetVol with
    | true  => ⟨_, .tzalul_bitul_ok rfl h60⟩
    | false => ⟨_, .tzalul_below_60 rfl h60⟩
  | .kosherStomachSkinOrHaKeivah =>
    match h0 : rennetVol with
    | 0 => ⟨_, .kosher_skin_bitul_ok rfl (Or.inl rfl)⟩
    | n + 1 =>
      match h60 : hasSixtyFold milkVol (n + 1) with
      | true  => ⟨_, .kosher_skin_bitul_ok rfl (Or.inr h60)⟩
      | false => ⟨_, .kosher_skin_below_60 rfl (by omega) h60⟩
  | .forbiddenStomachSkinNeveilah =>
    match h0 : rennetVol with
    | 0 => ⟨_, .neveilah_zero_vol rfl rfl⟩
    | n + 1 =>
      match hperm : hasPermittedCoagulantAlso with
      | false => ⟨_, .neveilah_sole_maamid rfl rfl (by omega)⟩
      | true =>
        match hsuff : permittedAloneSufficient with
        | .vadaiTrue =>
          match h60 : hasSixtyFold milkVol (n + 1) with
          | true  => ⟨_, .neveilah_zvzg_sufficient_ok rfl rfl rfl (by omega) h60⟩
          | false => ⟨_, .neveilah_zvzg_below_60 rfl rfl (Or.inl rfl) (by omega) h60⟩
        | .vadaiFalse =>
          ⟨_, .neveilah_zvzg_insufficient rfl rfl rfl (by omega)⟩
        | .safek =>
          match h60 : hasSixtyFold milkVol (n + 1) with
          | false => ⟨_, .neveilah_zvzg_below_60 rfl rfl (Or.inr rfl) (by omega) h60⟩
          | true  => ⟨_, .neveilah_zvzg_safek_posek_boundary rfl rfl rfl (by omega) h60⟩

/-- Helper distinguishing open `PosekBoundary` verdicts from fully formal ones. -/
private def isNeedsPosekVerdict : ScopedVerdict → Bool
  | .needsPosek _ _ _ _ => true
  | .notApplicable _ _  => false
  | .applies _ _ _      => false

/-- **Strong Rennet Soundness Theorem (Floor Ruling AND `PosekBoundary` Equivalence):**
`deriveSiman87CheeseRennetBdieved` agrees with `evalSiman87CheeseRennetBdieved` on BOTH
`floorRuling` AND `isNeedsPosekVerdict` (cannot silently drop a `PosekBoundary`!) for ALL inputs. -/
theorem deriveSiman87CheeseRennet_eq_eval
    (rennet : CheeseRennet) (milkVol rennetVol : Nat)
    (hasPermittedCoagulantAlso : Bool)
    (permittedAloneSufficient : Epistemic) :
    let vd := (deriveSiman87CheeseRennetBdieved rennet milkVol rennetVol
        hasPermittedCoagulantAlso permittedAloneSufficient).1
    let ve := evalSiman87CheeseRennetBdieved rennet milkVol rennetVol
        hasPermittedCoagulantAlso permittedAloneSufficient
    vd.floorRuling = ve.floorRuling ∧ isNeedsPosekVerdict vd = isNeedsPosekVerdict ve := by
  dsimp only
  cases rennet with
  | stomachMilkSaltedCurdledKarush => exact ⟨rfl, rfl⟩
  | stomachMilkSaltedLiquidTzalul =>
    unfold deriveSiman87CheeseRennetBdieved evalSiman87CheeseRennetBdieved
    split <;> rename_i h60 <;> simp [h60, ScopedVerdict.floorRuling, isNeedsPosekVerdict]
  | kosherStomachSkinOrHaKeivah =>
    unfold deriveSiman87CheeseRennetBdieved evalSiman87CheeseRennetBdieved applyMaamidAndBitul
    cases rennetVol with
    | zero => exact ⟨rfl, rfl⟩
    | succ n =>
      have hne : (n + 1 == 0) = false := by simp
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      split <;> rename_i h60 <;> simp [h60, ScopedVerdict.floorRuling, isNeedsPosekVerdict]
  | forbiddenStomachSkinNeveilah =>
    unfold deriveSiman87CheeseRennetBdieved evalSiman87CheeseRennetBdieved applyMaamidAndBitul
    cases rennetVol with
    | zero => exact ⟨rfl, rfl⟩
    | succ n =>
      have hne : (n + 1 == 0) = false := by simp
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases hasPermittedCoagulantAlso with
      | false =>
        simp [ScopedVerdict.floorRuling, isNeedsPosekVerdict]
      | true =>
        cases permittedAloneSufficient with
        | vadaiTrue =>
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          split <;> rename_i h60 <;> simp [h60, ScopedVerdict.floorRuling, isNeedsPosekVerdict]
        | vadaiFalse =>
          exact ⟨rfl, rfl⟩
        | safek =>
          dsimp only
          split <;> rename_i h60 <;> simp [h60, ScopedVerdict.floorRuling, isNeedsPosekVerdict]

/-- **4-Part `PsakReceipt` Entrypoint for Siman 87:10–11 Cheese Rennet (*B'Dieved*).**
Emits context-relevant `scenarioFacts` (never showing `permittedAloneSufficient` when
no permitted coagulant is present, nor a misleading 60× threshold for `karush` or sole `ma'amid`). -/
def evalSiman87RennetReceipt
    (title : String) (rennet : CheeseRennet)
    (milkVol rennetVol : Nat)
    (hasPermittedCoagulantAlso : Bool)
    (permittedAloneSufficient : Epistemic := .vadaiTrue) : PsakReceipt :=
  let d := deriveSiman87CheeseRennetBdieved rennet milkVol rennetVol
    hasPermittedCoagulantAlso permittedAloneSufficient
  let step : CertifiedStep :=
    { verdict := d.1, findings := d.2.findings, derivation := d.2.toDerivationNode }
  let cp := combineCertifiedSteps [step]
  let bitulRelevant : Bool :=
    match rennet with
    | .stomachMilkSaltedCurdledKarush => false
    | .stomachMilkSaltedLiquidTzalul  => true
    | .kosherStomachSkinOrHaKeivah    => true
    | .forbiddenStomachSkinNeveilah   => hasPermittedCoagulantAlso
  let rennetVolStr :=
    if bitulRelevant then s!"{rennetVol} units (60x threshold = {60 * rennetVol})"
    else s!"{rennetVol} units"
  let zvzgFacts : List (String × String) :=
    match rennet with
    | .forbiddenStomachSkinNeveilah =>
      [ ("Permitted Coagulant Also Present", if hasPermittedCoagulantAlso then "Yes" else "No") ] ++
      (if hasPermittedCoagulantAlso then
         [ ("Permitted Coagulant Alone Sufficient", prettyEpistemic permittedAloneSufficient) ]
       else [])
    | .stomachMilkSaltedCurdledKarush
    | .stomachMilkSaltedLiquidTzalul
    | .kosherStomachSkinOrHaKeivah => []
  { schemaVersion := 1
    title := title
    scenarioFacts :=
      [ ("Rennet Source", rennet.pretty)
      , ("Milk Volume", s!"{milkVol} units")
      , ("Rennet Volume", rennetVolStr) ] ++
      zvzgFacts ++
      [ ("Context", "B'Dieved (after the fact)") ]
    checkedDomains :=
      [ "Cheese Rennet, Ma'amid & Zeh V'Zeh Gorem (SA & Rema YD 87:10–11)" ]
    uncheckedDomains :=
      [ "Gevinas Akum (SA YD 115:2)"
      , "Chalav Akum (SA YD 115:1)"
      , "Utensil Bliyos & Vat Kashrus (SA YD 95–96, 121)"
      , "Other Ta'aruvos / Intentional Nullification (SA YD 99:5)" ]
    assumedMetzius :=
      [ "Milk and rennet volumes are measured accurately in identical units."
      , "Rennet classification (karush vs. tzalul, kosher vs. neveilah skin) reflects verified metzius."
      , "Cheese was already curdled (b'dieved); no intentional nullification (Ein Mevatlin)." ]
    taintReasons := []
    positions :=
      [{ assumptions := []
         status := deriveStatusTier cp.result cp.activeFindings
         result := cp.result
         activeFindings := cp.activeFindings
         derivations := cp.derivations }] }

end HalachaLib.YorehDeah.Siman87
