import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman87

/-!
# `HalachaLib.Text.YorehDeah.Siman87` — Display Helpers, Dispute Labels, Primary-Source Anchors & Scope Cards

All human-readable prose, citation cards (`SourceAnchor`), dispute metadata (`DisputeMeta`),
receipt scope boundaries, and the rennet citation adapter for SA & Rema YD 87:1–11.
Strictly separated from `Spec/YorehDeah/Siman87.lean` and `Proofs/YorehDeah/Siman87.lean`
for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman87

open HalachaLib

/-! ## 1. Display Helpers -/

def CheeseRennet.pretty : CheeseRennet → String
  | .stomachMilkSaltedCurdledKarush => "salted curdled stomach milk (karush / pirsha, YD 87:10)"
  | .stomachMilkSaltedLiquidTzalul  => "salted liquid stomach milk (tzalul, YD 87:10)"
  | .kosherStomachSkinOrHaKeivah    => "kosher slaughtered stomach skin (or ha'keivah, YD 87:11)"
  | .forbiddenStomachSkinNeveilah   => "forbidden neveilah stomach skin (ma'amid d'issura, YD 87:11)"

def prettyEpistemic : Epistemic → String
  | .vadaiTrue  => "Certain: Yes (Vadai)"
  | .vadaiFalse => "Certain: No (Vadai)"
  | .safek      => "Uncertain (Safek)"

/-! ## 2. Active *Machlokes* Display Metadata (`DisputeMeta`, 8 Axes) -/

def disputeMarisAyinOnDerabanan : DisputeMeta :=
  { id := "Core.marisAyinOnDerabanan", title := "Mar'is Ayin on D'Rabbanan Prohibitions", source := "Rema YD 87:3 vs. Shach (YD 87:6) & Maharshal"
    trueLabel := "Mar'is Ayin applies even when resembled case is D'Rabbanan", trueAnchors := ["Shach (YD 87:6)", "Maharshal (Yam Shel Shlomo Chullin 8:52)"]
    falseLabel := "Ein Mar'is Ayin b'Derabanan (no Mar'is Ayin for Rabbinic cases)", falseAnchors := ["Rema (YD 87:3)", "Pri Chadash"] }

def disputeNeveilahInMilkHanaah : DisputeMeta :=
  { id := "YD87:3.neveilahInMilkHanaah", title := "Deriving Benefit (Hana'ah) from Neveilah Kosher Livestock Fire-Cooked in Milk", source := "Chasam Sofer (YD 92) & Kanfei Yonah vs. Rambam (Kerisus 3:4), Dagul Merevava & Aruch HaShulchan (87:12)"
    trueLabel := "Assur D'Oraisa b'hana'ah (issur hana'ah takes effect on neveilah cooked in milk)", trueAnchors := ["Chasam Sofer (Shu\"t YD 92)", "Kanfei Yonah (YD 87)", "Pri Megadim / Rashba / Ra'ah"]
    falseLabel := "Mutar b'hana'ah (ein issur chal al issur — Basar B'Chalav does not take effect on neveilah)", falseAnchors := ["Rambam (Perush HaMishnayos Kerisus 3:4)", "Dagul Merevava (YD 87:1)", "Aruch HaShulchan (YD 87:12)"] }

def disputeMarisAyinOnTemeah : DisputeMeta :=
  { id := "YD87:4.marisAyinOnTemeah", title := "Cooking Non-Kosher Meat/Milk L'Chatchila (Mar'is Ayin)", source := "SA YD 87:3 & Shach (YD 87:7) vs. Rema YD 87:4"
    trueLabel := "Forbidden l'chatchila due to Mar'is Ayin (kal v'chomer from human milk)", trueAnchors := ["Rema (YD 87:4)"]
    falseLabel := "Permitted to cook (no Basar B'Chalav and no Mar'is Ayin)", falseAnchors := ["Mechaber (SA 87:3)", "Shach (YD 87:7)", "Rambam/Rif", "Tosafos/Rosh"] }

def disputeUnlaidEggMeorahBgidin : DisputeMeta :=
  { id := "YD87:5.unlaidEggMeorahBgidin", title := "Unlaid Egg Attached to Sinews (Me'orah B'Gidin, White + Yolk)", source := "SA YD 87:5 vs. Shach (s.k. 10) & Taz/Maharshal (s.k. 6)"
    trueLabel := "Treated as Rabbinic poultry meat (Assur D'Rabbanan to eat with milk, even b'dieved)", trueAnchors := ["Shach (YD 87:5 s.k. 10)", "Taz/Maharshal (s.k. 6)", "Ashkenaz Poskim"]
    falseLabel := "Permitted with milk (complete egg with white + yolk even while attached to sinews)", falseAnchors := ["Mechaber (SA YD 87:5)", "Rambam/Rif", "Tosafos/Rosh"] }

def disputeUnlaidEggSoftShell : DisputeMeta :=
  { id := "YD87:5.unlaidEggSoftShell", title := "Detached Soft-Shelled Unlaid Egg (White + Yolk, No Hard Shell)", source := "SA YD 87:5 vs. Shach (s.k. 10, Rashbam/Mordechai/Issur v'Heter)"
    trueLabel := "Forbidden l'chatchila to eat with milk; permitted b'dieved", trueAnchors := ["Shach (YD 87:5 s.k. 10)", "Ashkenaz Poskim"]
    falseLabel := "Permitted even l'chatchila (detached with white + yolk is pareve)", falseAnchors := ["Mechaber (SA YD 87:5)", "Rambam/Rif", "Tosafos/Rosh"] }

def disputeMaleAnimalMilk : DisputeMeta :=
  { id := "YD87:6.maleAnimalMilk", title := "Male Animal Milk (Chalav Zachar)", source := "SA & Rema YD 87:6"
    trueLabel := "Treated as Rabbinic milk (patur aval assur D'Rabbanan)", trueAnchors := ["Mechaber (SA 87:6)", "Rambam/Rif", "Tosafos/Rosh"]
    falseLabel := "Not halachic milk at all (mutar even to eat)", falseAnchors := ["Rema (YD 87:6 Yesh Omrim)"] }

def disputeRawWhey : DisputeMeta :=
  { id := "YD87:8.rawWheyNesiuvai", title := "Raw First-Drainage Cheese Whey (Nesiuvai d'Chalva)", source := "SA YD 87:8 (Yesh Mi She'omer)"
    trueLabel := "Torah-tier milk (Assur D'Oraisa)", trueAnchors := ["Mechaber (SA 87:8)", "Tosafos/Rosh", "Rema"]
    falseLabel := "Rabbinic-tier milk (Assur D'Rabbanan)", falseAnchors := ["Rambam/Rif"] }

def disputeLiquidStomachMilk : DisputeMeta :=
  { id := "YD87:9.liquidStomachMilk", title := "Liquid Milk Found in Slaughtered Animal's Stomach (Tzalul)", source := "SA & Rema YD 87:9"
    trueLabel := "Assur D'Rabbanan", trueAnchors := ["Tosafos/Rosh", "Rema (YD 87:9)"]
    falseLabel := "Not halachic milk (mutar)", falseAnchors := ["Mechaber (SA 87:9)", "Rambam/Rif"] }

/-! ## 3. Primary-Source Citation Anchors (`SourceAnchor`, 48 Cards by Se'if) -/

def Seif01.anchorTorah : SourceAnchor :=
  { id := "SA.YD.87.1.torah", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:1–2", principle := "Fire-cooked kosher livestock flesh with kosher livestock milk is Assur D'Oraisa (Lav — cooking, eating, and hana'ah)" }
def Seif01.anchorCold : SourceAnchor :=
  { id := "SA.YD.87.1.cold", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:1", principle := "Eating uncooked meat and milk together is Assur D'Rabbanan" }
def Seif01.anchorHanaah : SourceAnchor :=
  { id := "REMA.YD.87.1.hanaah", corpus := .rema, division := "YD", ref := "Rema YD 87:1", principle := "Any Basar B'Chalav mixture that is not Assur D'Oraisa is permitted in hana'ah" }

def Seif02.anchorLivestock : SourceAnchor :=
  { id := "SA.YD.87.2.livestock", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:2", principle := "Kosher domesticated livestock (shor, seh, ez) flesh and live milk carry Torah Basar B'Chalav status" }

def Seif03a.anchorNeveilahCookTorah : SourceAnchor :=
  { id := "RAMBAM.MA.9.6.neveilah_cook", corpus := .rambam, division := "Ma'achalos Asuros", ref := "Rambam Ma'achalos Asuros 9:6 / Aruch HaShulchan YD 87:12", principle := "Cooking neveilah/treifah kosher livestock flesh in kosher milk over fire is Assur D'Oraisa (Lav) L'Kuli Alma" }
def Seif03a.anchorNeveilahEatEinIssur : SourceAnchor :=
  { id := "RAMBAM.MA.9.6.neveilah_eat_ein_issur", corpus := .rambam, division := "Ma'achalos Asuros", ref := "Rambam Ma'achalos Asuros 9:6", principle := "Basar B'Chalav eating lashes do not take effect on neveilah (ein issur chal al issur); eating remains Assur D'Oraisa (Lav) under Neveilah (Devarim 14:21 / YD 79)" }
def Seif03a.anchorNeveilahHanaahAssur : SourceAnchor :=
  { id := "CHASAM_SOFER.YD.92.neveilah_hanaah_assur", corpus := .noseiKeilim, division := "YD", ref := "Shu\"t Chasam Sofer YD 92 / Kanfei Yonah / Rashba", principle := "Deriving hana'ah from neveilah kosher livestock fire-cooked in milk is Assur D'Oraisa (issur hana'ah applies to neveilah)" }
def Seif03a.anchorNeveilahHanaahMutar : SourceAnchor :=
  { id := "RAMBAM.KERISUS.3.4.neveilah_hanaah_mutar", corpus := .rambam, division := "Perush HaMishnayos", ref := "Rambam Perush HaMishnayos Kerisus 3:4 / Dagul Merevava / Aruch HaShulchan YD 87:12", principle := "Deriving hana'ah from neveilah kosher livestock fire-cooked in milk is Mutar (ein issur chal al issur)" }
def Seif03a.anchorChayahOf : SourceAnchor :=
  { id := "SA.YD.87.3.chayah_of", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:3", principle := "Wild game (chayah) and poultry (of) are Assur D'Rabbanan to eat with milk, and permitted in cooking and hana'ah" }
def Seif03a.anchorChayahMilk : SourceAnchor :=
  { id := "RAMBAM.MA.9.4.chayah_milk", corpus := .rambam, division := "Ma'achalos Asuros", ref := "Rambam Ma'achalos Asuros 9:4 / Pri Chadash YD 87:2 / Aruch HaShulchan 87:9", principle := "Wild game (chayah) milk is Assur D'Rabbanan to eat with meat, and permitted in cooking and hana'ah" }
def Seif03a.anchorExcluded : SourceAnchor :=
  { id := "SA.YD.87.3.excluded", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:3", principle := "Non-kosher animals, fish, kosher locusts, and human flesh/milk are excluded from intrinsic Basar B'Chalav" }

def Seif03b.anchorRemaAlmond : SourceAnchor :=
  { id := "REMA.YD.87.3.almond", corpus := .rema, division := "YD", ref := "Rema YD 87:3", principle := "Pareve milk substitute (almond milk) with kosher livestock requires a visible Heker (almonds) for Mar'is Ayin" }
def Seif03b.anchorHekerResolved : SourceAnchor :=
  { id := "REMA.YD.87.3.maris_ayin_resolved", corpus := .rema, division := "YD", ref := "Rema YD 87:3", principle := "Mar'is Ayin does not prohibit when an effective Heker is present or under Ein Mar'is Ayin b'Derabanan" }
def Seif03b.anchorPareveSub : SourceAnchor :=
  { id := "REMA.YD.87.3.pareve_sub", corpus := .rema, division := "YD", ref := "Rema YD 87:3", principle := "Pareve milk substitute is not halachic milk (subject only to Mar'is Ayin when resembling a Torah dish)" }

def Seif04.anchorHumanMilk : SourceAnchor :=
  { id := "SA.YD.87.4.human_milk", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:4", principle := "Cooking or eating meat with human milk is forbidden l'chatchila due to Mar'is Ayin (no Heker overrides)" }
def Seif04.anchorRemaTemeah : SourceAnchor :=
  { id := "REMA.YD.87.4.temeah_cook", corpus := .rema, division := "YD", ref := "Rema YD 87:4", principle := "Cooking kosher livestock in non-kosher milk (or non-kosher flesh in kosher milk) is forbidden l'chatchila due to Mar'is Ayin" }

def Seif05.anchorUnfinishedEgg : SourceAnchor :=
  { id := "SA.YD.87.5.unfinished_egg", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:5", principle := "Unfinished yolk-only egg found inside a hen is treated as Rabbinic poultry meat (Assur D'Rabbanan to eat with milk)" }
def Seif05.anchorMeorahBgidinMechaber : SourceAnchor :=
  { id := "SA.YD.87.5.meorah_bgidin_mechaber", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:5 (Mechaber)", principle := "Complete unlaid egg (white + yolk) is permitted with milk even while attached to sinews (me'orah b'gidin)" }
def Seif05.anchorMeorahBgidinShachTaz : SourceAnchor :=
  { id := "SHACH_TAZ.YD.87.5.meorah_bgidin", corpus := .noseiKeilim, division := "YD", ref := "Shach (s.k. 10) & Taz/Maharshal (s.k. 6) YD 87:5", principle := "Unlaid egg still attached to hen's sinews (me'orah b'gidin) is treated as Rabbinic poultry meat (Assur D'Rabbanan to eat with milk, even b'dieved)" }
def Seif05.anchorSoftShellShachLchatchila : SourceAnchor :=
  { id := "SHACH.YD.87.5.soft_shell_lchatchila", corpus := .shach, division := "YD", ref := "Shach YD 87:5 (s.k. 10)", principle := "Detached unlaid egg with white + yolk but without hard shell is Assur D'Rabbanan l'chatchila per Shach (Rashbam/Mordechai/Issur v'Heter)" }
def Seif05.anchorSoftShellMechaber : SourceAnchor :=
  { id := "SA.YD.87.5.soft_shell_mechaber", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:5 (Mechaber)", principle := "Detached unlaid egg with complete white + yolk is pareve even without hard shell" }
def Seif05.anchorSoftShellBdieved : SourceAnchor :=
  { id := "SHACH.YD.87.5.soft_shell_bdieved", corpus := .shach, division := "YD", ref := "SA & Shach YD 87:5 (s.k. 10)", principle := "Detached soft-shelled unlaid egg is permitted with milk b'dieved L'Kuli Alma" }
def Seif05.anchorFinishedEgg : SourceAnchor :=
  { id := "SA.YD.87.5.finished_egg", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:5", principle := "Fully formed egg (white + yolk + hard shell, detached) is pareve and excluded from Basar B'Chalav" }

def Seif06a.anchorBloodExcluded : SourceAnchor :=
  { id := "SA.YD.87.6.blood", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:6", principle := "Blood is excluded from Basar B'Chalav (Dam D'Oraisa — Kares is evaluated separately by BasicKashrus)" }
def Seif06a.anchorDeadMilk : SourceAnchor :=
  { id := "SA.YD.87.6.dead_milk", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:6", principle := "Post-mortem livestock milk (chalav meisah) is Assur D'Rabbanan with kosher livestock" }
def Seif06a.anchorMaleMechaber : SourceAnchor :=
  { id := "SA.YD.87.6.male_mechaber", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:6 (Mechaber)", principle := "Male animal milk (chalav zachar) is patur from lashes but Assur D'Rabbanan" }
def Seif06a.anchorMaleRema : SourceAnchor :=
  { id := "REMA.YD.87.6.male_rema", corpus := .rema, division := "YD", ref := "Rema YD 87:6 (Yesh Omrim)", principle := "Male animal milk is not halachic milk at all -> excluded from Basar B'Chalav" }

def Seif06b.anchorNonFire : SourceAnchor :=
  { id := "SA.YD.87.6.non_fire", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:6", principle := "Non-fire heating (smoking / Chamei Teveryah) is not Torah derech bishul -> Assur D'Rabbanan" }

def Seif07.anchorShalil : SourceAnchor :=
  { id := "SA.YD.87.7.shalil", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:7", principle := "Fetus found inside a slaughtered kosher livestock mother (shalil) has full Torah livestock meat status" }
def Seif07.anchorNonFlesh : SourceAnchor :=
  { id := "SA.YD.87.7.non_flesh", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:7", principle := "Livestock bones, hide, sinews, and placenta are Assur D'Rabbanan to eat with milk" }

def Seif08.anchorRawWheyDoraisa : SourceAnchor :=
  { id := "SA.YD.87.8.whey_doraisa", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:8 (Yesh Mi She'omer)", principle := "Raw first-drainage cheese whey (nesiuvai) is treated as Torah-tier milk" }
def Seif08.anchorRawWheyDerabanan : SourceAnchor :=
  { id := "RAMBAM.YD.87.8.whey_derabanan", corpus := .rambam, division := "Ma'achalos Asuros", ref := "Rambam / Rif (YD 87:8)", principle := "Raw whey is treated as Rabbinic milk rather than Torah-tier milk" }
def Seif08.anchorBoiledWhey : SourceAnchor :=
  { id := "SA.YD.87.8.boiled_whey", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:6 & 87:8", principle := "Twice-boiled clear whey water is Assur D'Rabbanan" }

def Seif09.anchorTzalulRema : SourceAnchor :=
  { id := "REMA.YD.87.9.tzalul", corpus := .rema, division := "YD", ref := "Tosafos / Rosh / Rema YD 87:9", principle := "Clear liquid milk found in a slaughtered animal's stomach is Assur D'Rabbanan" }
def Seif09.anchorTzalulMechaber : SourceAnchor :=
  { id := "SA.YD.87.9.tzalul", corpus := .shulchanAruch, division := "YD", ref := "SA / Rambam / Rif YD 87:9", principle := "Liquid milk found in a slaughtered animal's stomach is not halachic milk -> excluded" }
def Seif09.anchorKarush : SourceAnchor :=
  { id := "SA.YD.87.9.karush", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:9", principle := "Curdled stomach milk (karush) is mere pirsha -> excluded from Basar B'Chalav" }

def Seif10.anchorKarushRennet : SourceAnchor :=
  { id := "REMA.YD.87.10.karush", corpus := .rema, division := "YD", ref := "Rema YD 87:10", principle := "Curdled stomach milk (karush) is mere pirsha; permitted even without 60x" }
def Seif10.anchorTzalulOk : SourceAnchor :=
  { id := "REMA.YD.87.10.tzalul_ok", corpus := .rema, division := "YD", ref := "Rema YD 87:10", principle := "Salted liquid stomach milk is nullified in 60x milk" }
def Seif10.anchorTzalulAssur : SourceAnchor :=
  { id := "REMA.YD.87.10.tzalul_assur", corpus := .rema, division := "YD", ref := "Rema YD 87:10", principle := "Salted liquid stomach milk without 60x forbids the cheese D'Rabbanan" }

def Seif11.anchorKosherOk : SourceAnchor :=
  { id := "SA.YD.87.11.kosher_ok", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:11", principle := "Kosher stomach skin is not intrinsically forbidden, so it is nullified in 60x" }
def Seif11.anchorKosherAssur : SourceAnchor :=
  { id := "SA.YD.87.11.kosher_assur", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:11", principle := "Kosher stomach skin without 60x imparts meat taste to the cheese (D'Rabbanan)" }
def Seif11.anchorNeveilahZero : SourceAnchor :=
  { id := "SA.YD.87.11.zero", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:11", principle := "Zero forbidden rennet volume -> no prohibition" }
def Seif11.anchorNeveilahMaamid : SourceAnchor :=
  { id := "SA.YD.87.11.maamid", corpus := .shulchanAruch, division := "YD", ref := "SA YD 87:11", principle := "Forbidden neveilah stomach skin as sole Ma'amid is NEVER nullified (Davar HaMa'amid Lo Batel)" }
def Seif11.anchorZvzgOk : SourceAnchor :=
  { id := "REMA.YD.87.11.zvzg_ok", corpus := .rema, division := "YD", ref := "Rema YD 87:11", principle := "Zeh V'Zeh Gorem with independently sufficient permitted coagulant restores 60x bitul b'dieved" }
def Seif11.anchorZvzgBelow60 : SourceAnchor :=
  { id := "REMA.YD.87.11.zvzg_below60", corpus := .rema, division := "YD", ref := "Rema YD 87:11", principle := "Even with Zeh V'Zeh Gorem, fewer than 60x permitted volume forbids the cheese D'Oraisa" }
def Seif11.anchorZvzgInsufficient : SourceAnchor :=
  { id := "SHACH.YD.87.11.insufficient", corpus := .shach, division := "YD", ref := "SA & Shach YD 87:11", principle := "Permitted coagulant could not set the cheese alone; forbidden neveilah skin remains active Ma'amid (lo batel)" }
def Seif11.anchorZvzgSafek : SourceAnchor :=
  { id := "SHACH_TAZ.YD.87.11.safek", corpus := .noseiKeilim, division := "YD", ref := "Shach & Taz YD 87:11", principle := "Open boundary on Zeh V'Zeh Gorem when permitted coagulant sufficiency is uncertain" }

/-! ## 4. Scope Cards & Citation-Bearing Rennet Adapter (Se'ifim 10–11) -/

def siman87CheckedDomains : List String :=
  [ "Ma'achalos Asuros (SA YD 79, 81)", "Dam / Blood (SA YD 66:1, 9–10)", "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)" ]

def siman87UncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)", "Salting / Melichah & Blood Removal (SA YD 69–78)", "Tola'im / Insects (SA YD 84)"
  , "Waiting Times Between Meat & Dairy (SA YD 89)", "Ta'aruvos, Bitul b'Shishim & Chanan in Multi-Ingredient Pots (SA YD 92, 98–101)"
  , "Utensil Bliyos & Nat bar Nat (SA YD 95–96, 103)", "Bishul Akum, Chalav Akum & Tevilas Keilim (SA YD 113–120)" ]

def siman87AssumedMetzius : List String :=
  [ "Input species, anatomical part, milk provenance, cooking method, and Heker reflect verified physical metzius."
  , "No unlisted forbidden ingredients, utensil bliyos, or unmodeled Nosei Keilim chumros apply."
  , "Fidelity of formal rules to primary SA/Rema texts is part of the human-reviewed model TCB." ]

def siman87RennetCheckedDomains : List String :=
  [ "Cheese Rennet, Ma'amid & Zeh V'Zeh Gorem (SA & Rema YD 87:10–11)" ]

def siman87RennetUncheckedDomains : List String :=
  [ "Gevinas Akum (SA YD 115:2)", "Chalav Akum (SA YD 115:1)"
  , "Utensil Bliyos & Vat Kashrus (SA YD 95–96, 121)", "Other Ta'aruvos / Intentional Nullification (SA YD 99:5)" ]

def siman87RennetAssumedMetzius : List String :=
  [ "Milk and rennet volumes are measured accurately in identical units."
  , "Rennet classification (karush vs. tzalul, kosher vs. neveilah skin) reflects verified metzius."
  , "Cheese was already curdled (b'dieved); no intentional nullification (Ein Mevatlin)." ]

def Seif10.evalKarushRennet : ScopedVerdict :=
  .notApplicable .basarBeChalav Seif10.anchorKarushRennet.toCitation

def Seif10.evalSaltedTzalulRennet (milkVol rennetVol : Nat) : ScopedVerdict :=
  match Seif10.evalSaltedTzalul milkVol rennetVol with
  | .permitted      => .notApplicable .basarBeChalav Seif10.anchorTzalulOk.toCitation
  | .forbidden tier => .applies .basarBeChalav tier Seif10.anchorTzalulAssur.toCitation
  | .needsPosek t   => .applies .basarBeChalav t Seif10.anchorTzalulAssur.toCitation

def Seif11.evalKosherSkinRennet (milkVol rennetVol : Nat) (hasPermittedCoagulantAlso : Bool) : ScopedVerdict :=
  match Seif11.evalKosherSkin milkVol rennetVol hasPermittedCoagulantAlso with
  | .permitted      => .notApplicable .basarBeChalav Seif11.anchorKosherOk.toCitation
  | .forbidden tier => .applies .basarBeChalav tier Seif11.anchorKosherAssur.toCitation
  | .needsPosek t   => .applies .basarBeChalav t Seif11.anchorKosherAssur.toCitation

def Seif11.evalNeveilahSkinRennet (milkVol rennetVol : Nat) (hasPermittedCoagulantAlso : Bool)
    (permittedAloneSufficient : Epistemic) : ScopedVerdict :=
  if rennetVol == 0 then .notApplicable .maachalosAsuros Seif11.anchorNeveilahZero.toCitation
  else if hasPermittedCoagulantAlso then
    match permittedAloneSufficient with
    | .vadaiTrue =>
      match applyMaamidAndBitul true true true milkVol rennetVol .doraisa with
      | .mutar      => .notApplicable .maachalosAsuros Seif11.anchorZvzgOk.toCitation
      | .assur tier => .applies .maachalosAsuros tier Seif11.anchorZvzgBelow60.toCitation
    | .vadaiFalse => .applies .maachalosAsuros .doraisa Seif11.anchorZvzgInsufficient.toCitation
    | .safek =>
      if !hasSixtyFold milkVol rennetVol then .applies .maachalosAsuros .doraisa Seif11.anchorZvzgBelow60.toCitation
      else .needsPosek .maachalosAsuros (.assur .doraisa)
        "60x milk is present, but it is uncertain whether the permitted coagulant alone could set the cheese (Shach vs. Taz YD 87:11; Hefsed Merubah) — fail-safe D'Oraisa unless a Posek rules leniently."
        Seif11.anchorZvzgSafek.toCitation
  else
    match applyMaamidAndBitul true true false milkVol rennetVol .doraisa with
    | .mutar      => .notApplicable .maachalosAsuros Seif11.anchorNeveilahZero.toCitation
    | .assur tier => .applies .maachalosAsuros tier Seif11.anchorNeveilahMaamid.toCitation

/-- Citation-bearing exact-volume evaluation of cheese rennet *b'dieved* (SA & Rema YD 87:10–11). -/
def evalSiman87CheeseRennetBdieved
    (rennet : CheeseRennet) (milkVol rennetVol : Nat)
    (hasPermittedCoagulantAlso : Bool) (permittedAloneSufficient : Epistemic := .vadaiTrue) : ScopedVerdict :=
  match rennet with
  | .stomachMilkSaltedCurdledKarush => Seif10.evalKarushRennet
  | .stomachMilkSaltedLiquidTzalul  => Seif10.evalSaltedTzalulRennet milkVol rennetVol
  | .kosherStomachSkinOrHaKeivah    => Seif11.evalKosherSkinRennet milkVol rennetVol hasPermittedCoagulantAlso
  | .forbiddenStomachSkinNeveilah   => Seif11.evalNeveilahSkinRennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient

end HalachaLib.YorehDeah.Siman87
