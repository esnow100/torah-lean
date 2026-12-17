# Yoreh De'ah Primary-Source Anchor Catalog (`docs/sources/YD_anchors.md`)

Pinned primary-source catalog binding every formal `SourceAnchor.id`, `DisputeMeta.id`, `ProhibitionSeverity` / `DoraisaRung`, and `PosekBoundary` in `torah-lean` to its exact *Shulchan Aruch*, *Rema*, *Rambam*, *Shach*, and *Taz* locus.

> [!IMPORTANT]
> **Role in the Trusted Computing Base (TCB):** Lean 4 proves internal mathematical soundness and completeness of the formal rules, **not** whether a formal rule faithfully reflects the *Shulchan Aruch*. This catalog is the human-auditable bridge between primary halachic texts and Lean `SourceAnchor` definitions. Every `SourceAnchor.id` in `HalachaLib` MUST have a matching entry here.

---

## Human Audit Checklist per Se'if (2-Minute *Talmid Chacham* Review)

When auditing a `HalachaLib/Spec/YorehDeah/SimanXX.lean` `namespace SeifNN` block (or reviewing a PR), verify these 6 items against this catalog:

1. **Primary Text & *Gadarim* Completeness (~30s):** Read the pinned *Shulchan Aruch* + *Rema* text at the top of `namespace SeifNN` alongside the actual *Shulchan Aruch* (and key *Shach* / *Taz* *se'ifim ketanim* listed below). Does the local `*Geder` struct capture every operative physical/halachic distinction in the se'if (e.g., YD 87:5 `מעורה בגידין` and `קליפה קשה`, not just yolk-only vs. finished)?
2. **Action & Context Matrix (~20s):** Does `eval` separate **cooking** (`cook`) vs. **eating cooked** vs. **eating cold** vs. **hana'ah** (`benefit`), AND **l'chatchila** vs. **b'dieved**? Verify no Rabbinic case is accidentally elevated to `D'Oraisa` or forbidden in `hana'ah` contrary to Rema YD 87:1.
3. **Fine-Grained Severity Rung (~20s):** Does each forbidding branch emit the exact `ProhibitionSeverity` rung from this catalog (`D'Oraisa — Kares` vs. `Lav` vs. `Issur Aseh` vs. `D'Rabbanan`) and attach the matching `SourceAnchor.id`?
4. **Active *Machlokes* Isolation (~20s):** Where *Mechaber* and *Rema* (or *Rambam/Rif* vs. *Tosafos/Rosh*) disagree, does the rule consult the exact `DisputeMeta.id` below—and does it avoid consulting unrelated disputes?
5. **Open-Texture *Posek* Boundaries (~15s):** Where *Hefsed Merubah*, *Sha'as HaDchak*, or an unresolved factual/halachic *safek* (*Shach* vs. *Taz*) applies, does the rule emit `ScopedVerdict.needsPosek` with an accurate fail-safe `formalFloor` rather than guessing?
6. **Boundary & Degenerate Inputs (~15s):** Check `0` volume (`rennetVol = 0`, `dropVol = 0`), exact `60 * n - 1` vs. `60 * n`, and orthogonal baseline *issurim* (e.g., pork or blood in milk must return `.notApplicable` for *Basar B'Chalav* while `BasicKashrus` enforces `ASSUR`).

---

## Canonical Registry of Active `DisputeMeta` Axes & `PosekBoundary` Triggers

### Active `DisputeMeta.id` Axes

| `DisputeMeta.id` | Title | Primary Source | `true` Side (Anchors) | `false` Side (Anchors) |
|---|---|---|---|---|
| `Core.marisAyinOnDerabanan` | *Mar'is Ayin* on *D'Rabbanan* Prohibitions | Rema YD 87:3 & *Nosei Keilim* | Applies even when resembled dish is *D'Rabbanan* (Stringent meta-rule) | *Ein Mar'is Ayin b'Derabanan* (Rema YD 87:3, Shach s.k. 6, Pri Chadash) |
| `YD87:3.neveilahInMilkHanaah` | Deriving Benefit (*Hana'ah*) from *Neveilah* Kosher Livestock Fire-Cooked in Milk (`בשר נבלה בחלב`) | Chasam Sofer (YD 92) & Kanfei Yonah vs. Rambam (*Perush HaMishnayos* Kerisus 3:4), Dagul Merevava & Aruch HaShulchan (87:12) | *Assur D'Oraisa b'hana'ah* (*issur hana'ah* takes effect on *neveilah* fire-cooked in milk) (Chasam Sofer YD 92, Kanfei Yonah YD 87, Pri Megadim / Rashba / Ra'ah) | *Mutar b'hana'ah* (*ein issur chal al issur* — *Basar B'Chalav* does not take effect on *neveilah*) (Rambam Kerisus 3:4, Dagul Merevava YD 87:1, Aruch HaShulchan YD 87:12) |
| `YD87:4.marisAyinOnTemeah` | Cooking Non-Kosher Meat/Milk *L'Chatchila* (*Mar'is Ayin*) | SA YD 87:3 vs. Rema YD 87:4 | Forbidden *l'chatchila* via *Mar'is Ayin* (*kal v'chomer* from human milk) (Rema YD 87:4) | Permitted to cook (Mechaber SA 87:3, Rambam/Rif, Tosafos/Rosh) |
| `YD87:5.unlaidEggMeorahBgidin` | Unlaid Egg Attached to Sinews (*Me'orah B'Gidin*, White + Yolk) (`מעורה בגידין`) | SA YD 87:5 vs. Shach (s.k. 10) & Taz/Maharshal (s.k. 6) | Treated as Rabbinic poultry meat (*Assur D'Rabbanan* to eat with milk, even *b'dieved*) (Shach YD 87:5 s.k. 10, Taz/Maharshal s.k. 6, Ashkenaz *Poskim*) | Permitted with milk (complete egg with white + yolk even while attached to sinews) (Mechaber SA YD 87:5, Rambam/Rif, Tosafos/Rosh) |
| `YD87:5.unlaidEggSoftShell` | Detached Soft-Shelled Unlaid Egg (White + Yolk, No Hard Shell) (`קליפתן רכה`) | SA YD 87:5 vs. Shach (s.k. 10, Rashbam/Mordechai/Issur v'Heter) | Forbidden *l'chatchila* to eat with milk; permitted *b'dieved* (Shach YD 87:5 s.k. 10, Ashkenaz *Poskim*) | Permitted even *l'chatchila* (detached with white + yolk is pareve) (Mechaber SA YD 87:5, Rambam/Rif, Tosafos/Rosh) |
| `YD87:6.maleAnimalMilk` | Male Animal Milk (`חלב זכר`) | SA & Rema YD 87:6 | Rabbinic milk (*patur aval assur D'Rabbanan*) (Mechaber SA 87:6, Rambam/Rif, Tosafos/Rosh) | Not halachic milk at all (*mutar afilu b'achilah*) (Rema YD 87:6 *Yesh Omrim*) |
| `YD87:8.rawWheyNesiuvai` | Raw First-Drainage Cheese Whey (`נסיובי דחלבא`) | SA YD 87:8 (*Yesh Mi She'omer*) | Torah-tier milk (*Assur D'Oraisa*) (Mechaber SA 87:8, Tosafos/Rosh, Rema) | Rabbinic-tier milk (*Assur D'Rabbanan*) (Rambam/Rif) |
| `YD87:9.liquidStomachMilk` | Liquid Milk in Slaughtered Animal's Stomach (`חלב צלול בקיבה`) | SA & Rema YD 87:9 | *Assur D'Rabbanan* (Tosafos/Rosh, Rema YD 87:9) | Not halachic milk (*mutar*) (Mechaber SA 87:9, Rambam/Rif) |
| `YD88:1.singleDinerHeker` | Single Diner Alone at Table With a Valid *Heker* (`יחיד בהיכר`) | Chochmas Adam (Klal 40:11) vs. Ba'er Heitev (88:2 s.k. 1) & Aruch HaShulchan (88:8) | Valid *Heker* permits even a single diner alone at the table (Chochmas Adam Klal 40:11) | *Heker* does NOT help a lone diner (Ba'er Heitev 88:2 s.k. 1 / Beis Hillel, Aruch HaShulchan 88:8, Hafla'ah / Sfas Emes, Darchei Teshuvah s.k. 18, Kaf HaChaim s.k. 16) |
| `YD88:2.strictNonSiblingsRequireHeker` | Acquainted Non-Siblings Who Are Strict With Each Other (`מקפידין זה על זה`) | SA YD 88:2, Shach (s.k. 4) & Taz vs. Maharshal | *Heker* required even when strict (*makpidin*) (Mechaber SA 88:2, Rema, Shach s.k. 4, Taz) | Permitted without *Heker* when non-siblings are strict (*makpidin*) (Maharshal, cited in Shach s.k. 4) |
| `YD88:2.unusualDrinkingVesselHeker` | Unusual Drinking Vessel Used During Meal as Table *Heker* (`כלי ששותין ממנו ואין דרכו להיות על השלחן`) | Rema & Beis Yosef (OC 173 / YD 88:2) & Shach (s.k. 6) vs. Bach | Valid *Heker* even while drinking from it (e.g., pitcher / individual vessel — not a single shared cup) (Rema YD 88:2, Beis Yosef OC 173, Shach s.k. 6) | Not a valid *Heker* if diners drink from it during the meal (even an unusual pitcher / individual vessel, not a shared cup) (Bach, cited in Shach s.k. 6) |
| `YD92:4.chananOnOtherIssurim` | *Chanan* (`חתיכה נעשית נבלה`) on *She'ar Issurim* | SA & Rema YD 92:4 | Applies to all *issurim* (*D'Rabbanan* per Shach s.k. 19–21) (Rema YD 92:4, Tosafos/Rosh) | Applies ONLY to *Basar B'Chalav*; measure 60× vs. drop alone (Mechaber SA 92:4, Rambam/Rashba) |
| `YD95:2.natBarNatLchatchila` | *Nat bar Nat d'Heteira* *L'Chatchila* (`נ"ט בר נ"ט דהיתרא`) | SA & Rema YD 95:1–2 | Permitted even *l'chatchila* with opposite food type (Mechaber SA 95:1–2, Rambam/Rashba) | Forbidden *l'chatchila*, permitted *b'dieved* (Rema YD 95:2, Tosafos/Rosh) |
| `YD96.charifRejuvenatesEinoBenYomo` | *Davar Charif* in *Eino Ben Yomo* Utensil (`אחולי מחליא לשבח`) | SA & Rema YD 96 / 103:6 | *Charif* rejuvenates stale *bliyos* to *l'shvach* (Rema YD 96 & 103:6, Shach 96:18) | *Eino Ben Yomo* remains *Nat Lifgam* absent *duchka d'sakina* (Mechaber SA 96 & 103:6) |

### Active `PosekBoundary` Triggers

| Trigger | Source Anchor | Formal Floor | Open Question for Human *Posek* |
|---|---|---|---|
| *Zeh V'Zeh Gorem* with `.safek` permitted-coagulant sufficiency and `≥ 60×` milk (YD 87:11) | `SHACH_TAZ.YD.87.11.safek` | `ASSUR (D'Oraisa — Lav)` | Whether *Shach* vs. *Taz* (YD 87:11) / *Hefsed Merubah* permits cheese when permitted coagulant's independent sufficiency is uncertain. |
| *Chanan b'She'ar Issurim* under Rema when `restOfPotVol ≥ 60 * dropVol` and `hefsedMerubah = true` (YD 92:4) | `REMA_SHACH.YD.92.4.hefsed_merubah` | `ASSUR (D'Rabbanan)` | Whether *Hefsed Merubah* allows relying on *Mechaber* / lenient *Rishonim* against *Chanan b'She'ar Issurim*. |
| Any `MetziusMapping` marked `.contestedSafek` | Receipt `taintReasons` + module boundary | Context-dependent | Contemporary *posek* dispute over mapping modern physical *metzius* into a finite SA *geder*. |

---

## Siman 66 — *Hilchos Dam* (Blood)

Implemented in `HalachaLib/Spec/YorehDeah/Siman66.lean`, `HalachaLib/Text/YorehDeah/Siman66.lean`, and `HalachaLib/Proofs/YorehDeah/Siman66.lean` (re-exported by `HalachaLib/YorehDeah/Siman66.lean`; composed by `HalachaLib/Pipelines/BaselineKashrus.lean`).

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.66.1` | `shulchan_aruch` / `YD` | Vayikra 17:10; SA YD 66:1; Shach s.k. 1; Taz s.k. 1 | Blood (`דם`) of kosher or non-kosher beast (`בהמה`), wild game (`חיה`), or poultry (`עוף`) is forbidden to consume on pain of *Kares* (`כרת`). Cooking and *hana'ah* are not forbidden by *Dam*. | `D'Oraisa — Kares` | None (*L'Kuli Alma*) |
| `SA.YD.66.9` | `shulchan_aruch` / `YD` | SA YD 66:9; Shach s.k. 23–25; Taz s.k. 11 | Blood of kosher fish (`דם דגים`) and kosher locusts (`דם חגבים`) is excluded from Torah *Dam*. However, fish blood collected in a vessel (`כנסו בכלי`) is forbidden *D'Rabbanan* due to *Mar'is Ayin* (`מראית העין`) unless visible scales (`קשקשים`) serve as a *heker*. | `Not Applicable` (Torah *Dam*); `D'Rabbanan` (*Mar'is Ayin* in vessel without scales) | Uses `Core.marisAyinOnDerabanan` via `applyMarisAyin` |
| `SA.YD.66.10` | `shulchan_aruch` / `YD` | SA YD 66:10; Shach s.k. 26–28; Taz s.k. 12 | Human blood (`דם מהלכי שתים`) that has separated (`פירש`, e.g., on bread — standalone) is forbidden *D'Rabbanan* due to *Mar'is Ayin* (`מראית העין`), though not Torah *Dam*. | `D'Rabbanan` (*Mar'is Ayin*) | None (*L'Kuli Alma* standalone) |
| `REMA.YD.66.10.mixture` | `rema` / `YD` | Rema YD 66:10 (`אינו אוסר תערובתו`) | Human blood that fell into a food mixture does NOT forbid the mixture (*eino oser ta'aruvto*). | `Not Applicable (Scoped)` | None (*L'Kuli Alma* in mixture) |

---

## Siman 79 — *Hilchos Ma'achalos Asuros* (Non-Kosher Species, *Neveilah*, & Human Flesh)

Implemented in `HalachaLib/Spec/YorehDeah/Siman79.lean`, `HalachaLib/Text/YorehDeah/Siman79.lean`, and `HalachaLib/Proofs/YorehDeah/Siman79.lean` (re-exported by `HalachaLib/YorehDeah/Siman79.lean`; composed by `HalachaLib/Pipelines/BaselineKashrus.lean`).

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.79.1` | `shulchan_aruch` / `YD` | Vayikra 11; SA YD 79:1; Shach s.k. 1 | Flesh and anatomical parts of a non-kosher animal (`בהמה טמאה`) are forbidden *D'Oraisa* (`לאו`, lashes) to consume. | `D'Oraisa — Lav` | None (*L'Kuli Alma*) |
| `DEVARIM.14.21.neveilah` | `chumash` / `Devarim` | Devarim 14:21; Rambam *Hil. Ma'achalos Asuros* 4:1 | Flesh and anatomical parts of a non-kosher-slaughtered kosher animal (`נבילה`, `לא תאכלו כל נבלה לגר אשר בשעריך תתננה ואכלה או מכר לנכרי`) are forbidden *D'Oraisa* (`לאו`) to eat and permitted in *hana'ah* on their own. | `D'Oraisa — Lav` | None (*L'Kuli Alma*) |
| `SHEMOS.22.30.treifah` | `chumash` / `Shemos` | Shemos 22:30; Rambam *Hil. Ma'achalos Asuros* 4:6 | Flesh and anatomical parts of a *treifah* kosher animal (`טריפה`, `ובשר בשדה טרפה לא תאכלו לכלב תשלכון אתו`) are forbidden *D'Oraisa* (`לאו`) to eat and permitted in *hana'ah* on their own. | `D'Oraisa — Lav` | None (*L'Kuli Alma*) |
| `RAMBAM.MA.2.3` | `rambam` / `Ma'achalos Asuros` | Rambam *Hil. Ma'achalos Asuros* 2:3; Tosafos & Rosh (Rema YD 79:1); Shach 79:3 | Consuming human flesh (`בשר אדם`) is forbidden: *Issur Aseh* *D'Oraisa* (`איסור עשה`) per Rambam (derived from "these are the beasts you may eat"); *D'Rabbanan* per Tosafos & Rosh (cited in Rema YD 79:1). Modeled fail-safe as `D'Oraisa — Issur Aseh`. | `D'Oraisa — Issur Aseh` | *Rishonim* rung dispute (Rambam *Issur Aseh* vs. Tosafos & Rosh *D'Rabbanan*; fail-safe *Assur*) |
| `SA.YD.79.kosher` | `shulchan_aruch` / `YD` | SA YD 79:1–3 | Kosher species (`בהמה/חיה/עוף/דג/חגב טהור`) carry no baseline species-level *Ma'achalos Asuros* prohibition (other domains like *Shechita*, *Treifos*, *Melichah* remain in `uncheckedDomains`). | `Not Applicable (Scoped)` | None |
| `SA.YD.79.cook_benefit` | `shulchan_aruch` / `YD` | SA YD 79; SA YD 66; SA YD 87:3; SA YD 117 | Baseline *Ma'achalos Asuros* and *Dam* forbid eating (`אכילה`) only—not cooking (`בישול`) or deriving benefit (`הנאה`, distinct from commercial trading in YD 117). | `Not Applicable (Scoped)` | None (YD 117 *sechorah* in `uncheckedDomains`) |

---

## Siman 81 — *Hilchos Chalav* (Milk Provenance)

Implemented in `HalachaLib/Spec/YorehDeah/Siman81.lean`, `HalachaLib/Text/YorehDeah/Siman81.lean`, and `HalachaLib/Proofs/YorehDeah/Siman81.lean` (re-exported by `HalachaLib/YorehDeah/Siman81.lean`; composed by `HalachaLib/Pipelines/BaselineKashrus.lean`).

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.81.1` | `shulchan_aruch` / `YD` | Bechoros 5b; SA YD 81:1; Shach s.k. 1–2; Taz s.k. 1 | Milk of a non-kosher or *treifah*/*neveilah* animal (`חלב בהמה וחיה טמאה או טריפה`) is forbidden *D'Oraisa* to consume under `היוצא מן הטמא טמא`. | `D'Oraisa — Lav` | None (*L'Kuli Alma*) |
| `SA.YD.81.1.cook_benefit` | `shulchan_aruch` / `YD` | SA YD 81:1; SA YD 87:3 | Non-kosher milk is not forbidden in cooking or *hana'ah* by baseline *Ma'achalos Asuros* (Rema YD 87:4 *Mar'is Ayin* on cooking with kosher meat is evaluated in Siman 87). | `Not Applicable (Scoped)` | None |
| `SA.YD.81.kosher` | `shulchan_aruch` / `YD` | SA YD 81:1 | Milk of kosher species (`בהמה/חיה טהורה`) carries no baseline *Ma'achalos Asuros* prohibition (*Chalav Akum* YD 115:1 is declared in `uncheckedDomains`). | `Not Applicable (Scoped)` | None |
| `SA.YD.81.7` | `shulchan_aruch` / `YD` | SA YD 81:7; Shach s.k. 18–20; Taz s.k. 11 | Expressed human milk (`חלב אשה שפירש`) has no baseline *Ma'achalos Asuros* prohibition for adults (unlike direct nursing past age limits); *Mar'is Ayin* with meat is evaluated separately in YD 87:4. | `Not Applicable (Scoped)` | None |
| `SA.YD.81.other` | `shulchan_aruch` / `YD` | SA YD 81 | Non-animal / derived kosher liquids (whey, stomach milk, pareve substitutes) carry no baseline *Ma'achalos Asuros* prohibition. | `Not Applicable (Scoped)` | None |

---

## Siman 87 — *Hilchos Basar B'Chalav* (`בשר בחלב`, Se'ifim 1–11)

Implemented in `HalachaLib/Spec/YorehDeah/Siman87.lean`, `HalachaLib/Text/YorehDeah/Siman87.lean`, and `HalachaLib/Proofs/YorehDeah/Siman87.lean` (re-exported by `HalachaLib/YorehDeah/Siman87.lean`).

### Se'if 1 — Core Torah & Rabbinic Framework (`בישול, אכילה, הנאה`)

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.87.1.torah` | `shulchan_aruch` / `YD` | Shemos 23:19, 34:26; Devarim 14:21; Chullin 115b; SA YD 87:1–2; Shach s.k. 1–2; Taz s.k. 1 | Cooking kosher domesticated livestock flesh with kosher livestock milk over fire (`דרך בישול`) creates a triple Torah prohibition (`בשר בחלב`): cooking (`בישול`), eating (`אכילה`), and benefit (`הנאה`), each carrying lashes (`מלקות`). | `D'Oraisa — Lav` | None (*L'Kuli Alma*) |
| `SA.YD.87.1.cold` | `shulchan_aruch` / `YD` | SA YD 87:1; Shach s.k. 1 | Eating kosher meat and milk together cold / without fire-cooking (`שלא דרך בישול`) is forbidden *D'Rabbanan* (`אסור מדרבנן`). | `D'Rabbanan` | None (*L'Kuli Alma*) |
| `REMA.YD.87.1.hanaah` | `rema` / `YD` | Rema YD 87:1; Shach s.k. 3; Taz s.k. 1 | Universal *hana'ah* rule: any *Basar B'Chalav* mixture that is not *Assur D'Oraisa* (`כל שאינו אסור מן התורה`) is permitted in *hana'ah* (`מותר בהנאה`). | `Not Applicable (Scoped)` | None (*L'Kuli Alma*) |

### Se'if 2 — Kosher Domesticated Livestock (`בהמה טהורה`)

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.87.2.livestock` | `shulchan_aruch` / `YD` | SA YD 87:2; Shach s.k. 4 | Torah *Basar B'Chalav* applies uniformly to all kosher domesticated livestock (`שור שה ועז` — cattle, sheep, goat), regardless of whether the milk comes from the animal's own mother (`חלב אמו` vs. another animal). | `D'Oraisa — Lav` (when fire-cooked) | None (*L'Kuli Alma*) |

### Se'if 3 — Wild Game, Poultry, *Neveilah* of Kosher Livestock, Excluded Species & Almond Milk *Mar'is Ayin*

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `RAMBAM.MA.9.6.neveilah_cook` | `rambam` / `Ma'achalos Asuros` | Rambam *Hil. Ma'achalos Asuros* 9:6; Aruch HaShulchan YD 87:12 | Cooking *neveilah* / *treifah* kosher livestock flesh (`בשר מתה` / `נבלה של בהמה טהורה`) in kosher livestock milk over fire incurs Torah cooking lashes *L'Kuli Alma* (`לוקה על בשולו`). | `D'Oraisa — Lav` | None (*L'Kuli Alma*) |
| `RAMBAM.MA.9.6.neveilah_eat_ein_issur` | `rambam` / `Ma'achalos Asuros` | Rambam *Hil. Ma'achalos Asuros* 9:6 | *Basar B'Chalav* eating lashes do not take effect on *neveilah* (`אין איסור בשר בחלב חל על איסור נבילה`); eating remains `ASSUR D'Oraisa — Lav` via `Siman79` (`DEVARIM.14.21.neveilah`). | `Not Applicable (Scoped)` (*Basar B'Chalav*; `Siman79` enforces `D'Oraisa — Lav`) | None (*L'Kuli Alma*) |
| `CHASAM_SOFER.YD.92.neveilah_hanaah_assur` | `nosei_keilim` / `YD` | *Shu"t Chasam Sofer* YD 92; *Kanfei Yonah* YD 87; *Pri Megadim*; Rashba & Ra'ah | **Chasam Sofer** (citing *Kanfei Yonah*, *Pri Megadim*, Rashba & Ra'ah) rules that *neveilah* of a kosher animal fire-cooked in milk is *Assur D'Oraisa b'hana'ah* (`אני אוסר כהגאון כנפי יונה... אע"כ ס"ל דאסור בהנאה מיהת וכן ראוי להורות`). | `D'Oraisa — Lav` (Chasam Sofer / Kanfei Yonah / Rashba) | `YD87:3.neveilahInMilkHanaah` |
| `RAMBAM.KERISUS.3.4.neveilah_hanaah_mutar` | `rambam` / `Perush HaMishnayos` | Rambam *Perush HaMishnayos* Kerisus 3:4; *Dagul Merevava* YD 87:1; *Aruch HaShulchan* YD 87:12 | **Rambam**, **Dagul Merevava**, and **Aruch HaShulchan** rule that because *ein issur chal al issur*, *Basar B'Chalav* does not attach to *neveilah* and it remains permitted in *hana'ah* (`לא היה אסור בהנאה אבל הוא מותר בהנאה`). | `Not Applicable (Scoped)` (Rambam / Dagul Merevava / Aruch HaShulchan) | `YD87:3.neveilahInMilkHanaah` |
| `SA.YD.87.3.chayah_of` | `shulchan_aruch` / `YD` | SA YD 87:3; Shach s.k. 5; Taz s.k. 2 | Wild kosher game (`חיה טהורה`) and kosher poultry (`עוף טהור`) with milk are forbidden *D'Rabbanan* in eating (`אכילה`) only; cooking (`בישול`) and benefit (`הנאה`) are permitted. | `D'Rabbanan` (eating); `Not Applicable` (cooking / *hana'ah*) | None (*L'Kuli Alma* for SA/Rema) |
| `RAMBAM.MA.9.4.chayah_milk` | `rambam` / `Ma'achalos Asuros` | Rambam *Ma'achalos Asuros* 9:4; Pri Chadash YD 87:2; Aruch HaShulchan YD 87:9 | Milk of kosher wild game (`חלב חיה`) with meat follows the same Rabbinic rule: forbidden *D'Rabbanan* to eat, permitted to cook and derive *hana'ah*. | `D'Rabbanan` (eating); `Not Applicable` (cooking / *hana'ah*) | None (*L'Kuli Alma*) |
| `SA.YD.87.3.excluded` | `shulchan_aruch` / `YD` | SA YD 87:3; Shach s.k. 5–6; Taz s.k. 3 | Non-kosher animals (`בהמה טמאה`), fish (`דגים`), kosher locusts (`חגבים`), and human flesh/milk are excluded from intrinsic *Basar B'Chalav* (`אין בהם איסור בשר בחלב`). Note: baseline *Ma'achalos Asuros* is enforced orthogonally via `BasicKashrus`. | `Not Applicable (Scoped)` | `YD87:4.marisAyinOnTemeah` for *l'chatchila* cooking |
| `REMA.YD.87.3.pareve_sub` | `rema` / `YD` | Rema YD 87:3; Shach s.k. 6; Taz s.k. 4 | Plant-based milk substitutes (`חלב שקדים` — almond milk; extended by `MetziusMapping` to oat/soy milk) are not halachic milk (`אינו חלב כלל`), subject only to *Mar'is Ayin*. | `Not Applicable (Scoped)` | `Core.marisAyinOnDerabanan` |
| `REMA.YD.87.3.almond` | `rema` / `YD` | Rema YD 87:3; Shach s.k. 6; Taz s.k. 4; Pri Chadash | Cooking or eating kosher livestock meat (`בשר בהמה`) with almond milk *l'chatchila* requires a visible *heker* (`היכר`, placing whole almonds alongside) due to *Mar'is Ayin* (`מראית העין`). | `D'Rabbanan` (*Mar'is Ayin*) | `Core.marisAyinOnDerabanan` (for poultry/chayah) |
| `REMA.YD.87.3.maris_ayin_resolved` | `rema` / `YD` | Rema YD 87:3; Shach s.k. 6 | *Mar'is Ayin* is resolved when an effective *heker* (`היכר`) is present, OR when the resembled dish is only *D'Rabbanan* (e.g., poultry in almond milk) under *Ein Mar'is Ayin b'Derabanan* (`אין מראית העין בדרבנן`). | `Not Applicable (Scoped)` | `Core.marisAyinOnDerabanan` |

### Se'if 4 — Human Milk & Non-Kosher Milk/Meat Cooking (*Mar'is Ayin*)

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.87.4.human_milk` | `shulchan_aruch` / `YD` | SA YD 87:4; Shach s.k. 7–9; Taz s.k. 5 | Cooking or eating kosher livestock meat with human milk (`חלב אשה`) is forbidden *l'chatchila* due to *Mar'is Ayin* (`מראית העין`); unlike almond milk, a *heker* is NOT accepted (`hekerEffective = false`). Permitted *b'dieved*. | `D'Rabbanan` (*Mar'is Ayin*, *l'chatchila*) | `Core.marisAyinOnDerabanan` (for poultry) |
| `REMA.YD.87.4.temeah_cook` | `rema` / `YD` | Rema YD 87:4 vs. SA YD 87:3; Shach s.k. 10; Taz s.k. 5 | Cooking kosher livestock flesh in non-kosher milk (or non-kosher animal flesh in kosher livestock milk) *l'chatchila*: Rema forbids *D'Rabbanan* via *Mar'is Ayin* (*kal v'chomer* from human milk, `hekerEffective = false`); Mechaber (87:3) permits cooking. Permitted *b'dieved* *L'Kuli Alma*. | `D'Rabbanan` (*Mar'is Ayin*, Rema *l'chatchila*) | `YD87:4.marisAyinOnTemeah` |

### Se'if 5 — Eggs Found Inside a Slaughtered Hen (`ביצים שנמצאו בעוף`)

Includes verbatim SA YD 87:5 (`אף על פי שהיא מעורה בגידים -- הרי זה גמורה ומותר לאכלה בחלב`) and the authentic *Nosei Keilim* *machlokos* from Shach (s.k. 10–11) & Taz/Maharshal (s.k. 6) over `UnlaidEggState` (`מעורה בגידין`, `קליפתן רכה`).

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.87.5.unfinished_egg` | `shulchan_aruch` / `YD` | SA YD 87:5; Shach s.k. 11 | Unfinished yolk-only egg (`אין לה אלא חלמון`, no white) found inside a slaughtered hen has the status of Rabbinic poultry meat (`כעוף`): forbidden *D'Rabbanan* to eat with milk (`אסור לבשלם [= לאכלם, ש"ך סקי"א] בחלב`), permitted to cook/benefit, and requires NO waiting period before dairy (YD 87:5 / 89). | `D'Rabbanan` (eating) | None (*L'Kuli Alma*) |
| `SA.YD.87.5.finished_egg` | `shulchan_aruch` / `YD` | SA YD 87:5; Shach s.k. 10 | Fully formed laid egg (`ביצה גמורה`) OR detached unlaid egg (`אינה מעורה בגידין`) with white, yolk, and completed hard outer shell (`נגמרה קליפתה הקשה`): *pareve* and excluded from *Basar B'Chalav* *L'Kuli Alma* (provided it was not salted/cooked with the hen). | `Not Applicable (Scoped)` | None (*L'Kuli Alma*) |
| `SA.YD.87.5.meorah_bgidin_mechaber` | `shulchan_aruch` / `YD` | SA YD 87:5 (Mechaber) | Verbatim SA YD 87:5 permits a complete unlaid egg with white and yolk (`חלבון וחלמון`) even while still attached to the hen's ovarian sinews (`אף על פי שהיא מעורה בגידים -- הרי זה גמורה ומותר לאכלה בחלב`). | `Not Applicable (Scoped)` (Mechaber) | `YD87:5.unlaidEggMeorahBgidin` |
| `SHACH_TAZ.YD.87.5.meorah_bgidin` | `nosei_keilim` / `YD` | Shach YD 87:5 (s.k. 10); Taz YD 87:5 (s.k. 6, citing Maharshal) | Contrary to Mechaber, **Shach (s.k. 10)** and **Taz/Maharshal (s.k. 6)** rule that while still attached to the hen's sinews (`מעורה בגידין`, `attachedToGidin = true`), the egg is deemed part of the hen's body (`חשוב כבשר לכל מילי`) and forbidden *D'Rabbanan* to eat with milk even *b'dieved* (`אבל אם הן מעורות אפי' בדיעבד אסור`). | `D'Rabbanan` (Shach/Taz eating, even *b'dieved*) | `YD87:5.unlaidEggMeorahBgidin` |
| `SA.YD.87.5.soft_shell_mechaber` | `shulchan_aruch` / `YD` | SA YD 87:5 (Mechaber); Beit Yosef YD 87 | Detached unlaid egg (`אינה מעורה בגידין`) that has both white and yolk (`חלמון וחלבון`) but lacks a completed hard outer shell (`קליפתן רכה`): per **Mechaber**, it is already a complete egg (`גמורה`) and permitted to eat with milk even *l'chatchila*. | `Not Applicable (Scoped)` (Mechaber) | `YD87:5.unlaidEggSoftShell` |
| `SHACH.YD.87.5.soft_shell_lchatchila` | `shach` / `YD` | Shach YD 87:5 (s.k. 10, citing Rashbam, Mordechai, Issur v'Heter) | Detached unlaid egg with white and yolk but WITHOUT a completed hard shell (`קליפתן רכה עדיין אפילו אינן מעורות`): **Shach** rules stringently *l'chatchila* (`לכתחלה אין לאכול בחלב`). (There is no Rema gloss on 87:5.) | `D'Rabbanan` (Shach *l'chatchila* eating) | `YD87:5.unlaidEggSoftShell` |
| `SHACH.YD.87.5.soft_shell_bdieved` | `shach` / `YD` | SA & Shach YD 87:5 (s.k. 10) | Detached soft-shelled unlaid egg (white + yolk, no hard shell) already mixed with milk (*b'dieved*) is permitted *L'Kuli Alma* (`אבל בדיעבד אם נתבשלו עם חלב נראה דמותר`). | `Not Applicable (Scoped)` (*b'dieved*) | None (*L'Kuli Alma* *b'dieved*) |

### Se'if 6 — Non-Fire Cooking, Blood, Post-Mortem Milk & Male Animal Milk

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.87.6.blood` | `shulchan_aruch` / `YD` | SA YD 87:6; Shach s.k. 16 | Blood (`דם`) is excluded from *Basar B'Chalav* (`המבשל דם בחלב פטור`). Its *D'Oraisa — Kares* eating prohibition is enforced separately by `BasicKashrus` (`SA.YD.66.1`). | `Not Applicable (Scoped)` (*Basar B'Chalav*) | None (orthogonal `SA.YD.66.1` *Kares*) |
| `SA.YD.87.6.non_fire` | `shulchan_aruch` / `YD` | SA YD 87:6; Shach s.k. 17–19; Taz s.k. 7 | Non-fire heating — smoking (`מעושן`) or hot springs (`חמי טבריה`) — is not Torah `דרך בישול`; hence forbidden *D'Rabbanan* in cooking and eating, permitted in *hana'ah*. | `D'Rabbanan` (cook / eat); `Not Applicable` (*hana'ah*) | None (*L'Kuli Alma*) |
| `SA.YD.87.6.dead_milk` | `shulchan_aruch` / `YD` | SA YD 87:6; Shach s.k. 20 | Milk extracted from a dead/slaughtered kosher livestock animal (`חלב מתה`) is exempt from Torah lashes (*patur*) but forbidden *D'Rabbanan* in cooking and eating with kosher livestock; permitted in *hana'ah*. | `D'Rabbanan` (cook / eat); `Not Applicable` (*hana'ah*) | None (*L'Kuli Alma*) |
| `SA.YD.87.6.male_mechaber` | `shulchan_aruch` / `YD` | SA YD 87:6 (Mechaber); Rambam *Ma'achalos Asuros* 9:7; Shach s.k. 21 | Milk from a male kosher animal (`חלב זכר`): **Mechaber** (following Rambam/Rif/Tosafos) rules *patur aval assur* — Rabbinic milk (`D'Rabbanan` to cook/eat with meat, permitted in *hana'ah*). | `D'Rabbanan` (Mechaber) | `YD87:6.maleAnimalMilk` |
| `REMA.YD.87.6.male_rema` | `rema` / `YD` | Rema YD 87:6 (*Yesh Omrim*); Taz s.k. 8; Shach s.k. 21 | **Rema** cites *Yesh Omrim* that male animal milk (`חלב זכר`) is not halachic milk at all (`אינו חלב כלל`) and is permitted even to eat with meat. | `Not Applicable (Scoped)` (Rema) | `YD87:6.maleAnimalMilk` |

### Se'if 7 — *Shalil* Fetus & Non-Flesh Structural Parts

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.87.7.shalil` | `shulchan_aruch` / `YD` | SA YD 87:7; Shach s.k. 22; Taz s.k. 9 | A fetus (`שליל`) found inside a slaughtered kosher livestock mother has full Torah livestock meat status (`בשר בהמה` — *D'Oraisa — Lav* when fire-cooked with Torah milk). (A *chayah* fetus has *chayah* Rabbinic status.) | `D'Oraisa — Lav` (livestock *shalil* fire-cooked) | None (*L'Kuli Alma*) |
| `SA.YD.87.7.non_flesh` | `shulchan_aruch` / `YD` | SA YD 87:7; Shach s.k. 23–25; Taz s.k. 10 | Non-flesh structural parts of kosher livestock — hide (`עור`), bones (`עצמות`), sinews (`גידים`), placenta (`שליא`), soft horns/hooves (`קרנים וטלפים הרכים`) — are exempt from Torah lashes but *Assur D'Rabbanan* to eat with milk (permitted in cooking/*hana'ah*). | `D'Rabbanan` (eating); `Not Applicable` (cook / *hana'ah*) | None (*L'Kuli Alma*) |

### Se'if 8 — Cheese Whey (`נסיובי דחלבא` & Boiled Whey Water)

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.87.8.whey_doraisa` | `shulchan_aruch` / `YD` | SA YD 87:8 (*Yesh Mi She'omer*); Tosafos/Rosh; Rema; Shach s.k. 26 | Raw first-drainage cheese whey (`נסיובי דחלבא` / `מי חלב`) is treated as full Torah-tier milk (`כחלב גמור` — *D'Oraisa — Lav* when fire-cooked with livestock flesh). | `D'Oraisa — Lav` (Mechaber / Rema) | `YD87:8.rawWheyNesiuvai` |
| `RAMBAM.YD.87.8.whey_derabanan` | `rambam` / `Ma'achalos Asuros` | Rambam *Ma'achalos Asuros* 9:13; Rif; SA YD 87:8 (*stam*) | Raw cheese whey is treated only as Rabbinic milk (*D'Rabbanan* in cooking/eating, permitted in *hana'ah*). | `D'Rabbanan` (Rambam / Rif) | `YD87:8.rawWheyNesiuvai` |
| `SA.YD.87.8.boiled_whey` | `shulchan_aruch` / `YD` | SA YD 87:6 & 87:8; Shach s.k. 27–28; Taz s.k. 11 | Twice-boiled clear whey water (`קום` / clear liquid after second boiling and skimming) is *Assur D'Rabbanan* with kosher livestock (permitted in *hana'ah*). | `D'Rabbanan` | None (*L'Kuli Alma*) |

### Se'if 9 — Milk Found Inside a Slaughtered Animal's Stomach (`חלב בקיבה`)

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.87.9.tzalul` | `shulchan_aruch` / `YD` | SA YD 87:9; Rambam *Ma'achalos Asuros* 9:16; Rif | Clear liquid milk found in a slaughtered kosher animal's stomach (`חלב צלול הנמצא בקיבה`): **Mechaber** (following Rambam/Rif) rules it is not halachic milk (`מותר`). | `Not Applicable (Scoped)` (Mechaber) | `YD87:9.liquidStomachMilk` |
| `REMA.YD.87.9.tzalul` | `rema` / `YD` | Rema YD 87:9; Tosafos/Rosh; Shach s.k. 29–30; Taz s.k. 12 | **Rema** (following Tosafos/Rosh) treats clear liquid stomach milk (`צלול`) as Rabbinic milk (*Assur D'Rabbanan* to cook/eat with meat; permitted in *hana'ah*). | `D'Rabbanan` (Rema) | `YD87:9.liquidStomachMilk` |
| `SA.YD.87.9.karush` | `shulchan_aruch` / `YD` | SA & Rema YD 87:9; Shach s.k. 31 | Curdled milk found in a slaughtered animal's stomach (`חלב קרוש בקיבה`) is mere digested waste (`פירשא בעלמא`) and excluded from *Basar B'Chalav* *L'Kuli Alma*. | `Not Applicable (Scoped)` | None (*L'Kuli Alma*) |

### Se'if 10 — Salted Stomach Milk Used as Rennet (`העמדה בחלב קיבה`)

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `REMA.YD.87.10.karush` | `rema` / `YD` | Rema YD 87:10; Shach s.k. 32; Taz s.k. 13 | Curdled stomach milk (`חלב קרוש`) salted inside the stomach skin remains `פירשא בעלמא` and permits cheese set with it *b'dieved* even without 60× (`אפילו בלא שישים`). | `Not Applicable (Scoped)` | None (*L'Kuli Alma*) |
| `REMA.YD.87.10.tzalul_ok` | `rema` / `YD` | Rema YD 87:10; Shach s.k. 33–34 | Salted liquid stomach milk (`חלב צלול שנמלח בעור הקיבה`) used to set cheese is nullified *b'dieved* when `milkVol ≥ 60 * rennetVol` (`ביטול בשישים`). | `Not Applicable (Scoped)` | None (*L'Kuli Alma* *b'dieved*) |
| `REMA.YD.87.10.tzalul_assur` | `rema` / `YD` | Rema YD 87:10; Shach s.k. 33–34 | Salted liquid stomach milk without 60× milk (`milkVol < 60 * rennetVol`) forbids the resulting cheese *D'Rabbanan*. | `D'Rabbanan` | None (*L'Kuli Alma*) |

### Se'if 11 — Stomach Skin Rennet, *Davar HaMa'amid* & *Zeh V'Zeh Gorem*

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.87.11.kosher_ok` | `shulchan_aruch` / `YD` | SA YD 87:11; Shach s.k. 35; Taz s.k. 14 | Kosher slaughtered stomach skin (`עור הקיבה הכשרה`) is NOT an intrinsically forbidden substance (`מעמיד דהיתרא`), so it IS nullified *b'dieved* in 60× milk (`milkVol ≥ 60 * rennetVol` or `rennetVol = 0`). | `Not Applicable (Scoped)` | None (*L'Kuli Alma* *b'dieved*) |
| `SA.YD.87.11.kosher_assur` | `shulchan_aruch` / `YD` | SA YD 87:11; Shach s.k. 35 | Kosher stomach skin without 60× milk imparts meat flavor (`נותן טעם`) to the cheese → *Assur D'Rabbanan* (*b'dieved*, no fire-cooking). | `D'Rabbanan` | None (*L'Kuli Alma*) |
| `SA.YD.87.11.zero` | `shulchan_aruch` / `YD` | SA YD 87:11 (Boundary guard) | Zero forbidden rennet volume (`rennetVol = 0`) introduces no prohibition regardless of coagulant flags. | `Not Applicable (Scoped)` | None |
| `SA.YD.87.11.maamid` | `shulchan_aruch` / `YD` | SA YD 87:11; Shach s.k. 35–36; Taz s.k. 14–15 | Intrinsically forbidden *neveilah* / *treifah* stomach skin (`עור קיבת נבילה`) acting as the sole coagulant is a *Davar HaMa'amid* (`דבר המעמיד אינו בטל אפילו באלף`) — NEVER nullified at any volume. | `D'Oraisa — Lav` | None (*L'Kuli Alma*) |
| `REMA.YD.87.11.zvzg_ok` | `rema` / `YD` | Rema YD 87:11; Shach s.k. 36–37; Taz s.k. 15 | *Zeh V'Zeh Gorem* (`זה וזה גורם`): when an independently sufficient permitted coagulant (`permittedAloneSufficient = .vadaiTrue`) sets the cheese alongside the forbidden skin AND `milkVol ≥ 60 * rennetVol`, 60× *bitul* is restored *b'dieved*. | `Not Applicable (Scoped)` (*b'dieved*) | None when `.vadaiTrue` + 60× |
| `REMA.YD.87.11.zvzg_below60` | `rema` / `YD` | Rema YD 87:11; Shach s.k. 36 | Even when *Zeh V'Zeh Gorem* applies, fewer than 60× milk (`milkVol < 60 * rennetVol`) leaves forbidden taste un-nullified → *Assur D'Oraisa*. | `D'Oraisa — Lav` | None (*L'Kuli Alma*) |
| `SHACH.YD.87.11.insufficient` | `shach` / `YD` | SA & Shach YD 87:11 (s.k. 36–37) | When the permitted coagulant could NOT set the cheese alone (`permittedAloneSufficient = .vadaiFalse`), the forbidden *neveilah* skin remains an essential active *Ma'amid* (`דבר המעמיד`) and is never nullified. | `D'Oraisa — Lav` | None (*L'Kuli Alma*) |
| `SHACH_TAZ.YD.87.11.safek` | `nosei_keilim` / `YD` | Shach YD 87:11 (s.k. 36–37) vs. Taz YD 87:11 (s.k. 15) | Open boundary when `milkVol ≥ 60 * rennetVol` but permitted coagulant sufficiency is uncertain (`.safek`): emits `PosekBoundary` with fail-safe floor `ASSUR (D'Oraisa — Lav)` for human *Posek* evaluation (*Shach* vs. *Taz*, *Hefsed Merubah*). | `D'Oraisa — Lav` (`PosekBoundary` floor) | **`PosekBoundary`** |

---

## Siman 88 — *Eating Meat & Dairy on the Same Table / Table Heker* (`אכילת בשר וגבינה על שלחן אחד`, Se'ifim 1–2)

Implemented in `HalachaLib/Spec/YorehDeah/Siman88.lean`, `HalachaLib/Text/YorehDeah/Siman88.lean`, and `HalachaLib/Proofs/YorehDeah/Siman88.lean` (re-exported by `HalachaLib/YorehDeah/Siman88.lean`).

### Se'if 1 — Eating Table vs. Prep/Staging Table & Single Diner (`שלחן שאוכל עליו` vs. `שלחן שסודר עליו`)

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.88.1.no_conflict` | `shulchan_aruch` / `YD` | SA YD 88:1; Shach s.k. 1 | When either meat (`בהמה`, `חיה`, `עוף`) or dairy (`גבינה` / `חלב`) is absent from the table (e.g., pareve/fish only), the table-separation decree does not apply. | `Not Applicable (Scoped)` | None (*L'Kuli Alma*) |
| `SA.YD.88.1.prep_table` | `shulchan_aruch` / `YD` | SA YD 88:1 | On a prep or staging table where dishes are merely arranged rather than eaten (`אבל בשלחן שסודר עליו התבשיל מותר ליתן זה בצד זה`), placing meat and dairy side by side is permitted (assuming no shared consumables). | `Not Applicable (Scoped)` | None (*L'Kuli Alma*) |
| `SA.YD.88.1.single_diner` | `shulchan_aruch` / `YD` | SA YD 88:1; Shach s.k. 1; Taz | Even kosher wild game or poultry (`אפילו בשר חיה ועוף`) may not be brought onto an eating table with dairy (or vice versa, Shach s.k. 1), and a single diner (`יחיד`) without a valid *Heker* is forbidden *D'Rabbanan* *L'Kuli Alma*. | `D'Rabbanan` | None (*L'Kuli Alma*) |

### Se'if 2 — Single-Diner *Heker* Machlokes, Strangers, Acquainted Diners, *Heker* Validity & Shared Consumables

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `BAER_HEITEV.YD.88.1.single_diner_heker_strict` | `nosei_keilim` / `YD` | *Ba'er Heitev* YD 88:2 (s.k. 1, citing *Beis Hillel*); *Aruch HaShulchan* YD 88:8; *Hafla'ah*; *Sfas Emes*; *Darchei Teshuvah* s.k. 18; *Kaf HaChaim* s.k. 16 | A single diner eating alone (`יחיד שיושב על השולחן ואין עמו שום אדם`) is forbidden *D'Rabbanan* even with a *Heker* (`שמא יבא לאכלם מחמת שכחה` — no second person to remind them). | `D'Rabbanan` (Ba'er Heitev / Aruch HaShulchan) | `YD88:1.singleDinerHeker` |
| `CHOCHMAS_ADAM.YD.88.1.single_diner_heker` | `nosei_keilim` / `YD` | *Chochmas Adam* Klal 40:11 | **Chochmas Adam** permits a single diner eating alone with a valid *Heker* (`וכ"ש אם אוכל בפני עצמו או עם ב"ב שצריך היכר`). | `Not Applicable (Scoped)` (Chochmas Adam) | `YD88:1.singleDinerHeker` |
| `SA.YD.88.2.strangers` | `shulchan_aruch` / `YD` | SA YD 88:2 | Two strangers who do not know each other (`אכסנאים שאין מכירין זה את זה`) may eat meat and dairy on the same table without a *Heker* (provided they do not share cup, bread, or salt). | `Not Applicable (Scoped)` | None (*L'Kuli Alma*) |
| `SA.YD.88.2.acquainted_requires_heker` | `shulchan_aruch` / `YD` | SA YD 88:2 | Two acquainted diners (`שני בני אדם המכירים זה את זה`) eating meat and dairy on the same table require a valid *Heker* (neutral Step-1 premise anchor). | Neutral premise step (Step 1) | None (*L'Kuli Alma*) |
| `SA.YD.88.2.strict_non_siblings_requires_heker` | `shulchan_aruch` / `YD` | SA YD 88:2; Shach s.k. 4; Taz | Acquainted non-siblings strict with each other (`מקפידין זה על זה`) still require a valid *Heker* per SA, Shach (s.k. 4) & Taz (neutral Step-1 premise anchor). | Neutral premise step (Step 1) | `YD88:2.strictNonSiblingsRequireHeker` |
| `SA.YD.88.2.strict_non_siblings_sa` | `shulchan_aruch` / `YD` | SA YD 88:2; Shach s.k. 4; Taz | Two acquainted diners require a *Heker* even if they are non-siblings who are strict with each other (`אפילו הם מקפידים זה על זה`), contrary to Maharshal → *Assur D'Rabbanan* without a valid *Heker*. | `D'Rabbanan` (SA / Shach / Taz) | `YD88:2.strictNonSiblingsRequireHeker` |
| `MAHARSHAL.YD.88.2.strict_non_siblings` | `nosei_keilim` / `YD` | Maharshal (cited in Shach YD 88:2 s.k. 4) | **Maharshal** permits acquainted non-siblings who are strict with each other (`מקפידין בשאינן אחין`) to eat meat and dairy on the same table without a *Heker*. | `Not Applicable (Scoped)` (Maharshal) | `YD88:2.strictNonSiblingsRequireHeker` |
| `SA.YD.88.2.heker_valid` | `shulchan_aruch` / `YD` | SA & Rema YD 88:2; Shach s.k. 7 | A valid *Heker* (`היכר`) — separate tablecloths (`מפה שלו`), a dedicated unused bread loaf (`פת להכירא שאין אוכלין ממנו`), or an object not normally placed on the table (`מנורה` / vessel when not normally there) — permits acquainted diners to eat on the same table. | `Not Applicable (Scoped)` | None (*L'Kuli Alma*) |
| `REMA.YD.88.2.bread_eaten_not_heker` | `rema` / `YD` | Rema YD 88:2 (citing *Aruch* & *Hagahos Asheri*) | Bread that diners are actually eating from during the meal (`אם אוכלים ממנו לא הוי היכר`) is NOT a valid *Heker* because meal bread is normally on the table anyway → *Assur D'Rabbanan*. | `D'Rabbanan` | None (*L'Kuli Alma*) |
| `REMA.YD.88.2.drinking_vessel_heker` | `rema` / `YD` | Rema YD 88:2; Beis Yosef OC 173; Shach s.k. 6 | An unusual drinking vessel not normally kept on the table (e.g., pitcher / individual vessel — not a single shared cup; `כלי ששותין ממנו ובלאו הכי אין דרכו להיות על השלחן`) remains a valid *Heker* even if diners drink from it during the meal (`אף על פי ששותין מן הכלי`). | `Not Applicable (Scoped)` (Rema / Shach) | `YD88:2.unusualDrinkingVesselHeker` |
| `BACH.YD.88.2.drinking_vessel_not_heker` | `nosei_keilim` / `YD` | Bach (cited in Shach YD 88:2 s.k. 6) | **Bach** rules that if diners drink from a vessel during the meal (even an unusual pitcher / individual vessel, not a shared cup; `אם שותין ממנו לא הוי היכר`), it is NOT a valid *Heker* → *Assur D'Rabbanan*. | `D'Rabbanan` (Bach) | `YD88:2.unusualDrinkingVesselHeker` |
| `SHACH_TAZ.YD.88.2.usual_object_not_heker` | `nosei_keilim` / `YD` | Shach YD 88:2 (s.k. 7); Taz | An object normally kept on the table (such as a standard candelabra/menorah, `מנורה דוקא כשאין דרכה להיות שם`) is NOT a valid *Heker* → *Assur D'Rabbanan*. | `D'Rabbanan` | None (*L'Kuli Alma*) |
| `SA.YD.88.2.no_heker` | `shulchan_aruch` / `YD` | SA YD 88:2 | Two acquainted diners (`שני בני אדם המכירים זה את זה`) eating meat and dairy on the same table with no *Heker* are forbidden *D'Rabbanan*. | `D'Rabbanan` | None (*L'Kuli Alma*) |
| `REMA_SHACH.YD.88.2.shared_consumable` | `rema` / `YD` | Rema YD 88:2 (*Hagahos Asheri*, *Issur v'Heter*); Shach s.k. 8 | Sharing a drinking cup (`כלי אחד`), bread loaf (`פת אחד`), or salt dish (`כלי של מלח`) between meat and dairy diners is *Assur D'Rabbanan* *L'Kuli Alma* — **even on two separate tables and even for two strangers** (`אפי' בשתי שולחנות ואפי' שני אכסנאים אסור`) because food residue adheres. | `D'Rabbanan` | None (*L'Kuli Alma*) |

---

## Siman 89 — *Waiting Times Between Meat & Dairy, Cleansing, Tavshil & Knives* (`שלא לאכול גבינה אחר בשר`, Se'ifim 1–4)

Implemented in `HalachaLib/Spec/YorehDeah/Siman89.lean`, `HalachaLib/Text/YorehDeah/Siman89.lean`, and `HalachaLib/Proofs/YorehDeah/Siman89.lean` (re-exported by `HalachaLib/YorehDeah/Siman89.lean`; conceptual *ta'amei ha'din* comparison in `HalachaLib/Lomdus/Siman89WaitingModels.lean`).

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.89.1.no_conflict` | `shulchan_aruch` / `YD` | SA YD 89:1 | No prior conflicting meat or dairy item → waiting/cleansing decree does not apply. | `Not Applicable (Scoped)` | None |
| `SA.YD.89.1.six_hours_ok` | `shulchan_aruch` / `YD` | SA YD 89:1; Rambam MA 9:28; Rif; Rema (*v'chein nachon*) | Six full hours (360 min) elapsed after eating meat (livestock, *chayah*, *of*, chewed meat for infant, or meat fat) with no meat between teeth → dairy permitted. | `Not Applicable (Scoped)` | `YD89:1.waitSixHours` |
| `REMA.YD.89.1.one_hour_ok` | `rema` / `YD` | Rema YD 89:1 (*minhag pashut b'medinos eilu*) | Under Rema's 1-hour custom, waiting 60 minutes plus *Birkas HaMazon* permits dairy. | `Not Applicable (Scoped)` | `YD89:1.waitSixHours`, `YD89:1.oneHourVsTosafos` |
| `TOSAFOS.YD.89.1.immediate_ok` | `nosei_keilim` / `YD` | Tosafos (Chullin 105a *l'seudasa*); Mordechai; Raavyah; Rema YD 89:1 (*Yeish Omrim*) | Under Tosafos & Mordechai (*Yeish Omrim*), *siluk*, *Birkas HaMazon*, *kinuach*, and *hadachah* permit dairy immediately. | `Not Applicable (Scoped)` | `YD89:1.oneHourVsTosafos` |
| `SA.YD.89.1.wait_insufficient` | `shulchan_aruch` / `YD` | SA & Rema YD 89:1 | Required waiting window or meal separation after meat has not been completed → *Assur D'Rabbanan*. | `D'Rabbanan` | `YD89:1.waitSixHours` |
| `REMA.YD.89.1.one_hour_needs_bentching` | `rema` / `YD` | Rema YD 89:1 (`אבל בלא ברכת המזון לא מהני המתנת שעה`) | Under the 1-hour custom, waiting one hour WITHOUT *Birkas HaMazon* is ineffective → *Assur D'Rabbanan*. | `D'Rabbanan` | `YD89:1.oneHourVsTosafos` |
| `SA.YD.89.1.meat_between_teeth` | `shulchan_aruch` / `YD` | SA YD 89:1 (`אם יש בשר בין השינים צריך להסירו`) | Unremoved meat between teeth forbids dairy *L'Kuli Alma* even after waiting the full period. | `D'Rabbanan` | None (*L'Kuli Alma*) |
| `REMA.YD.89.1.teeth_rinse` | `rema` / `YD` | Rema YD 89:1 (citing Ran); Shach s.k. 4 | After removing meat found between teeth, one must rinse mouth (*hadachah*; Shach adds *kinuach*) before dairy. | `D'Rabbanan` | None (*L'Kuli Alma*) |
| `SA.YD.89.2.poultry_exempt` | `shulchan_aruch` / `YD` | SA YD 89:2 (`בשר עוף אחר גבינה אינו צריך לא קינוח ולא נטילה`) | Eating poultry after regular soft cheese/milk requires neither *kinuach*, *hadachah*, nor *netilas yadayim*. | `Not Applicable (Scoped)` | None (*L'Kuli Alma* for soft dairy) |
| `SA.YD.89.2.clears_valid` | `shulchan_aruch` / `YD` | SA YD 89:2 | Eating livestock/*chayah* meat after soft dairy is permitted once hands are clean/washed with water, valid *kinuach* is chewed, and *hadachah* performed. | `Not Applicable (Scoped)` | None |
| `SA.YD.89.2.needs_hands` | `shulchan_aruch` / `YD` | SA YD 89:2; Shach s.k. 6 (`ודוקא במים`) | Eating livestock/*chayah* meat after cheese requires clean daytime hand inspection or washing specifically with water (mandatory at night). | `D'Rabbanan` | None |
| `SA.YD.89.2.needs_kinuach` | `shulchan_aruch` / `YD` | SA YD 89:2 (`חוץ מקימחא ותמרי וירקא`) | Requires valid solid *kinuach* (bread, etc.; NOT flour, dates, or leafy vegetables). | `D'Rabbanan` | None |
| `SA.YD.89.2.needs_hadachah` | `shulchan_aruch` / `YD` | SA YD 89:2 (`ידיח פיו במים או ביין`) | Requires mouth rinse (*hadachah*) with water or wine. | `D'Rabbanan` | None |
| `REMA.YD.89.2.hard_cheese_wait_ok` | `rema` / `YD` | Rema YD 89:2 | Waiting period after hard aged cheese (*gevinah kashah*) completed → permitted. | `Not Applicable (Scoped)` | `YD89:2.hardCheeseWait` |
| `REMA.YD.89.2.hard_cheese_wait_assur` | `rema` / `YD` | Rema YD 89:2 (`וכל שהגבינה קשה אין אוכלין אחריה אפילו בשר עוף`); Shach s.k. 15; Taz s.k. 4 | Custom requires meat-style wait after hard aged/wormy cheese (≥ 6 months) even before poultry. | `D'Rabbanan` | `YD89:2.hardCheeseWait` |
| `SA.YD.89.2.hard_cheese_lenient_ok` | `shulchan_aruch` / `YD` | SA YD 89:2; Rema (*Yeish Mekilin*) | Under SA / *Yeish Mekilin*, *kinuach*, *hadachah*, and water handwashing suffice even after hard cheese. | `Not Applicable (Scoped)` | `YD89:2.hardCheeseWait` |
| `REMA.YD.89.3.pareve_meat_pot_ok` | `rema` / `YD` | Rema YD 89:3 (`רק שנתבשל בקדירה של בשר מותר לאכול אחריו גבינה`) | Pareve food cooked in a meat pot without actual meat requires NO wait before dairy *L'Kuli Alma*. | `Not Applicable (Scoped)` | None (*L'Kuli Alma*) |
| `REMA.YD.89.3.meat_tavshil_wait` | `rema` / `YD` | Rema & Beis Yosef YD 89:3 (`ונהגו עכשיו להחמיר... ואין לשנות ולפרוץ גדר`) | Universal custom requires full waiting after a meat dish/broth (*tavshil shel basar*). | `D'Rabbanan` | `YD89:3.tavshilShelBasar` |
| `SA.YD.89.3.meat_tavshil_ok` | `shulchan_aruch` / `YD` | Strict SA text YD 89:3 | Strict SA text permits dairy after meat *tavshil* (with handwashing before actual cheese). | `Not Applicable (Scoped)` | `YD89:3.tavshilShelBasar` |
| `SA.YD.89.3.meat_tavshil_needs_hands` | `shulchan_aruch` / `YD` | SA YD 89:3 | Eating actual cheese after meat *tavshil* requires handwashing even under strict SA. | `D'Rabbanan` | `YD89:3.tavshilShelBasar` |
| `SA_REMA.YD.89.3.dairy_tavshil_ok` | `rema` / `YD` | SA & Rema YD 89:3 | Eating meat after dairy *tavshil* permitted after handwashing (if touched) and mouth cleansing for livestock/*chayah*. | `Not Applicable (Scoped)` | None |
| `SA_REMA.YD.89.3.dairy_tavshil_needs_hands` | `rema` / `YD` | SA & Rema YD 89:3 | Touching dairy *tavshil* by hand requires water handwashing before meat. | `D'Rabbanan` | None |
| `REMA.YD.89.3.shamash_exempt` | `rema` / `YD` | Rema YD 89:3 (citing BY & Rashi) | Server (*shamash*) who is not eating is exempt from intermediate handwashing. | `Not Applicable (Scoped)` | `YD89:3.shamashHandwash` |
| `SHACH.YD.89.3.shamash_must_wash` | `shach` / `YD` | Shach YD 89:3 (s.k. 21) | Shach rules a server touching food by hand must wash hands between meat and dairy dishes. | `D'Rabbanan` | `YD89:3.shamashHandwash` |
| `SA.YD.89.4.bread_cleared` | `shulchan_aruch` / `YD` | SA YD 89:4 | Leftover bread from cheese meal cleared from table → permitted before meat. | `Not Applicable (Scoped)` | None |
| `SA.YD.89.4.bread_unclean` | `shulchan_aruch` / `YD` | SA YD 89:4 | Must clear leftover bread eaten with cheese from table before eating meat. | `D'Rabbanan` | None |
| `SA.YD.89.4.tablecloth_clean` | `shulchan_aruch` / `YD` | SA YD 89:4 | Separate/clean tablecloth used → permitted. | `Not Applicable (Scoped)` | None |
| `SA_REMA.YD.89.4.tablecloth_reused` | `shulchan_aruch` / `YD` | SA & Rema YD 89:4 | Forbidden to eat dairy on a meat tablecloth (and vice versa per Rema). | `D'Rabbanan` | None |
| `BY.YD.89.4.knife_neitzah` | `nosei_keilim` / `YD` | Beis Yosef & Rema YD 89:4 (*ikkar hadin*) | Sticking knife in hard ground (*ne'itzah*) permits cutting cold opposite food *m'ikar hadin*. | `Not Applicable (Scoped)` | `YD89:4.knifeNeitzah` |
| `SA_REMA.YD.89.4.knife_custom` | `rema` / `YD` | SA & Rema YD 89:4 (`אין לשנות מנהג ישראל`) | Forbidden to cut cold cheese (or bread for cheese) with a meat knife and vice versa; universal custom requires two marked knives. | `D'Rabbanan` | `YD89:4.knifeNeitzah` |

---

## Siman 92 — *Chatichah Na'asis Neveilah* (`חתיכה נעשית נבלה — חנ"נ`, Se'ifim 1–4)

Implemented in `HalachaLib/Spec/YorehDeah/Siman92.lean`, `HalachaLib/Text/YorehDeah/Siman92.lean`, and `HalachaLib/Proofs/YorehDeah/Siman92.lean` (re-exported by `HalachaLib/YorehDeah/Siman92.lean`).

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.92.1.zero_drop` | `shulchan_aruch` / `YD` | SA YD 92:1 | Zero forbidden drop volume (`dropVol = 0`) produces no prohibition on hit piece or rest of pot. | `Not Applicable (Scoped)` | None |
| `SA.YD.92.1.hit_piece_local_60` | `shulchan_aruch` / `YD` | SA YD 92:1; Shach s.k. 1–3; Taz s.k. 1 | When the hit piece alone contains 60× against the drop (`pieceVol ≥ 60 * dropVol`), the drop is nullified locally; no *Chanan* occurs and both piece and pot are permitted. | `Not Applicable (Scoped)` | None (*L'Kuli Alma*) |
| `SA.YD.92.1.hit_piece_assur` | `shulchan_aruch` / `YD` | SA YD 92:1; Shach s.k. 2–5; Taz s.k. 1–3 | When a forbidden drop falls on a protruding piece in an unstirred, uncovered pot and `pieceVol < 60 * dropVol`, the hit piece itself (`חתיכה עצמה`) absorbs un-nullified forbidden taste and is *Assur D'Oraisa* regardless of `restOfPotVol`. | `D'Oraisa — Lav` (or `unspecified` for generic `otherTorahIssur`) | None (*L'Kuli Alma*) |
| `SA.YD.92.1_2.stirred_covered_ok` | `shulchan_aruch` / `YD` | SA YD 92:1–2; Shach s.k. 6–11; Taz s.k. 4–7 | If the pot was stirred (`גיס`) or covered (`כיסה`) immediately so steam/liquid distributed the drop throughout the entire pot, and `pieceVol + restOfPotVol ≥ 60 * dropVol`, NO *Chanan* occurs and the entire pot (including hit piece) is permitted *L'Kuli Alma*. | `Not Applicable (Scoped)` | None (*L'Kuli Alma*) |
| `SA.YD.92.1_2.stirred_covered_below60` | `shulchan_aruch` / `YD` | SA YD 92:1–2; Shach s.k. 6–11 | Even when stirred/covered (`גיס`/`כיסה`), if total pot volume `pieceVol + restOfPotVol < 60 * dropVol`, the entire pot is *Assur D'Oraisa*. | `D'Oraisa — Lav` (or `unspecified` for generic `otherTorahIssur`) | None (*L'Kuli Alma*) |
| `SA.YD.92.4.chanan_bbc_doraisa` | `shulchan_aruch` / `YD` | SA YD 92:4; Shach s.k. 17–18; Taz s.k. 11 | In *Basar B'Chalav* (`חתיכה נעשית נבלה בבשר בחלב`, `.milkOnMeat`), *Chanan* applies *L'Kuli Alma*: the entire hit piece turns into forbidden volume (`pieceVol + dropVol`). If `restOfPotVol < 60 * (pieceVol + dropVol)`, the rest of the pot is *Assur D'Oraisa*. | `D'Oraisa — Lav` | None (*L'Kuli Alma*) |
| `SA.YD.92.4.chanan_bbc_bitul_ok` | `shulchan_aruch` / `YD` | SA YD 92:1–4; Shach s.k. 17–18 | Even after *Chanan* fires on the hit piece, if `restOfPotVol ≥ 60 * (pieceVol + dropVol)`, the rest of the pot is permitted after removing the forbidden hit piece. | `Not Applicable (Scoped)` (rest of pot) | None (*L'Kuli Alma*) |
| `SA.YD.92.4.mechaber_shear_issur` | `shulchan_aruch` / `YD` | SA YD 92:4 (Mechaber); Rambam; Rashba | For *She'ar Issurim* (`שאר איסורים`, `.otherTorahIssur`), **Mechaber** rules *Chanan* does NOT apply: measure 60× against `dropVol` alone (`restOfPotVol ≥ 60 * dropVol` permits rest of pot). | `Not Applicable (Scoped)` (Mechaber, when `≥ 60 * dropVol`) | `YD92:4.chananOnOtherIssurim` |
| `REMA.YD.92.4.chanan_shear_issur` | `rema` / `YD` | Rema YD 92:4; Shach s.k. 19–21; Taz s.k. 12–13 | For *She'ar Issurim*, **Rema** applies *Chanan* (`חנ"נ בשאר איסורים`), amplifying required volume to `60 * (pieceVol + dropVol)`. Inside the divergence window `60 * dropVol ≤ restOfPotVol < 60 * (pieceVol + dropVol)`, the prohibition is **D'Rabbanan** per Shach (s.k. 19–21) and Taz (s.k. 12). | `D'Rabbanan` (Rema, when `≥ 60 * dropVol`) | `YD92:4.chananOnOtherIssurim` |
| `REMA_SHACH.YD.92.4.hefsed_merubah` | `nosei_keilim` / `YD` | Rema & Shach YD 92:4 (s.k. 19–21); Taz s.k. 12 | When Rema's *Chanan b'She'ar Issurim* forbids a pot that has `≥ 60 * dropVol` AND *Hefsed Merubah* (`הפסד מרובה`) is present, emit a `PosekBoundary` with formal floor `ASSUR (D'Rabbanan)` to consult a *Posek* on relying on Mechaber / lenient *Rishonim*. | `D'Rabbanan` (`PosekBoundary` floor) | `YD92:4.chananOnOtherIssurim` + **`PosekBoundary`** |
| `SA.YD.92.4.below_drop_60_doraisa` | `shulchan_aruch` / `YD` | SA & Rema YD 92:4 | When `restOfPotVol < 60 * dropVol`, there is not even 60× against the original Torah drop → *Assur D'Oraisa* *L'Kuli Alma* (even under Mechaber and even under *Hefsed Merubah*). | `D'Oraisa — Lav` / `unspecified` | None (*L'Kuli Alma*) |

---

## Simanim 95–96 — *Nat bar Nat* (`נותן טעם בר נותן טעם`) & *Davar Charif* (`דבר חריף`)

Implemented in `HalachaLib/Spec/YorehDeah/Siman95.lean`, `Siman96.lean` (plus `Text/` & `Proofs/`), and composed by `HalachaLib/Pipelines/UtensilTransfer.lean`.

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.95.pareve_pot` | `shulchan_aruch` / `YD` | SA YD 95:1–2 | Pareve food cooked in a pareve utensil (or whose absorbed flavor does not conflict with the companion food) triggers no *Basar B'Chalav* prohibition. | `Not Applicable (Scoped)` | None |
| `SA.YD.95.1.transfer_direct_residue` | `shulchan_aruch` / `YD` | SA YD 95:1 | Dirty utensil with tangible residue (*be'ein*) transfers direct flavor regardless of 24-hour age (`UtensilTransfer` Step 1). | Neutral transfer step (Step 1) | None (*L'Kuli Alma*) |
| `SA.YD.95.1.transfer_ben_yomo_nat_bar_nat` | `shulchan_aruch` / `YD` | SA YD 95:1–2 | Clean *ben-yomo* utensil transfers second-degree flavor (*Nat bar Nat*) to mild pareve food (`UtensilTransfer` Step 1). | Neutral transfer step (Step 1) | None (*L'Kuli Alma*) |
| `SA.YD.96.1.transfer_ben_yomo_charif` | `shulchan_aruch` / `YD` | SA YD 96:1–4 | Sharp food (*Davar Charif*) cooked in a *ben-yomo* utensil absorbs full direct flavor (breaks *Nat bar Nat*) (`UtensilTransfer` Step 1). | Neutral transfer step (Step 1) | None (*L'Kuli Alma*) |
| `SA.YD.95.1.direct_residue_issur` | `shulchan_aruch` / `YD` | SA YD 95:1; SA YD 98; Shach 95:1 | A dirty utensil with actual non-kosher residue (`ממשות בעין`, `hasActualResidueBein = true`) transfers direct forbidden substance (NOT *Nat bar Nat*) → *Assur D'Oraisa*. | `D'Oraisa — Lav` / `unspecified` | None (*L'Kuli Alma*) |
| `SA.YD.95.1.direct_residue_bbc_cooked` | `shulchan_aruch` / `YD` | SA YD 95:1 & 87:1; Shach 95:1 | Actual meat/dairy residue (`בעין`) transferred to food and cooked together with the opposite food (`cookedWithCompanion = true`) → *Assur D'Oraisa* (*Basar B'Chalav*). | `D'Oraisa — Lav` | None (*L'Kuli Alma*) |
| `SA.YD.95.1.direct_residue_bbc_cold` | `shulchan_aruch` / `YD` | SA YD 95:1 & 87:1 | Actual meat/dairy residue (`בעין`) transferred to food and eaten cold alongside the opposite food (`cookedWithCompanion = false`) → *Assur D'Rabbanan* (SA YD 87:1). | `D'Rabbanan` | None (*L'Kuli Alma*) |
| `SA.YD.95.1.dissura` | `shulchan_aruch` / `YD` | SA YD 95:1; Shach s.k. 1–2; Taz s.k. 1 | *Nat bar Nat d'Issura* (`נ"ט בר נ"ט דאיסורא`): cooking pareve food in a clean *ben yomo* non-kosher (`איסור`) utensil is forbidden *D'Oraisa* *L'Kuli Alma* (assuming `< 60×`); the *Nat bar Nat* leniency applies ONLY to *d'Heteira*. | `D'Oraisa — Lav` / `unspecified` | None (*L'Kuli Alma*) |
| `SA.YD.95.1_2.dheteira_mechaber` | `shulchan_aruch` / `YD` | SA YD 95:1–2 (Mechaber); Rambam; Rashba | *Nat bar Nat d'Heteira* (`נ"ט בר נ"ט דהיתרא`): non-charif pareve food cooked in a clean *ben yomo* meat/dairy pot may be eaten with the opposite food type even *l'chatchila* per **Mechaber**. | `Not Applicable (Scoped)` (Mechaber) | `YD95:2.natBarNatLchatchila` |
| `REMA.YD.95.2.dheteira_lchatchila` | `rema` / `YD` | Rema YD 95:2; Tosafos/Rosh; Shach s.k. 3–6; Taz s.k. 3–4 | **Rema** forbids eating *Nat bar Nat d'Heteira* with the opposite food type *l'chatchila* (`אין לאכלו לכתחילה עם המין שכנגדו` — *D'Rabbanan*), permitting it only *b'dieved*. | `D'Rabbanan` (Rema *l'chatchila*) | `YD95:2.natBarNatLchatchila` |
| `SA_REMA.YD.95.2.dheteira_bdieved` | `shulchan_aruch` / `YD` | SA & Rema YD 95:2; Shach s.k. 4 | *Nat bar Nat d'Heteira* that was already mixed with the opposite food type (*b'dieved*) is permitted *L'Kuli Alma*. | `Not Applicable (Scoped)` | None (*L'Kuli Alma*) |
| `REMA.YD.95.2_96.4.charif_ben_yomo_cooked` | `rema` / `YD` | Rema YD 95:2; SA & Rema YD 96:4; Shach 95:6, 96:21; Taz 95:3, 96:14 | A sharp/pungent food (`דבר חריף`, e.g., onion/garlic) cooked in a *ben yomo* meat/dairy pot acquires full meat/dairy status (breaks *Nat bar Nat* *L'Kuli Alma*); cooking it together with the opposite food (`cookedWithCompanion = true`) is *Assur D'Oraisa*. | `D'Oraisa — Lav` | None (*L'Kuli Alma*) |
| `REMA.YD.95.2_96.4.charif_ben_yomo_cold` | `rema` / `YD` | Rema YD 95:2; YD 96:4; YD 87:1 | Same *Davar Charif* cooked in a *ben yomo* meat/dairy pot and eaten cold alongside the opposite food (`cookedWithCompanion = false`) → *Assur D'Rabbanan* *L'Kuli Alma*. | `D'Rabbanan` | None (*L'Kuli Alma*) |
| `SA.YD.96.1_4.charif_issur` | `shulchan_aruch` / `YD` | SA YD 96:1–4; Rema YD 96 & 103:6; Shach 96:18 | *Davar Charif* cooked in a non-kosher pot absorbs full non-kosher taste (*ben yomo* *L'Kuli Alma*; *eino ben yomo* per Rema's `אחולי מחליא לשבח`) → *Assur D'Oraisa* (`ben yomo`) / *Assur* per `YD96.charifRejuvenatesEinoBenYomo`. | `D'Oraisa — Lav` / `unspecified` | `YD96.charifRejuvenatesEinoBenYomo` (for *eino ben yomo*) |
| `REMA.YD.96.charif_eino_ben_yomo` | `rema` / `YD` | Rema YD 96:1–4 & 103:6; Shach 96:18, 103:17; Taz 96:11, 103:7 | **Rema** rules that *Davar Charif* (`דבר חריף`) rejuvenates the stale absorbed flavor of an *Eino Ben Yomo* (>24h) utensil back to favorable taste (`אחולי מחליא לשבח`), forbidding it with the opposite food type (or as non-kosher). | `D'Rabbanan` (meat/dairy *eino ben yomo*); `D'Oraisa` (non-kosher pot under Rema model) | `YD96.charifRejuvenatesEinoBenYomo` |
| `SA.YD.96.charif_eino_ben_yomo_mechaber` | `shulchan_aruch` / `YD` | SA YD 96 & 103:6 (Mechaber) | **Mechaber** holds an *Eino Ben Yomo* pot's absorbed taste remains *Nat Lifgam* (`נותן טעם לפגם`) even with *Davar Charif* (outside *duchka d'sakina* cutting pressure). | `Not Applicable (Scoped)` (*b'dieved*) | `YD96.charifRejuvenatesEinoBenYomo` |

---

## Simanim 98–101 — *Ta'aruvos*, *Bitul b'Shishim*, *Ein Mevatlin*, *Beryah* & *Davar Chashuv*

Implemented individually in `HalachaLib/Spec/YorehDeah/Siman98.lean`, `Siman99.lean`, `Siman100.lean`, `Siman101.lean` (plus `Text/` & `Proofs/`), and composed by `HalachaLib/Pipelines/PotBitul.lean`.

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.98.no_issur` | `shulchan_aruch` / `YD` | SA YD 98:1 | A pot containing no forbidden ingredients (or only zero-volume forbidden entries) has no *Ta'aruvos* prohibition. | `Not Applicable (Scoped)` | None |
| `SA.YD.98.1.bitul_ok` | `shulchan_aruch` / `YD` | SA YD 98:1; Shach s.k. 1–4; Taz s.k. 1–2 | *Bitul b'Shishim* (`ביטול בשישים`): *b'dieved*, when `totalPermittedVol ≥ 60 * totalForbiddenVol` and no non-nullifiable lock (*Beryah*, *Davar Chashuv*, *Ma'amid*, *Ein Mevatlin*) applies, the forbidden flavor is nullified. | `Not Applicable (Scoped)` | None (*L'Kuli Alma* *b'dieved*) |
| `SA.YD.98.1.below_60` | `shulchan_aruch` / `YD` | SA YD 98:1; Shach s.k. 1–4 | When `totalPermittedVol < 60 * totalForbiddenVol`, the forbidden flavor is NOT nullified; the pot inherits the strictest active forbidden ingredient's `NormTier` / `ProhibitionSeverity` (never downgraded by `intentionalNullification`!). | Strictest active ingredient's `ProhibitionSeverity` | None (*L'Kuli Alma*) |
| `SA.YD.99.5.ein_mevatlin` | `shulchan_aruch` / `YD` | SA YD 99:5; Shach s.k. 7–15; Taz s.k. 6–8 | *Ein Mevatlin Issur L'Chatchila* (`אין מבטלין איסור לכתחילה`): even when `≥ 60×` permitted volume exists, intentional nullification (*k'nas* on the perpetrator/beneficiaries) or proactive *l'chatchila* mixing forbids relying on *bitul* (*D'Rabbanan*). Checked AFTER `< 60×` so a `< 60×` *D'Oraisa* mixture is never downgraded! | `D'Rabbanan` (*k'nas* / *l'chatchila* guard) | Note: *Shach* vs. *Taz* nuances on *shogeg* / others benefiting remain in future scope |
| `SA.YD.99.maamid_sole` | `shulchan_aruch` / `YD` | SA YD 87:11; SA YD 99; Shach 87:35 | *Davar HaMa'amid Lo Batel* (`דבר המעמיד לא בטל`): an intrinsically forbidden sole coagulant/leavening agent (`isSoleMaamid = true`) inside a pot is NEVER nullified at any volume. | Strictest active ingredient's `ProhibitionSeverity` | None (*L'Kuli Alma*) |
| `SA.YD.100.1.beryah` | `shulchan_aruch` / `YD` | SA YD 100:1; Shach s.k. 1–5; Taz s.k. 1–3 | *Beryah Lo Batlah* (`בריה אינה בטלה אפילו באלף`): a whole, intact forbidden creature (`isBeryah = true`, e.g., whole insect) is NEVER nullified even in 1000× volume. | Strictest active ingredient's `ProhibitionSeverity` | None (*L'Kuli Alma*) |
| `SA.YD.101.1.davar_chashuv` | `shulchan_aruch` / `YD` | SA YD 101:1; Shach s.k. 1–7; Taz s.k. 1–5 | *Chatichah Ha'Re'uyah L'Hiskabed* (`חתיכה הראויה להתכבד` / `דבר חשוב`, `isDavarChashuv = true`): a dignified forbidden piece is not nullified in a mixture. | Strictest active ingredient's `ProhibitionSeverity` | Note: *min b'eino mino* / *sfeikah* nuances (YD 101:1–2) flagged for future expansion |

---

## Siman 103 — *Nosen Ta'am Lifgam* (`נותן טעם לפגם — נט"ל`) & *Eino Ben Yomo*

Implemented in `HalachaLib/Spec/YorehDeah/Siman103.lean`, `HalachaLib/Text/YorehDeah/Siman103.lean`, and `HalachaLib/Proofs/YorehDeah/Siman103.lean` (re-exported by `HalachaLib/YorehDeah/Siman103.lean`; composed by `HalachaLib/Pipelines/UtensilTransfer.lean`).

| Canonical `id` | `corpus` / `division` | Exact Reference & *Nosei Keilim* | Primary-Text Summary & Key Hebrew Terms | Severity / `DoraisaRung` | *Machlokes* / Boundary |
|---|---|---|---|---|---|
| `SA.YD.103.5.transfer_eino_ben_yomo_lifgam` | `shulchan_aruch` / `YD` | SA YD 103:5 | Clean *eino ben-yomo* utensil (>24h) imparts stale/impaired flavor (*Nat Lifgam*) (`NatBarNat` Step 1). | Neutral transfer step (Step 1) | None (*L'Kuli Alma* for non-charif; see `REMA.YD.103.6.charif_rejuvenation`) |
| `SA.YD.103.5.eino_ben_yomo_issur_bdieved` | `shulchan_aruch` / `YD` | SA YD 103:5; Shach s.k. 11–14; Taz s.k. 5–6 | A clean *Eino Ben Yomo* (>24h since last hot use, `אינו בן יומו`) non-kosher utensil imparts detrimental/stale taste (*Nat Lifgam*, `נותן טעם לפגם`); non-charif food cooked in it is permitted *b'dieved* *L'Kuli Alma*. | `Not Applicable (Scoped)` (*b'dieved*) | None (*L'Kuli Alma* for non-charif) |
| `SA.YD.103.5.eino_ben_yomo_issur_lchatchila` | `shulchan_aruch` / `YD` | SA YD 103:5; SA YD 93:1; SA YD 122:2; Shach 103:11 | Using a clean *Eino Ben Yomo* non-kosher utensil *l'chatchila* is forbidden *D'Rabbanan* (`גזירה אינו בן יומו אטו בן יומו`). | `D'Rabbanan` (*l'chatchila*) | None (*L'Kuli Alma*) |
| `SA.YD.103.5.eino_ben_yomo_bbc` | `shulchan_aruch` / `YD` | SA YD 95:2 & 103:5; Shach 95:4 | Non-charif pareve food cooked in a clean *Eino Ben Yomo* meat/dairy pot acquires only stale taste (`נט"ל`) and may be eaten with the opposite food type. | `Not Applicable (Scoped)` | None (*L'Kuli Alma* for non-charif) |
| `REMA.YD.103.6.charif_rejuvenation` | `rema` / `YD` | Rema YD 103:6 & YD 96; Shach 103:17; Taz 103:7 | Cross-reference with `REMA.YD.96.charif_eino_ben_yomo`: sharp/pungent food (`דבר חריף`) rejuvenates stale *Eino Ben Yomo* *bliyos* back to favorable taste (`אחולי מחליא לשבח`) per Rema, vs. remaining *Nat Lifgam* per Mechaber. | `D'Rabbanan` (meat/dairy) / `D'Oraisa` (non-kosher) per Rema | `YD96.charifRejuvenatesEinoBenYomo` |

---

## Meta / Structural Anchors (`HalachaLib/Core.lean`)

| Canonical `id` | `corpus` / `division` | Exact Reference | Purpose |
|---|---|---|---|
| `CONVERGENCE.<dispute.id>` | `nosei_keilim` / `Machlokes` | `dispute.source` | Emitted automatically by `mergeDerivationLists` (`Core.kuli_alma_convergence`) when both sides of a *machlokes* converge *M'Mah Nafshach* (`ממה נפשך`) to the identical `CertifiedPsak.outcomeKey` via different derivation steps—preserving BOTH derivations without silently dropping a module or leaking one *shita*. |
