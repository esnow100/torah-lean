import HalachaLib.Spec.YorehDeah.Siman88
import HalachaLib.Text.YorehDeah.Siman88

/-!
# `HalachaLib.Proofs.YorehDeah.Siman88` — Derivations, Soundness Proofs & Receipts (YD 88:1–2)

All proof machinery, constructive `Type`-valued derivations (`HekerRequirementDeriv`,
`Siman88Deriv`), strong soundness theorems (`deriveSiman88_eq_eval`,
`deriveSiman88StepTree_eval_floorRuling`), safety/monotonicity/tier-ceiling invariants,
*L'Kuli Alma* universality proofs, concrete *machlokes* / *nafkah minah* regressions, and
4-part `PsakReceipt` entrypoints for SA & Rema YD 88:1–2 + Shach s.k. 1–8 + Taz.

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman88` and `HalachaLib.Text.YorehDeah.Siman88`
via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman88

open HalachaLib

namespace ShitaMechaberRemaShach
scoped instance instSingleDinerHeker  : SingleDinerHekerHelpsRule := ⟨false⟩
scoped instance instStrictNonSiblings : StrictNonSiblingsRequireHekerRule := ⟨true⟩
scoped instance instUnusualVessel     : UnusualDrinkingVesselValidHekerRule := ⟨true⟩
def bundle : Shita88 := NamedPosek88.mechaberRemaShach.shita88
end ShitaMechaberRemaShach

namespace ShitaMaharshal
scoped instance instSingleDinerHeker  : SingleDinerHekerHelpsRule := ⟨false⟩
scoped instance instStrictNonSiblings : StrictNonSiblingsRequireHekerRule := ⟨false⟩
scoped instance instUnusualVessel     : UnusualDrinkingVesselValidHekerRule := ⟨true⟩
def bundle : Shita88 := NamedPosek88.maharshal.shita88
end ShitaMaharshal

namespace ShitaBach
scoped instance instSingleDinerHeker  : SingleDinerHekerHelpsRule := ⟨false⟩
scoped instance instStrictNonSiblings : StrictNonSiblingsRequireHekerRule := ⟨true⟩
scoped instance instUnusualVessel     : UnusualDrinkingVesselValidHekerRule := ⟨false⟩
def bundle : Shita88 := NamedPosek88.bach.shita88
end ShitaBach

namespace ShitaChochmasAdam
scoped instance instSingleDinerHeker  : SingleDinerHekerHelpsRule := ⟨true⟩
scoped instance instStrictNonSiblings : StrictNonSiblingsRequireHekerRule := ⟨true⟩
scoped instance instUnusualVessel     : UnusualDrinkingVesselValidHekerRule := ⟨true⟩
def bundle : Shita88 := NamedPosek88.chochmasAdam.shita88
end ShitaChochmasAdam

/-- Whether a `ScopedVerdict` represents an open `PosekBoundary` (`needsPosek`). -/
def isNeedsPosek88 : ScopedVerdict → Bool
  | .needsPosek _ _ _ _ => true
  | .notApplicable _ _  => false
  | .applies _ _ _      => false

/-! ## 1. Constructive `Type`-Valued Derivations (`HekerRequirementDeriv` & `Siman88Deriv`) -/

/-- Constructive witness explaining why an eating-table diner setup requires a *Heker*
(recording `disputeStrictNonSiblingsRequireHeker` whenever consulted). -/
inductive HekerRequirementDeriv
    [strictRule : StrictNonSiblingsRequireHekerRule]
    (diners : DinerSetup) : Type where
  | acquainted (h : diners = .twoAcquainted) :
      HekerRequirementDeriv diners
  | strict_non_siblings_sa
      (h : diners = .twoAcquaintedStrictNonSiblings)
      (hshita : strictRule.requiresHeker = true) :
      HekerRequirementDeriv diners

def HekerRequirementDeriv.disputesUsed
    [StrictNonSiblingsRequireHekerRule] {d : DinerSetup} :
    HekerRequirementDeriv d → List DisputeSide
  | .acquainted _               => []
  | .strict_non_siblings_sa _ _ => [⟨disputeStrictNonSiblingsRequireHeker, true⟩]

def HekerRequirementDeriv.toDerivationNode
    [StrictNonSiblingsRequireHekerRule] {d : DinerSetup} :
    HekerRequirementDeriv d → DerivationNode
  | .acquainted _ =>
    .node "YD88.diners.acquainted"
      "Two acquainted diners (makirim zeh es zeh) require a valid Table Heker"
      Seif02.anchorAcquaintedRequiresHeker [("diners", d.pretty)] [] []
  | .strict_non_siblings_sa _ _ =>
    .node "YD88.diners.strict_non_siblings_sa"
      "SA YD 88:2, Shach (s.k. 4) & Taz: Acquainted non-siblings strict with each other (makpidin) still require a valid Heker"
      Seif02.anchorStrictNonSiblingsRequiresHeker [("diners", d.pretty)]
      [⟨disputeStrictNonSiblingsRequireHeker, true⟩] []

/-- Constructive `Type`-valued derivation for SA & Rema YD 88:1–2.
Every `MUTAR` (`.notApplicable`) and `ASSUR` (`.applies`) constructor binds directly to its
exact `SourceAnchor`, `List IssurFinding`, and consulted `DisputeSide`s—making citation drift
structurally impossible. -/
inductive Siman88Deriv
    [singleRule : SingleDinerHekerHelpsRule]
    [strictRule : StrictNonSiblingsRequireHekerRule]
    [vessRule : UnusualDrinkingVesselValidHekerRule]
    (sc : TableScenario) : ScopedVerdict → Type where
  | no_conflict
      (h : Seif01.hasMeatDairyConflict sc.meat sc.dairy = false) :
      Siman88Deriv sc (.notApplicable .basarBeChalav Seif01.anchorNoConflict.toCitation)
  | shared_consumable_forbidden
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hsh : Seif02.hasSharedConsumable sc.shared = true) :
      Siman88Deriv sc (.applies .basarBeChalav .derabanan Seif02.anchorSharedConsumable.toCitation)
  | prep_table_permitted
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hnsh : Seif02.hasSharedConsumable sc.shared = false)
      (hrole : sc.role = .prepOrStagingTable) :
      Siman88Deriv sc (.notApplicable .basarBeChalav Seif01.anchorPrepTable.toCitation)
  | single_diner_no_valid_heker
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hnsh : Seif02.hasSharedConsumable sc.shared = false)
      (hrole : sc.role = .eatingTable)
      (hd : sc.diners = .singleDiner)
      (hcand : Seif02.hasCandidateHeker sc.heker = false) :
      Siman88Deriv sc (.applies .basarBeChalav .derabanan Seif01.anchorSingleDiner.toCitation)
  | single_diner_heker_strict_forbidden
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hnsh : Seif02.hasSharedConsumable sc.shared = false)
      (hrole : sc.role = .eatingTable)
      (hd : sc.diners = .singleDiner)
      (hcand : Seif02.hasCandidateHeker sc.heker = true)
      (hsingle : singleRule.hekerHelps = false) :
      Siman88Deriv sc (.applies .basarBeChalav .derabanan Seif02.anchorSingleDinerHekerStrict.toCitation)
  | single_diner_heker_chochmas_adam_standard
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hnsh : Seif02.hasSharedConsumable sc.shared = false)
      (hrole : sc.role = .eatingTable)
      (hd : sc.diners = .singleDiner)
      (hsingle : singleRule.hekerHelps = true)
      (hh : sc.heker = .separateTablecloths ∨ sc.heker = .dedicatedUnusedBread ∨ sc.heker = .objectNotNormallyThere) :
      Siman88Deriv sc (.notApplicable .basarBeChalav Seif02.anchorSingleDinerHekerChochmasAdam.toCitation)
  | single_diner_heker_chochmas_adam_vessel_rema
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hnsh : Seif02.hasSharedConsumable sc.shared = false)
      (hrole : sc.role = .eatingTable)
      (hd : sc.diners = .singleDiner)
      (hsingle : singleRule.hekerHelps = true)
      (hh : sc.heker = .unusualDrinkingVesselUsed)
      (hv : vessRule.isValid = true) :
      Siman88Deriv sc (.notApplicable .basarBeChalav Seif02.anchorSingleDinerHekerChochmasAdam.toCitation)
  | single_diner_heker_chochmas_adam_vessel_bach
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hnsh : Seif02.hasSharedConsumable sc.shared = false)
      (hrole : sc.role = .eatingTable)
      (hd : sc.diners = .singleDiner)
      (hsingle : singleRule.hekerHelps = true)
      (hh : sc.heker = .unusualDrinkingVesselUsed)
      (hv : vessRule.isValid = false) :
      Siman88Deriv sc (.applies .basarBeChalav .derabanan Seif02.anchorDrinkingVesselNotHeker.toCitation)
  | strangers_permitted
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hnsh : Seif02.hasSharedConsumable sc.shared = false)
      (hrole : sc.role = .eatingTable)
      (hd : sc.diners = .twoStrangers) :
      Siman88Deriv sc (.notApplicable .basarBeChalav Seif02.anchorStrangers.toCitation)
  | strict_non_siblings_maharshal_permitted
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hnsh : Seif02.hasSharedConsumable sc.shared = false)
      (hrole : sc.role = .eatingTable)
      (hd : sc.diners = .twoAcquaintedStrictNonSiblings)
      (hshita : strictRule.requiresHeker = false) :
      Siman88Deriv sc (.notApplicable .basarBeChalav Seif02.anchorStrictNonSiblingsMaharshal.toCitation)
  | heker_valid_standard
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hnsh : Seif02.hasSharedConsumable sc.shared = false)
      (hrole : sc.role = .eatingTable)
      (hr : HekerRequirementDeriv sc.diners)
      (hh : sc.heker = .separateTablecloths ∨ sc.heker = .dedicatedUnusedBread ∨ sc.heker = .objectNotNormallyThere) :
      Siman88Deriv sc (.notApplicable .basarBeChalav Seif02.anchorHekerValid.toCitation)
  | heker_valid_drinking_vessel_rema
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hnsh : Seif02.hasSharedConsumable sc.shared = false)
      (hrole : sc.role = .eatingTable)
      (hr : HekerRequirementDeriv sc.diners)
      (hh : sc.heker = .unusualDrinkingVesselUsed)
      (hv : vessRule.isValid = true) :
      Siman88Deriv sc (.notApplicable .basarBeChalav Seif02.anchorDrinkingVesselHeker.toCitation)
  | heker_invalid_drinking_vessel_bach
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hnsh : Seif02.hasSharedConsumable sc.shared = false)
      (hrole : sc.role = .eatingTable)
      (hr : HekerRequirementDeriv sc.diners)
      (hh : sc.heker = .unusualDrinkingVesselUsed)
      (hv : vessRule.isValid = false) :
      Siman88Deriv sc (.applies .basarBeChalav .derabanan Seif02.anchorDrinkingVesselNotHeker.toCitation)
  | heker_invalid_bread_eaten
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hnsh : Seif02.hasSharedConsumable sc.shared = false)
      (hrole : sc.role = .eatingTable)
      (hr : HekerRequirementDeriv sc.diners)
      (hh : sc.heker = .breadBeingEaten) :
      Siman88Deriv sc (.applies .basarBeChalav .derabanan Seif02.anchorBreadEatenNotHeker.toCitation)
  | heker_invalid_usual_object
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hnsh : Seif02.hasSharedConsumable sc.shared = false)
      (hrole : sc.role = .eatingTable)
      (hr : HekerRequirementDeriv sc.diners)
      (hh : sc.heker = .objectNormallyThere) :
      Siman88Deriv sc (.applies .basarBeChalav .derabanan Seif02.anchorUsualObjectNotHeker.toCitation)
  | heker_missing_acquainted
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hnsh : Seif02.hasSharedConsumable sc.shared = false)
      (hrole : sc.role = .eatingTable)
      (hd : sc.diners = .twoAcquainted)
      (hh : sc.heker = .none) :
      Siman88Deriv sc (.applies .basarBeChalav .derabanan Seif02.anchorNoHeker.toCitation)
  | heker_missing_strict_non_siblings_sa
      (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
      (hnsh : Seif02.hasSharedConsumable sc.shared = false)
      (hrole : sc.role = .eatingTable)
      (hd : sc.diners = .twoAcquaintedStrictNonSiblings)
      (hshita : strictRule.requiresHeker = true)
      (hh : sc.heker = .none) :
      Siman88Deriv sc (.applies .basarBeChalav .derabanan Seif02.anchorStrictNonSiblingsSA.toCitation)

def Siman88Deriv.findings
    [SingleDinerHekerHelpsRule]
    [StrictNonSiblingsRequireHekerRule] [UnusualDrinkingVesselValidHekerRule]
    {sc : TableScenario} {v : ScopedVerdict} :
    Siman88Deriv sc v → List IssurFinding
  | .no_conflict _                                          => []
  | .shared_consumable_forbidden _ _                        => [⟨.basarBeChalav, .derabanan, Seif02.anchorSharedConsumable⟩]
  | .prep_table_permitted _ _ _                             => []
  | .single_diner_no_valid_heker _ _ _ _ _                  => [⟨.basarBeChalav, .derabanan, Seif01.anchorSingleDiner⟩]
  | .single_diner_heker_strict_forbidden _ _ _ _ _ _        => [⟨.basarBeChalav, .derabanan, Seif02.anchorSingleDinerHekerStrict⟩]
  | .single_diner_heker_chochmas_adam_standard _ _ _ _ _ _  => []
  | .single_diner_heker_chochmas_adam_vessel_rema _ _ _ _ _ _ _ => []
  | .single_diner_heker_chochmas_adam_vessel_bach _ _ _ _ _ _ _ => [⟨.basarBeChalav, .derabanan, Seif02.anchorDrinkingVesselNotHeker⟩]
  | .strangers_permitted _ _ _ _                            => []
  | .strict_non_siblings_maharshal_permitted _ _ _ _ _      => []
  | .heker_valid_standard _ _ _ _ _                         => []
  | .heker_valid_drinking_vessel_rema _ _ _ _ _ _           => []
  | .heker_invalid_drinking_vessel_bach _ _ _ _ _ _         => [⟨.basarBeChalav, .derabanan, Seif02.anchorDrinkingVesselNotHeker⟩]
  | .heker_invalid_bread_eaten _ _ _ _ _                    => [⟨.basarBeChalav, .derabanan, Seif02.anchorBreadEatenNotHeker⟩]
  | .heker_invalid_usual_object _ _ _ _ _                   => [⟨.basarBeChalav, .derabanan, Seif02.anchorUsualObjectNotHeker⟩]
  | .heker_missing_acquainted _ _ _ _ _                     => [⟨.basarBeChalav, .derabanan, Seif02.anchorNoHeker⟩]
  | .heker_missing_strict_non_siblings_sa _ _ _ _ _ _       => [⟨.basarBeChalav, .derabanan, Seif02.anchorStrictNonSiblingsSA⟩]

def Siman88Deriv.toDerivationNode
    [SingleDinerHekerHelpsRule]
    [StrictNonSiblingsRequireHekerRule] [UnusualDrinkingVesselValidHekerRule]
    {sc : TableScenario} {v : ScopedVerdict} :
    Siman88Deriv sc v → DerivationNode
  | .no_conflict _ =>
    .node "YD88.1.no_conflict"
      "No simultaneous meat (livestock/chayah/of) and dairy on table -> table decree not applicable"
      Seif01.anchorNoConflict [("meat", sc.meat.pretty), ("dairy", sc.dairy.pretty)] [] []
  | .shared_consumable_forbidden _ _ =>
    .node "YD88.2.shared_consumable_forbidden"
      "Rema & Shach (s.k. 8) YD 88:2: Sharing cup, bread, or salt between meat and dairy diners -> ASSUR (D'Rabbanan) even on separate tables / strangers"
      Seif02.anchorSharedConsumable [("shared", sc.shared.pretty), ("role", sc.role.pretty), ("diners", sc.diners.pretty)] [] []
  | .prep_table_permitted _ _ _ =>
    .node "YD88.1.prep_table_permitted"
      "SA YD 88:1: Prep/staging table (shulchan she'soder alav ha'tavshil) permits meat and dairy side by side"
      Seif01.anchorPrepTable [("role", sc.role.pretty)] [] []
  | .single_diner_no_valid_heker _ _ _ _ _ =>
    .node "YD88.1.single_diner_no_valid_heker"
      "SA YD 88:1, Ba'er Heitev (88:2 s.k. 1) & Chochmas Adam (40:11): Single diner without a valid Heker -> ASSUR (D'Rabbanan) L'Kuli Alma"
      Seif01.anchorSingleDiner [("diners", sc.diners.pretty), ("heker", sc.heker.pretty)] [] []
  | .single_diner_heker_strict_forbidden _ _ _ _ _ _ =>
    .node "YD88.1.single_diner_heker_strict"
      "Ba'er Heitev (88:2 s.k. 1), Aruch HaShulchan (88:8), Hafla'ah, Sfas Emes, Darchei Teshuvah & Kaf HaChaim: Heker does NOT help a lone diner -> ASSUR (D'Rabbanan)"
      Seif02.anchorSingleDinerHekerStrict [("diners", sc.diners.pretty), ("heker", sc.heker.pretty)]
      [⟨disputeSingleDinerHeker, false⟩] []
  | .single_diner_heker_chochmas_adam_standard _ _ _ _ _ _ =>
    .node "YD88.1.single_diner_heker_chochmas_adam"
      "Chochmas Adam (Klal 40:11): Valid Table Heker permits even a single diner eating alone"
      Seif02.anchorSingleDinerHekerChochmasAdam [("diners", sc.diners.pretty), ("heker", sc.heker.pretty)]
      [⟨disputeSingleDinerHeker, true⟩] []
  | .single_diner_heker_chochmas_adam_vessel_rema _ _ _ _ _ _ _ =>
    .node "YD88.1.single_diner_heker_chochmas_adam_vessel"
      "Chochmas Adam (Klal 40:11) + Rema/Shach (YD 88:2 s.k. 6): Unusual drinking vessel is a valid Heker permitting a single diner"
      Seif02.anchorSingleDinerHekerChochmasAdam [("diners", sc.diners.pretty), ("heker", sc.heker.pretty)]
      [⟨disputeSingleDinerHeker, true⟩, ⟨disputeUnusualDrinkingVesselHeker, true⟩] []
  | .single_diner_heker_chochmas_adam_vessel_bach _ _ _ _ _ _ _ =>
    .node "YD88.1.single_diner_heker_vessel_bach"
      "Chochmas Adam (40:11) allows Heker for a lone diner, but Bach (YD 88:2 s.k. 6) invalidates a used drinking vessel -> ASSUR (D'Rabbanan)"
      Seif02.anchorDrinkingVesselNotHeker [("diners", sc.diners.pretty), ("heker", sc.heker.pretty)]
      [⟨disputeSingleDinerHeker, true⟩, ⟨disputeUnusualDrinkingVesselHeker, false⟩] []
  | .strangers_permitted _ _ _ _ =>
    .node "YD88.2.strangers_permitted"
      "SA YD 88:2: Two strangers (achsanai'im) without shared consumables may eat at the same table without a Heker"
      Seif02.anchorStrangers [("diners", sc.diners.pretty), ("heker", sc.heker.pretty)] [] []
  | .strict_non_siblings_maharshal_permitted _ _ _ _ _ =>
    .node "YD88.2.strict_non_siblings_maharshal"
      "Maharshal (Shach YD 88:2 s.k. 4): Acquainted non-siblings strict with each other (makpidin) permitted without Heker"
      Seif02.anchorStrictNonSiblingsMaharshal [("diners", sc.diners.pretty), ("heker", sc.heker.pretty)]
      [⟨disputeStrictNonSiblingsRequireHeker, false⟩] []
  | .heker_valid_standard _ _ _ hr _ =>
    .node "YD88.2.heker_valid_standard"
      "SA & Rema YD 88:2: Valid Table Heker permits acquainted diners to eat meat and dairy on the same table"
      Seif02.anchorHekerValid [("diners", sc.diners.pretty), ("heker", sc.heker.pretty)]
      hr.disputesUsed [hr.toDerivationNode]
  | .heker_valid_drinking_vessel_rema _ _ _ hr _ _ =>
    .node "YD88.2.heker_valid_drinking_vessel_rema"
      "Rema, Beis Yosef & Shach (s.k. 6) YD 88:2: Unusual drinking vessel not normally on table is a valid Heker even while drunk from"
      Seif02.anchorDrinkingVesselHeker [("diners", sc.diners.pretty), ("heker", sc.heker.pretty)]
      (hr.disputesUsed ++ [⟨disputeUnusualDrinkingVesselHeker, true⟩]) [hr.toDerivationNode]
  | .heker_invalid_drinking_vessel_bach _ _ _ hr _ _ =>
    .node "YD88.2.heker_invalid_drinking_vessel_bach"
      "Bach (Shach YD 88:2 s.k. 6): Drinking vessel used during the meal is NOT a valid Heker -> ASSUR (D'Rabbanan)"
      Seif02.anchorDrinkingVesselNotHeker [("diners", sc.diners.pretty), ("heker", sc.heker.pretty)]
      (hr.disputesUsed ++ [⟨disputeUnusualDrinkingVesselHeker, false⟩]) [hr.toDerivationNode]
  | .heker_invalid_bread_eaten _ _ _ hr _ =>
    .node "YD88.2.heker_invalid_bread_eaten"
      "Rema YD 88:2: Bread being eaten from during the meal is NOT a valid Heker -> ASSUR (D'Rabbanan)"
      Seif02.anchorBreadEatenNotHeker [("diners", sc.diners.pretty), ("heker", sc.heker.pretty)]
      hr.disputesUsed [hr.toDerivationNode]
  | .heker_invalid_usual_object _ _ _ hr _ =>
    .node "YD88.2.heker_invalid_usual_object"
      "Shach (s.k. 7) & Taz YD 88:2: Object normally kept on the table is NOT a valid Heker -> ASSUR (D'Rabbanan)"
      Seif02.anchorUsualObjectNotHeker [("diners", sc.diners.pretty), ("heker", sc.heker.pretty)]
      hr.disputesUsed [hr.toDerivationNode]
  | .heker_missing_acquainted _ _ _ _ _ =>
    .node "YD88.2.heker_missing_acquainted"
      "SA YD 88:2: Two acquainted diners on the same eating table without a Heker -> ASSUR (D'Rabbanan)"
      Seif02.anchorNoHeker [("diners", sc.diners.pretty), ("heker", sc.heker.pretty)] [] []
  | .heker_missing_strict_non_siblings_sa _ _ _ _ _ _ =>
    .node "YD88.2.heker_missing_strict_non_siblings_sa"
      "SA YD 88:2, Shach (s.k. 4) & Taz: Acquainted non-siblings strict with each other (makpidin) without a Heker -> ASSUR (D'Rabbanan)"
      Seif02.anchorStrictNonSiblingsSA [("diners", sc.diners.pretty), ("heker", sc.heker.pretty)]
      [⟨disputeStrictNonSiblingsRequireHeker, true⟩] []

/-- Helper deriving the *Heker* evaluation once `HekerRequirementDeriv sc.diners` is established
(Rule A exhaustive over `TableHeker`, zero wildcards). -/
private def deriveHekerCheck
    [SingleDinerHekerHelpsRule]
    [strictRule : StrictNonSiblingsRequireHekerRule]
    [vessRule : UnusualDrinkingVesselValidHekerRule]
    (sc : TableScenario)
    (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
    (hnsh : Seif02.hasSharedConsumable sc.shared = false)
    (hrole : sc.role = .eatingTable)
    (hr : HekerRequirementDeriv sc.diners) :
    Σ v : ScopedVerdict, Siman88Deriv sc v :=
  match hh : sc.heker with
  | .separateTablecloths    => ⟨_, .heker_valid_standard hconf hnsh hrole hr (Or.inl hh)⟩
  | .dedicatedUnusedBread   => ⟨_, .heker_valid_standard hconf hnsh hrole hr (Or.inr (Or.inl hh))⟩
  | .objectNotNormallyThere => ⟨_, .heker_valid_standard hconf hnsh hrole hr (Or.inr (Or.inr hh))⟩
  | .breadBeingEaten        => ⟨_, .heker_invalid_bread_eaten hconf hnsh hrole hr hh⟩
  | .objectNormallyThere    => ⟨_, .heker_invalid_usual_object hconf hnsh hrole hr hh⟩
  | .unusualDrinkingVesselUsed =>
    match hv : vessRule.isValid with
    | true  => ⟨_, .heker_valid_drinking_vessel_rema hconf hnsh hrole hr hh hv⟩
    | false => ⟨_, .heker_invalid_drinking_vessel_bach hconf hnsh hrole hr hh hv⟩
  | .none =>
    match hr with
    | .acquainted hd => ⟨_, .heker_missing_acquainted hconf hnsh hrole hd hh⟩
    | .strict_non_siblings_sa hd hshita =>
      ⟨_, .heker_missing_strict_non_siblings_sa hconf hnsh hrole hd hshita hh⟩

/-- Exhaustive constructive deriver for SA & Rema YD 88:1–2 (Rule A exhaustive, zero wildcards). -/
def deriveSiman88
    [singleRule : SingleDinerHekerHelpsRule]
    [strictRule : StrictNonSiblingsRequireHekerRule]
    [vessRule : UnusualDrinkingVesselValidHekerRule]
    (sc : TableScenario) : Σ v : ScopedVerdict, Siman88Deriv sc v :=
  match hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy with
  | false => ⟨_, .no_conflict hconf⟩
  | true =>
    match hsh : Seif02.hasSharedConsumable sc.shared with
    | true => ⟨_, .shared_consumable_forbidden hconf hsh⟩
    | false =>
      match hrole : sc.role with
      | .prepOrStagingTable => ⟨_, .prep_table_permitted hconf hsh hrole⟩
      | .eatingTable =>
        match hd : sc.diners with
        | .singleDiner =>
          match hcand : Seif02.hasCandidateHeker sc.heker with
          | false => ⟨_, .single_diner_no_valid_heker hconf hsh hrole hd hcand⟩
          | true =>
            match hsingle : singleRule.hekerHelps with
            | false => ⟨_, .single_diner_heker_strict_forbidden hconf hsh hrole hd hcand hsingle⟩
            | true =>
              match hh : sc.heker with
              | .separateTablecloths =>
                ⟨_, .single_diner_heker_chochmas_adam_standard hconf hsh hrole hd hsingle (Or.inl hh)⟩
              | .dedicatedUnusedBread =>
                ⟨_, .single_diner_heker_chochmas_adam_standard hconf hsh hrole hd hsingle (Or.inr (Or.inl hh))⟩
              | .objectNotNormallyThere =>
                ⟨_, .single_diner_heker_chochmas_adam_standard hconf hsh hrole hd hsingle (Or.inr (Or.inr hh))⟩
              | .unusualDrinkingVesselUsed =>
                match hv : vessRule.isValid with
                | true  => ⟨_, .single_diner_heker_chochmas_adam_vessel_rema hconf hsh hrole hd hsingle hh hv⟩
                | false => ⟨_, .single_diner_heker_chochmas_adam_vessel_bach hconf hsh hrole hd hsingle hh hv⟩
              | .none => by simp [Seif02.hasCandidateHeker, hh] at hcand
              | .breadBeingEaten => by simp [Seif02.hasCandidateHeker, hh] at hcand
              | .objectNormallyThere => by simp [Seif02.hasCandidateHeker, hh] at hcand
        | .twoStrangers => ⟨_, .strangers_permitted hconf hsh hrole hd⟩
        | .twoAcquainted =>
          deriveHekerCheck sc hconf hsh hrole (.acquainted hd)
        | .twoAcquaintedStrictNonSiblings =>
          match hreq : strictRule.requiresHeker with
          | false => ⟨_, .strict_non_siblings_maharshal_permitted hconf hsh hrole hd hreq⟩
          | true  => deriveHekerCheck sc hconf hsh hrole (.strict_non_siblings_sa hd hreq)

/-! ## 2. Trace-Guided `DisputeTree` Evaluators & 4-Part `PsakReceipt` Entrypoint -/

/-- Package a `Siman88Deriv` into a proof-carrying `CertifiedStep`. -/
def mkSiman88CertifiedStep
    [SingleDinerHekerHelpsRule]
    [StrictNonSiblingsRequireHekerRule] [UnusualDrinkingVesselValidHekerRule]
    {sc : TableScenario} {v : ScopedVerdict}
    (d : Siman88Deriv sc v) : CertifiedStep :=
  { verdict := v, findings := d.findings, derivation := d.toDerivationNode }

/-- Trace-guided `DisputeTree CertifiedStep` for SA & Rema YD 88:1–2.
Queries ONLY the dispute axes actually reached by control flow (0 branches on settled paths;
single diner without a candidate Heker never consults `disputeSingleDinerHeker`; strict poskim
never consult Bach vs. Rema for a lone diner; Maharshal's lenient branch does not consult
`disputeUnusualDrinkingVesselHeker`; *M'Mah Nafshach* paths collapse automatically in `simplifyCertified`). -/
def deriveSiman88StepTree (sc : TableScenario) : DisputeTree CertifiedStep :=
  if !Seif01.hasMeatDairyConflict sc.meat sc.dairy then
    letI : SingleDinerHekerHelpsRule := ⟨false⟩
    letI : StrictNonSiblingsRequireHekerRule := ⟨true⟩
    letI : UnusualDrinkingVesselValidHekerRule := ⟨true⟩
    .leaf (mkSiman88CertifiedStep (deriveSiman88 sc).2)
  else if Seif02.hasSharedConsumable sc.shared then
    letI : SingleDinerHekerHelpsRule := ⟨false⟩
    letI : StrictNonSiblingsRequireHekerRule := ⟨true⟩
    letI : UnusualDrinkingVesselValidHekerRule := ⟨true⟩
    .leaf (mkSiman88CertifiedStep (deriveSiman88 sc).2)
  else
    match sc.role with
    | .prepOrStagingTable =>
      letI : SingleDinerHekerHelpsRule := ⟨false⟩
      letI : StrictNonSiblingsRequireHekerRule := ⟨true⟩
      letI : UnusualDrinkingVesselValidHekerRule := ⟨true⟩
      .leaf (mkSiman88CertifiedStep (deriveSiman88 sc).2)
    | .eatingTable =>
      match sc.diners with
      | .singleDiner =>
        if !Seif02.hasCandidateHeker sc.heker then
          letI : SingleDinerHekerHelpsRule := ⟨false⟩
          letI : StrictNonSiblingsRequireHekerRule := ⟨true⟩
          letI : UnusualDrinkingVesselValidHekerRule := ⟨true⟩
          .leaf (mkSiman88CertifiedStep (deriveSiman88 sc).2)
        else do
          let singleOk ← DisputeTree.ask disputeSingleDinerHeker
          if !singleOk then
            letI : SingleDinerHekerHelpsRule := ⟨false⟩
            letI : StrictNonSiblingsRequireHekerRule := ⟨true⟩
            letI : UnusualDrinkingVesselValidHekerRule := ⟨true⟩
            pure (mkSiman88CertifiedStep (deriveSiman88 sc).2)
          else
            match sc.heker with
            | .unusualDrinkingVesselUsed => do
              let vessOk ← DisputeTree.ask disputeUnusualDrinkingVesselHeker
              letI : SingleDinerHekerHelpsRule := ⟨true⟩
              letI : StrictNonSiblingsRequireHekerRule := ⟨true⟩
              letI : UnusualDrinkingVesselValidHekerRule := ⟨vessOk⟩
              pure (mkSiman88CertifiedStep (deriveSiman88 sc).2)
            | .none | .separateTablecloths | .dedicatedUnusedBread
            | .breadBeingEaten | .objectNotNormallyThere | .objectNormallyThere =>
              letI : SingleDinerHekerHelpsRule := ⟨true⟩
              letI : StrictNonSiblingsRequireHekerRule := ⟨true⟩
              letI : UnusualDrinkingVesselValidHekerRule := ⟨true⟩
              pure (mkSiman88CertifiedStep (deriveSiman88 sc).2)
      | .twoStrangers =>
        letI : SingleDinerHekerHelpsRule := ⟨false⟩
        letI : StrictNonSiblingsRequireHekerRule := ⟨true⟩
        letI : UnusualDrinkingVesselValidHekerRule := ⟨true⟩
        .leaf (mkSiman88CertifiedStep (deriveSiman88 sc).2)
      | .twoAcquainted =>
        match sc.heker with
        | .unusualDrinkingVesselUsed => do
          let vessOk ← DisputeTree.ask disputeUnusualDrinkingVesselHeker
          letI : SingleDinerHekerHelpsRule := ⟨false⟩
          letI : StrictNonSiblingsRequireHekerRule := ⟨true⟩
          letI : UnusualDrinkingVesselValidHekerRule := ⟨vessOk⟩
          pure (mkSiman88CertifiedStep (deriveSiman88 sc).2)
        | .none | .separateTablecloths | .dedicatedUnusedBread
        | .breadBeingEaten | .objectNotNormallyThere | .objectNormallyThere =>
          letI : SingleDinerHekerHelpsRule := ⟨false⟩
          letI : StrictNonSiblingsRequireHekerRule := ⟨true⟩
          letI : UnusualDrinkingVesselValidHekerRule := ⟨true⟩
          .leaf (mkSiman88CertifiedStep (deriveSiman88 sc).2)
      | .twoAcquaintedStrictNonSiblings => do
        let reqHeker ← DisputeTree.ask disputeStrictNonSiblingsRequireHeker
        if !reqHeker then
          letI : SingleDinerHekerHelpsRule := ⟨false⟩
          letI : StrictNonSiblingsRequireHekerRule := ⟨false⟩
          letI : UnusualDrinkingVesselValidHekerRule := ⟨true⟩
          pure (mkSiman88CertifiedStep (deriveSiman88 sc).2)
        else
          match sc.heker with
          | .unusualDrinkingVesselUsed => do
            let vessOk ← DisputeTree.ask disputeUnusualDrinkingVesselHeker
            letI : SingleDinerHekerHelpsRule := ⟨false⟩
            letI : StrictNonSiblingsRequireHekerRule := ⟨true⟩
            letI : UnusualDrinkingVesselValidHekerRule := ⟨vessOk⟩
            pure (mkSiman88CertifiedStep (deriveSiman88 sc).2)
          | .none | .separateTablecloths | .dedicatedUnusedBread
          | .breadBeingEaten | .objectNotNormallyThere | .objectNormallyThere =>
            letI : SingleDinerHekerHelpsRule := ⟨false⟩
            letI : StrictNonSiblingsRequireHekerRule := ⟨true⟩
            letI : UnusualDrinkingVesselValidHekerRule := ⟨true⟩
            pure (mkSiman88CertifiedStep (deriveSiman88 sc).2)

/-- Trace-guided `DisputeTree ScopedVerdict` projection for Siman 88. -/
def evalSiman88VerdictTree (sc : TableScenario) : DisputeTree ScopedVerdict :=
  (deriveSiman88StepTree sc).map (·.verdict)

/-- Uniform dispute-driven `HalachicResolution` for SA & Rema YD 88:1–2. -/
def evalSiman88Resolution (sc : TableScenario) : HalachicResolution :=
  (combineVerdictTrees [evalSiman88VerdictTree sc]).toResolution

/-- **4-Part `PsakReceipt` Entrypoint (Table Separation & *Heker*, SA & Rema YD 88:1–2).** -/
def evalSiman88Receipt (title : String) (sc : TableScenario) : PsakReceipt :=
  composeCompoundReceipt
    title
    sc.toScenarioFacts
    [deriveSiman88StepTree sc]
    siman88CheckedDomains
    siman88UncheckedDomains
    siman88AssumedMetzius

/-! ## 3. Rule B Kernel-Checked Theorems (Safety, Monotonicity, Tier Ceiling, Soundness & Regressions) -/

/-- **Class 1 (Adversarial Safety Invariant — Shared Consumables, Rema & Shach YD 88:2 s.k. 8):**
Sharing a drinking cup, bread loaf, or salt dish whenever meat and dairy are present is ALWAYS
`ASSUR (D'Rabbanan)` across ALL `TableRole`, `DinerSetup`, `TableHeker`, and *shitos*—even on
separate/prep tables and even for two strangers! -/
theorem shared_consumable_always_assur_kuli_alma
    [SingleDinerHekerHelpsRule]
    [StrictNonSiblingsRequireHekerRule]
    [UnusualDrinkingVesselValidHekerRule]
    (sc : TableScenario)
    (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
    (hsh : Seif02.hasSharedConsumable sc.shared = true) :
    (evalSiman88Verdict sc).floorRuling = .assur .derabanan := by
  simp [evalSiman88Verdict, evalTableOutcome, hconf, hsh, ScopedVerdict.floorRuling]

/-- **Class 1 (Adversarial Safety Invariant — Single Diner Without Valid Heker, *L'Kuli Alma*):**
A single diner with both meat and dairy on an eating table WITHOUT a valid candidate *Heker*
(`.none`, `.breadBeingEaten`, `.objectNormallyThere`) is ALWAYS `ASSUR (D'Rabbanan)` across
EVERY *shita* (including Chochmas Adam 40:11!). -/
theorem single_diner_without_valid_heker_always_assur_kuli_alma
    [SingleDinerHekerHelpsRule]
    [StrictNonSiblingsRequireHekerRule]
    [UnusualDrinkingVesselValidHekerRule]
    (mp : TableMeatPresence) (dp : TableDairyPresence)
    (heker : TableHeker) (shared : SharedConsumables)
    (hconf : Seif01.hasMeatDairyConflict mp dp = true)
    (hno : Seif02.hasCandidateHeker heker = false) :
    (evalSiman88Verdict ⟨.eatingTable, mp, dp, .singleDiner, heker, shared⟩).floorRuling =
      .assur .derabanan := by
  cases hsh : Seif02.hasSharedConsumable shared <;>
    simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface,
          hconf, hsh, hno, ScopedVerdict.floorRuling]

/-- **Class 1 (Strict Poskim Invariant — Single Diner Even With Heker, Ba'er Heitev / Aruch HaShulchan):**
Under the strict *shita* (`singleRule.hekerHelps = false`), a single diner with meat and dairy on
an eating table is ALWAYS `ASSUR (D'Rabbanan)` for EVERY `TableHeker` (even separate tablecloths!). -/
theorem single_diner_always_assur_even_with_heker_strict
    [singleRule : SingleDinerHekerHelpsRule]
    [StrictNonSiblingsRequireHekerRule]
    [UnusualDrinkingVesselValidHekerRule]
    (hstrict : singleRule.hekerHelps = false)
    (mp : TableMeatPresence) (dp : TableDairyPresence)
    (heker : TableHeker) (shared : SharedConsumables)
    (hconf : Seif01.hasMeatDairyConflict mp dp = true) :
    (evalSiman88Verdict ⟨.eatingTable, mp, dp, .singleDiner, heker, shared⟩).floorRuling =
      .assur .derabanan := by
  cases hsh : Seif02.hasSharedConsumable shared <;> cases hcand : Seif02.hasCandidateHeker heker <;>
    simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface,
          hconf, hsh, hcand, hstrict, ScopedVerdict.floorRuling]

/-- **Class 2 (Monotonicity / No-Downgrade Invariant — Adding Shared Consumables):**
Adding a shared cup, bread, or salt dish can NEVER weaken `floorRuling.severity`. -/
theorem shared_consumable_never_weakens_ruling
    [SingleDinerHekerHelpsRule]
    [StrictNonSiblingsRequireHekerRule]
    [UnusualDrinkingVesselValidHekerRule]
    (role : TableRole) (mp : TableMeatPresence) (dp : TableDairyPresence)
    (diners : DinerSetup) (heker : TableHeker) (sh1 sh2 : SharedConsumables)
    (hmono : Seif02.hasSharedConsumable sh1 = true → Seif02.hasSharedConsumable sh2 = true) :
    (evalSiman88Verdict ⟨role, mp, dp, diners, heker, sh1⟩).floorRuling.severity ≤
    (evalSiman88Verdict ⟨role, mp, dp, diners, heker, sh2⟩).floorRuling.severity := by
  cases hconf : Seif01.hasMeatDairyConflict mp dp
  · simp [evalSiman88Verdict, evalTableOutcome, hconf]
  · cases h1 : Seif02.hasSharedConsumable sh1
    · cases h2 : Seif02.hasSharedConsumable sh2
      · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, hconf, h1, h2]
      · have hr : (evalSiman88Verdict ⟨role, mp, dp, diners, heker, sh2⟩).floorRuling.severity = 1 := by
          simp [evalSiman88Verdict, evalTableOutcome, hconf, h2, ScopedVerdict.floorRuling, Ruling.severity]
        rw [hr]
        unfold evalSiman88Verdict
        cases evalTableOutcome ⟨role, mp, dp, diners, heker, sh1⟩ <;>
          simp [ScopedVerdict.floorRuling, Ruling.severity]
    · have h2 := hmono h1
      simp [evalSiman88Verdict, evalTableOutcome, hconf, h1, h2]

/-- **Class 2 (Monotonicity / No-Downgrade Invariant — Removing a *Heker*):**
Removing any `TableHeker` (setting `heker := .none`) can NEVER weaken `floorRuling.severity`. -/
theorem removing_heker_never_weakens_ruling
    [singleRule : SingleDinerHekerHelpsRule]
    [strictRule : StrictNonSiblingsRequireHekerRule]
    [vessRule : UnusualDrinkingVesselValidHekerRule]
    (sc : TableScenario) :
    (evalSiman88Verdict sc).floorRuling.severity ≤
    (evalSiman88Verdict { sc with heker := .none }).floorRuling.severity := by
  rcases sc with ⟨role, mp, dp, diners, heker, shared⟩
  rcases singleRule with ⟨sng⟩
  rcases strictRule with ⟨req⟩
  rcases vessRule with ⟨vok⟩
  cases hconf : Seif01.hasMeatDairyConflict mp dp
  · simp [evalSiman88Verdict, evalTableOutcome, hconf]
  · cases hsh : Seif02.hasSharedConsumable shared
    · cases role <;> cases diners <;> cases heker <;> cases sng <;> cases req <;> cases vok <;>
        simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface,
              Seif02.hasCandidateHeker, Seif02.isValidHeker, hconf, hsh,
              ScopedVerdict.floorRuling, Ruling.severity]
    · simp [evalSiman88Verdict, evalTableOutcome, hconf, hsh]

/-- **Class 3 (Tier-Ceiling Invariant — Purely *D'Rabbanan* Decree, Taz YD 88:1):**
Table separation (`evalSiman88Verdict`) NEVER emits `.assur .doraisa` across ALL inputs and *shitos*! -/
theorem siman88_never_doraisa
    [SingleDinerHekerHelpsRule]
    [StrictNonSiblingsRequireHekerRule]
    [UnusualDrinkingVesselValidHekerRule]
    (sc : TableScenario) :
    (evalSiman88Verdict sc).floorRuling ≠ .assur .doraisa := by
  unfold evalSiman88Verdict
  cases evalTableOutcome sc <;> simp [ScopedVerdict.floorRuling]

private theorem deriveHekerCheck_fst
    [SingleDinerHekerHelpsRule]
    [strictRule : StrictNonSiblingsRequireHekerRule]
    [vessRule : UnusualDrinkingVesselValidHekerRule]
    (sc : TableScenario)
    (hconf : Seif01.hasMeatDairyConflict sc.meat sc.dairy = true)
    (hnsh : Seif02.hasSharedConsumable sc.shared = false)
    (hrole : sc.role = .eatingTable)
    (hr : HekerRequirementDeriv sc.diners) :
    (deriveHekerCheck sc hconf hnsh hrole hr).1 = evalSiman88Verdict sc := by
  unfold deriveHekerCheck
  cases hr with
  | acquainted hd =>
    split <;> rename_i hh
    · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, Seif02.isValidHeker, anchorForValidHeker, hconf, hnsh, hrole, hd, hh]
    · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, Seif02.isValidHeker, anchorForValidHeker, hconf, hnsh, hrole, hd, hh]
    · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, Seif02.isValidHeker, anchorForValidHeker, hconf, hnsh, hrole, hd, hh]
    · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, Seif02.isValidHeker, anchorForInvalidHeker, hconf, hnsh, hrole, hd, hh]
    · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, Seif02.isValidHeker, anchorForInvalidHeker, hconf, hnsh, hrole, hd, hh]
    · split <;> rename_i hv <;>
        simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, Seif02.isValidHeker, anchorForValidHeker, anchorForInvalidHeker, hconf, hnsh, hrole, hd, hh, hv]
    · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, Seif02.isValidHeker, anchorForInvalidHeker, hconf, hnsh, hrole, hd, hh]
  | strict_non_siblings_sa hd hreq =>
    split <;> rename_i hh
    · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, Seif02.isValidHeker, anchorForValidHeker, hconf, hnsh, hrole, hd, hreq, hh]
    · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, Seif02.isValidHeker, anchorForValidHeker, hconf, hnsh, hrole, hd, hreq, hh]
    · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, Seif02.isValidHeker, anchorForValidHeker, hconf, hnsh, hrole, hd, hreq, hh]
    · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, Seif02.isValidHeker, anchorForInvalidHeker, hconf, hnsh, hrole, hd, hreq, hh]
    · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, Seif02.isValidHeker, anchorForInvalidHeker, hconf, hnsh, hrole, hd, hreq, hh]
    · split <;> rename_i hv <;>
        simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, Seif02.isValidHeker, anchorForValidHeker, anchorForInvalidHeker, hconf, hnsh, hrole, hd, hreq, hh, hv]
    · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, Seif02.isValidHeker, anchorForInvalidHeker, hconf, hnsh, hrole, hd, hreq, hh]

/-- **Class 4 (Exact Constructive Soundness — Full `ScopedVerdict` Equality):**
`deriveSiman88 sc` produces the EXACT same `ScopedVerdict` (including exact `SourceAnchor` citation!)
as `evalSiman88Verdict sc` universally across all scenarios and *shitos*. -/
theorem deriveSiman88_verdict_eq_eval
    [singleRule : SingleDinerHekerHelpsRule]
    [strictRule : StrictNonSiblingsRequireHekerRule]
    [vessRule : UnusualDrinkingVesselValidHekerRule]
    (sc : TableScenario) :
    (deriveSiman88 sc).1 = evalSiman88Verdict sc := by
  unfold deriveSiman88
  split <;> rename_i hconf
  · simp [evalSiman88Verdict, evalTableOutcome, hconf]
  · split <;> rename_i hsh
    · simp [evalSiman88Verdict, evalTableOutcome, hconf, hsh]
    · split <;> rename_i hrole
      · simp [evalSiman88Verdict, evalTableOutcome, hconf, hsh, hrole]
      · split <;> rename_i hd
        · split <;> rename_i hcand
          · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface,
                  hconf, hsh, hrole, hd, hcand]
          · split <;> rename_i hsingle
            · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface,
                    hconf, hsh, hrole, hd, hcand, hsingle]
            · split <;> rename_i hh
              · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface,
                      Seif02.hasCandidateHeker, Seif02.isValidHeker, hconf, hsh, hrole, hd, hsingle, hh]
              · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface,
                      Seif02.hasCandidateHeker, Seif02.isValidHeker, hconf, hsh, hrole, hd, hsingle, hh]
              · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface,
                      Seif02.hasCandidateHeker, Seif02.isValidHeker, hconf, hsh, hrole, hd, hsingle, hh]
              · split <;> rename_i hv <;>
                  simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface,
                        Seif02.hasCandidateHeker, Seif02.isValidHeker, anchorForInvalidHeker,
                        hconf, hsh, hrole, hd, hsingle, hh, hv]
              · simp [Seif02.hasCandidateHeker, hh] at hcand
              · simp [Seif02.hasCandidateHeker, hh] at hcand
              · simp [Seif02.hasCandidateHeker, hh] at hcand
        · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, hconf, hsh, hrole, hd]
        · exact deriveHekerCheck_fst sc hconf hsh hrole (.acquainted hd)
        · split <;> rename_i hreq
          · simp [evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface,
                  hconf, hsh, hrole, hd, hreq]
          · exact deriveHekerCheck_fst sc hconf hsh hrole (.strict_non_siblings_sa hd hreq)

/-- **Class 4 (Strong Soundness — `floorRuling` AND `isNeedsPosek88`):**
`deriveSiman88` agrees with `evalSiman88Verdict` on BOTH `floorRuling` and `isNeedsPosek88`. -/
theorem deriveSiman88_eq_eval
    [SingleDinerHekerHelpsRule]
    [StrictNonSiblingsRequireHekerRule]
    [UnusualDrinkingVesselValidHekerRule]
    (sc : TableScenario) :
    (deriveSiman88 sc).1.floorRuling = (evalSiman88Verdict sc).floorRuling ∧
    isNeedsPosek88 (deriveSiman88 sc).1 = isNeedsPosek88 (evalSiman88Verdict sc) := by
  rw [deriveSiman88_verdict_eq_eval sc]
  exact ⟨rfl, rfl⟩

/-- **Class 4 (Exact Trace-Equivalence Theorem for `deriveSiman88StepTree`):**
Evaluating `deriveSiman88StepTree sc` under ANY dispute valuation `v : String → Bool` yields
the EXACT same `ScopedVerdict` (hence identical `floorRuling` AND `isNeedsPosek88`) as
`evalSiman88Verdict sc` under those three rules! -/
theorem deriveSiman88StepTree_eval_verdict
    (sc : TableScenario) (v : String → Bool) :
    ((deriveSiman88StepTree sc).eval v).verdict =
      (letI : SingleDinerHekerHelpsRule := ⟨v disputeSingleDinerHeker.id⟩
       letI : StrictNonSiblingsRequireHekerRule := ⟨v disputeStrictNonSiblingsRequireHeker.id⟩
       letI : UnusualDrinkingVesselValidHekerRule := ⟨v disputeUnusualDrinkingVesselHeker.id⟩
       evalSiman88Verdict sc) := by
  rcases sc with ⟨role, mp, dp, diners, heker, shared⟩
  cases hconf : Seif01.hasMeatDairyConflict mp dp
  · simp [deriveSiman88StepTree, mkSiman88CertifiedStep, deriveSiman88_verdict_eq_eval,
          evalSiman88Verdict, evalTableOutcome, hconf]
  · cases hsh : Seif02.hasSharedConsumable shared
    · cases role
      · cases diners
        · cases heker <;> cases hs : v disputeSingleDinerHeker.id <;>
            cases hv : v disputeUnusualDrinkingVesselHeker.id <;>
            simp [deriveSiman88StepTree, mkSiman88CertifiedStep, deriveSiman88_verdict_eq_eval,
                  evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface,
                  Seif02.hasCandidateHeker, Seif02.isValidHeker, anchorForInvalidHeker,
                  Bind.bind, Pure.pure, hconf, hsh, hs, hv]
        · simp [deriveSiman88StepTree, mkSiman88CertifiedStep, deriveSiman88_verdict_eq_eval,
                evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface, hconf, hsh]
        · cases heker <;> cases hv : v disputeUnusualDrinkingVesselHeker.id <;>
            simp [deriveSiman88StepTree, mkSiman88CertifiedStep, deriveSiman88_verdict_eq_eval,
                  evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface,
                  Seif02.isValidHeker, anchorForValidHeker, anchorForInvalidHeker,
                  Bind.bind, Pure.pure, hconf, hsh, hv]
        · cases hr : v disputeStrictNonSiblingsRequireHeker.id <;>
            cases heker <;> cases hv : v disputeUnusualDrinkingVesselHeker.id <;>
            simp [deriveSiman88StepTree, mkSiman88CertifiedStep, deriveSiman88_verdict_eq_eval,
                  evalSiman88Verdict, evalTableOutcome, Seif02.evalTableOnEatingSurface,
                  Seif02.isValidHeker, anchorForValidHeker, anchorForInvalidHeker,
                  Bind.bind, Pure.pure, hconf, hsh, hr, hv]
      · simp [deriveSiman88StepTree, mkSiman88CertifiedStep, deriveSiman88_verdict_eq_eval,
              evalSiman88Verdict, evalTableOutcome, hconf, hsh]
    · simp [deriveSiman88StepTree, mkSiman88CertifiedStep, deriveSiman88_verdict_eq_eval,
            evalSiman88Verdict, evalTableOutcome, hconf, hsh]

/-- **Class 4 (Certified Trace-Equivalence on `floorRuling` & `isNeedsPosek88`):**
Evaluating `deriveSiman88StepTree sc` under ANY valuation `v` agrees identically on BOTH
`floorRuling` and `isNeedsPosek88` with `evalSiman88Verdict sc` under `v`. -/
theorem deriveSiman88StepTree_eval_floorRuling
    (sc : TableScenario) (v : String → Bool) :
    ((deriveSiman88StepTree sc).eval v).verdict.floorRuling =
      (letI : SingleDinerHekerHelpsRule := ⟨v disputeSingleDinerHeker.id⟩
       letI : StrictNonSiblingsRequireHekerRule := ⟨v disputeStrictNonSiblingsRequireHeker.id⟩
       letI : UnusualDrinkingVesselValidHekerRule := ⟨v disputeUnusualDrinkingVesselHeker.id⟩
       (evalSiman88Verdict sc).floorRuling) ∧
    isNeedsPosek88 ((deriveSiman88StepTree sc).eval v).verdict =
      (letI : SingleDinerHekerHelpsRule := ⟨v disputeSingleDinerHeker.id⟩
       letI : StrictNonSiblingsRequireHekerRule := ⟨v disputeStrictNonSiblingsRequireHeker.id⟩
       letI : UnusualDrinkingVesselValidHekerRule := ⟨v disputeUnusualDrinkingVesselHeker.id⟩
       isNeedsPosek88 (evalSiman88Verdict sc)) := by
  rw [deriveSiman88StepTree_eval_verdict sc v]
  exact ⟨rfl, rfl⟩

/-- **Class 4 (Universal *L'Kuli Alma* Outcome Theorem for Siman 88):**
Whenever `evalSiman88Resolution sc` is *L'Kuli Alma*, BOTH `ruling` and `posekBoundaries`
are mathematically guaranteed identical across EVERY `s1, s2 : Shita88`. -/
theorem evalSiman88Resolution_kuliAlma_universal_outcome
    (sc : TableScenario)
    (h_kuli : (evalSiman88Resolution sc).isKuliAlma = true)
    (s1 s2 : Shita88) :
    (letI := s1.singleDinerHeker; letI := s1.strictNonSiblings; letI := s1.unusualDrinkingVessel
     combineVerdicts [evalSiman88Verdict sc]).outcomeKey =
    (letI := s2.singleDinerHeker; letI := s2.strictNonSiblings; letI := s2.unusualDrinkingVessel
     combineVerdicts [evalSiman88Verdict sc]).outcomeKey := by
  have h1 := combineVerdictTrees_eval_outcomeKey s1.toValuation [evalSiman88VerdictTree sc]
  have h2 := combineVerdictTrees_eval_outcomeKey s2.toValuation [evalSiman88VerdictTree sc]
  have hu := DisputeTree.toResolution_kuliAlma_universal_outcome
    (combineVerdictTrees [evalSiman88VerdictTree sc]) h_kuli s1.toValuation s2.toValuation
  simp only [List.map_cons, List.map_nil, evalSiman88VerdictTree, DisputeTree.eval_map,
             deriveSiman88StepTree_eval_verdict] at h1 h2
  have hv1s : s1.toValuation disputeSingleDinerHeker.id = s1.singleDinerHeker.hekerHelps := by
    simp [Shita88.toValuation]
  have hv1a : s1.toValuation disputeStrictNonSiblingsRequireHeker.id = s1.strictNonSiblings.requiresHeker := by
    simp [Shita88.toValuation, disputeSingleDinerHeker, disputeStrictNonSiblingsRequireHeker]
  have hv1b : s1.toValuation disputeUnusualDrinkingVesselHeker.id = s1.unusualDrinkingVessel.isValid := by
    simp [Shita88.toValuation, disputeSingleDinerHeker, disputeStrictNonSiblingsRequireHeker, disputeUnusualDrinkingVesselHeker]
  have hv2s : s2.toValuation disputeSingleDinerHeker.id = s2.singleDinerHeker.hekerHelps := by
    simp [Shita88.toValuation]
  have hv2a : s2.toValuation disputeStrictNonSiblingsRequireHeker.id = s2.strictNonSiblings.requiresHeker := by
    simp [Shita88.toValuation, disputeSingleDinerHeker, disputeStrictNonSiblingsRequireHeker]
  have hv2b : s2.toValuation disputeUnusualDrinkingVesselHeker.id = s2.unusualDrinkingVessel.isValid := by
    simp [Shita88.toValuation, disputeSingleDinerHeker, disputeStrictNonSiblingsRequireHeker, disputeUnusualDrinkingVesselHeker]
  rw [hv1s, hv1a, hv1b] at h1
  rw [hv2s, hv2a, hv2b] at h2
  rw [← h1, ← h2]
  exact hu

/-! ## 4. Concrete *Machlokes*, *Nafkah Minah* & *M'Mah Nafshach* Regression Theorems -/

/-- **SA & Rema YD 88:2 *Nafkah Minah* (Unused Bread vs. Bread Being Eaten):**
For two acquainted diners eating meat and dairy on the same table:
- Dedicated unused bread (`dedicatedUnusedBread`) is `MUTAR [SCOPED]` *L'Kuli Alma*.
- Bread being eaten from (`breadBeingEaten`) is `ASSUR [FLOOR: D'Rabbanan]` *L'Kuli Alma*
  (`REMA.YD.88.2.bread_eaten_not_heker`).
- `diffReceipts` captures the status flip and added finding cleanly. -/
theorem seif_88_2_bread_eaten_vs_unused_nafkah_minah :
    let scUnused : TableScenario :=
      ⟨.eatingTable, .kosherLivestock, .dairy, .twoAcquainted, .dedicatedUnusedBread, {}⟩
    let scEaten : TableScenario := { scUnused with heker := .breadBeingEaten }
    let rUnused := evalSiman88Receipt "YD 88:2 Unused Bread" scUnused
    let rEaten  := evalSiman88Receipt "YD 88:2 Bread Being Eaten" scEaten
    let d := diffReceipts rUnused rEaten
    rUnused.isKuliAlma = true ∧
    (rUnused.positions.map (·.status)) = [.mutarScoped] ∧
    rEaten.isKuliAlma = true ∧
    (rEaten.positions.map (·.status)) = [.assurFloor .derabanan] ∧
    (rEaten.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["REMA.YD.88.2.bread_eaten_not_heker"] ∧
    d.hasChanges = true ∧
    d.statusChanges.isEmpty = false := by
  decide

/-- **Rema/Beis Yosef/Shach (s.k. 6) vs. Bach YD 88:2 *Machlokes* (Unusual Drinking Vessel):**
For two acquainted diners placing an unusual drinking vessel between them and drinking from it:
- Rema/Beis Yosef/Shach (`true`) permits (`MUTAR [SCOPED]`).
- Bach (`false`) forbids (`ASSUR [FLOOR: D'Rabbanan]`, `BACH.YD.88.2.drinking_vessel_not_heker`).
- `evalSiman88Receipt` isolates ONLY `disputeUnusualDrinkingVesselHeker`. -/
theorem seif_88_2_drinking_vessel_rema_vs_bach :
    let sc : TableScenario :=
      ⟨.eatingTable, .kosherLivestock, .dairy, .twoAcquainted, .unusualDrinkingVesselUsed, {}⟩
    let r := evalSiman88Receipt "YD 88:2 Unusual Drinking Vessel" sc
    (letI := ShitaMechaberRemaShach.instSingleDinerHeker
     letI := ShitaMechaberRemaShach.instStrictNonSiblings
     letI := ShitaMechaberRemaShach.instUnusualVessel
     (evalSiman88Verdict sc).floorRuling = .mutar) ∧
    (letI := ShitaBach.instSingleDinerHeker
     letI := ShitaBach.instStrictNonSiblings
     letI := ShitaBach.instUnusualVessel
     (evalSiman88Verdict sc).floorRuling = .assur .derabanan) ∧
    r.isKuliAlma = false ∧
    r.activeDisputes = [disputeUnusualDrinkingVesselHeker] ∧
    (r.positions.map (·.status)) = [.mutarScoped, .assurFloor .derabanan] ∧
    (r.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["BACH.YD.88.2.drinking_vessel_not_heker"] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **SA/Shach (s.k. 4)/Taz vs. Maharshal YD 88:2 *Machlokes* (Strict Non-Siblings *Makpidin*):**
For two acquainted non-siblings who are strict with each other without any *Heker*:
- SA/Shach/Taz (`true`) forbids (`ASSUR [FLOOR: D'Rabbanan]`, `SA.YD.88.2.strict_non_siblings_sa`).
- Maharshal (`false`) permits (`MUTAR [SCOPED]`).
- `evalSiman88Receipt` isolates ONLY `disputeStrictNonSiblingsRequireHeker`. -/
theorem seif_88_2_strict_non_siblings_sa_vs_maharshal :
    let sc : TableScenario :=
      ⟨.eatingTable, .chayahOrOf, .dairy, .twoAcquaintedStrictNonSiblings, .none, {}⟩
    let r := evalSiman88Receipt "YD 88:2 Strict Non-Siblings Without Heker" sc
    (letI := ShitaMechaberRemaShach.instSingleDinerHeker
     letI := ShitaMechaberRemaShach.instStrictNonSiblings
     letI := ShitaMechaberRemaShach.instUnusualVessel
     (evalSiman88Verdict sc).floorRuling = .assur .derabanan) ∧
    (letI := ShitaMaharshal.instSingleDinerHeker
     letI := ShitaMaharshal.instStrictNonSiblings
     letI := ShitaMaharshal.instUnusualVessel
     (evalSiman88Verdict sc).floorRuling = .mutar) ∧
    r.isKuliAlma = false ∧
    r.activeDisputes = [disputeStrictNonSiblingsRequireHeker] ∧
    (r.positions.map (·.status)) = [.assurFloor .derabanan, .mutarScoped] ∧
    (r.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["SA.YD.88.2.strict_non_siblings_sa"] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Chochmas Adam (Klal 40:11) vs. Ba'er Heitev / Aruch HaShulchan *Machlokes* (Single Diner With Heker):**
- Single diner WITHOUT a valid Heker (`none`) is *L'Kuli Alma* `ASSUR [FLOOR: D'Rabbanan]` (`SA.YD.88.1.single_diner`, 0 disputes).
- Single diner WITH separate tablecloths (`separateTablecloths`) splits cleanly on `disputeSingleDinerHeker`:
  Chochmas Adam (`true`) → `MUTAR [SCOPED]`; Ba'er Heitev / Aruch HaShulchan (`false`) → `ASSUR [FLOOR: D'Rabbanan]`. -/
theorem seif_88_1_single_diner_heker_chochmas_adam_vs_strict :
    let scNoHeker : TableScenario :=
      ⟨.eatingTable, .kosherLivestock, .dairy, .singleDiner, .none, {}⟩
    let scHeker : TableScenario :=
      ⟨.eatingTable, .kosherLivestock, .dairy, .singleDiner, .separateTablecloths, {}⟩
    let rNoHeker := evalSiman88Receipt "YD 88:1 Single Diner No Heker" scNoHeker
    let rHeker   := evalSiman88Receipt "YD 88:1 Single Diner Separate Tablecloths" scHeker
    rNoHeker.isKuliAlma = true ∧
    (rNoHeker.positions.map (·.status)) = [.assurFloor .derabanan] ∧
    rHeker.isKuliAlma = false ∧
    rHeker.activeDisputes = [disputeSingleDinerHeker] ∧
    (rHeker.positions.map (·.status)) = [.mutarScoped, .assurFloor .derabanan] ∧
    (rHeker.positions.flatMap (fun p => p.activeFindings.map (fun f => f.anchor.id))) =
      ["BAER_HEITEV.YD.88.1.single_diner_heker_strict"] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ***M'Mah Nafshach* Convergence Regression (Strict Non-Siblings WITH Separate Tablecloths):**
When two strict non-siblings ALSO use separate tablecloths, both SA/Shach (valid *Heker*) and
Maharshal (no *Heker* needed) permit; `simplifyCertified` collapses the tree *L'Kuli Alma* via
`Core.kuli_alma_convergence` while preserving BOTH derivations! -/
theorem seif_88_2_strict_non_siblings_with_tablecloths_mmah_nafshach :
    let sc : TableScenario :=
      ⟨.eatingTable, .kosherLivestock, .dairy, .twoAcquaintedStrictNonSiblings, .separateTablecloths, {}⟩
    let r := evalSiman88Receipt "YD 88:2 Strict Non-Siblings With Separate Tablecloths" sc
    r.isKuliAlma = true ∧
    (r.positions.map (·.status)) = [.mutarScoped] ∧
    "Core.kuli_alma_convergence" ∈
      (r.positions.flatMap (fun p => p.derivations.flatMap DerivationNode.collectRuleIds)) := by
  decide

end HalachaLib.YorehDeah.Siman88
