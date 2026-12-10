import HalachaLib.Spec.YorehDeah.NatBarNat
import HalachaLib.Text.YorehDeah.NatBarNat

/-!
# `HalachaLib.Proofs.YorehDeah.NatBarNat` — Derivations, Soundness Proofs & Receipts (YD 95–96, 103)

All proof machinery, constructive `Type`-valued derivations (`CookInUtensilDeriv`,
`NatBarNatDeriv`), strong soundness theorems (`deriveCookInUtensil_eq_eval`,
`deriveCookAndEat_eq_eval`), safety/monotonicity/tier-ceiling invariants, trace-equivalence
proofs, *L'Kuli Alma* universality proofs, and 4-part `PsakReceipt` entrypoints for
*Nat bar Nat*, *Davar Charif*, and *Eino Ben Yomo* (SA & Rema YD 95–96, 103).

Strictly separated from `HalachaLib.Spec.YorehDeah.NatBarNat` and `HalachaLib.Text.YorehDeah.NatBarNat`
via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.NatBarNat

open HalachaLib

/-! ## 1. Trace Equivalence & Universal *L'Kuli Alma* Soundness -/

/-- **Exact Trace Equivalence Theorem (`NatBarNat`):**
Evaluating `evalEatCookedPareveWithTree` under ANY valuation `v` yields the
exact same `ScopedVerdict` as `evalEatCookedPareveWith` under those two rules. -/
theorem evalEatCookedPareveWithTree_eval
    (pot : Utensil) (isCharif : Bool) (companion : FlavorKind)
    (ctx : RulingContext) (cookedWithCompanion : Bool)
    (v : String → Bool) :
    (evalEatCookedPareveWithTree pot isCharif companion ctx cookedWithCompanion).eval v =
      (letI : NatBarNatLchatchilaRule := ⟨v disputeNatBarNatLchatchila.id⟩
       letI : CharifRejuvenatesEinoBenYomoRule := ⟨v disputeCharifEinoBenYomo.id⟩
       evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion) := by
  rcases pot with ⟨abs, byo, dirty⟩
  cases companion with
  | nonKosherIssur iss =>
    simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
          NatBarNatOutcome.toScopedVerdict]
  | pareve | meat | dairy =>
    cases abs with
    | pareve =>
      simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
            NatBarNatOutcome.toScopedVerdict, cookPareveInUtensil,
            Seif103_5_6.classifyUtensilTransfer]
    | nonKosherIssur iss =>
      cases dirty <;> cases byo <;> cases isCharif <;> cases ctx <;>
        cases h_cr : v disputeCharifEinoBenYomo.id <;>
        simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
              NatBarNatOutcome.toScopedVerdict, cookPareveInUtensil,
              Seif103_5_6.classifyUtensilTransfer, Seif103_5_6.classifyNonPareveTransfer,
              Seif103_5_6.evalLifgamIssurOutcome, Bind.bind, Pure.pure, h_cr]
    | meat | dairy =>
      cases dirty <;> cases byo <;> cases isCharif <;> cases ctx <;>
        cases h_cr : v disputeCharifEinoBenYomo.id <;>
        cases h_nr : v disputeNatBarNatLchatchila.id <;>
        simp [evalEatCookedPareveWithTree, evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
              NatBarNatOutcome.toScopedVerdict, cookPareveInUtensil,
              Seif103_5_6.classifyUtensilTransfer, Seif103_5_6.classifyNonPareveTransfer,
              Seif95_1_2.evalSecondDegreeConflictOutcome,
              FlavorKind.conflictsBasarBeChalav, Bind.bind, Pure.pure, h_cr, h_nr]

/-- **Universal *L'Kuli Alma* Outcome Theorem (`NatBarNat`):**
Whenever `evalNatBarNatResolution` is *L'Kuli Alma*, BOTH `ruling` and
`posekBoundaries` are mathematically guaranteed identical across EVERY
`s1, s2 : ShitaNatBarNat`! -/
theorem evalNatBarNatResolution_kuliAlma_universal_outcome
    (pot : Utensil) (isCharif : Bool) (companion : FlavorKind)
    (ctx : RulingContext) (cookedWithCompanion : Bool)
    (h_kuli : (evalNatBarNatResolution pot isCharif companion ctx cookedWithCompanion).isKuliAlma = true)
    (s1 s2 : ShitaNatBarNat) :
    (letI := s1.natBarNatLchatchila; letI := s1.charifEinoBenYomo
     combineVerdicts [evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion]).outcomeKey =
    (letI := s2.natBarNatLchatchila; letI := s2.charifEinoBenYomo
     combineVerdicts [evalEatCookedPareveWith pot isCharif companion ctx cookedWithCompanion]).outcomeKey := by
  have h1 := combineVerdictTrees_eval_outcomeKey s1.toValuation
    [evalEatCookedPareveWithTree pot isCharif companion ctx cookedWithCompanion]
  have h2 := combineVerdictTrees_eval_outcomeKey s2.toValuation
    [evalEatCookedPareveWithTree pot isCharif companion ctx cookedWithCompanion]
  have hu := DisputeTree.toResolution_kuliAlma_universal_outcome
    (combineVerdictTrees [evalEatCookedPareveWithTree pot isCharif companion ctx cookedWithCompanion])
    h_kuli s1.toValuation s2.toValuation
  simp only [List.map_cons, List.map_nil, evalEatCookedPareveWithTree_eval] at h1 h2
  have hv1a : s1.toValuation disputeNatBarNatLchatchila.id = s1.natBarNatLchatchila.permitsLchatchila := by
    simp [ShitaNatBarNat.toValuation]
  have hv1b : s1.toValuation disputeCharifEinoBenYomo.id = s1.charifEinoBenYomo.rejuvenatesStaleTaste := by
    simp [ShitaNatBarNat.toValuation, disputeNatBarNatLchatchila, disputeCharifEinoBenYomo]
  have hv2a : s2.toValuation disputeNatBarNatLchatchila.id = s2.natBarNatLchatchila.permitsLchatchila := by
    simp [ShitaNatBarNat.toValuation]
  have hv2b : s2.toValuation disputeCharifEinoBenYomo.id = s2.charifEinoBenYomo.rejuvenatesStaleTaste := by
    simp [ShitaNatBarNat.toValuation, disputeNatBarNatLchatchila, disputeCharifEinoBenYomo]
  rw [hv1a, hv1b] at h1
  rw [hv2a, hv2b] at h2
  rw [← h1, ← h2]
  exact hu

/-! ## 2. Proved Universal, Monotonicity, Tier-Ceiling & *Machlokes* Theorems -/

/-- **Adversarial Safety Invariant:** Eating ANY food alongside or cooked with a
non-kosher companion (`companion = .nonKosherIssur iss`) ALWAYS evaluates to
`ASSUR (D'Oraisa)` — regardless of pot cleanliness, `benYomo`, `isCharif`, or *shita*! -/
theorem non_kosher_companion_always_assur
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (isCharif : Bool) (iss : IssurId) (ctx : RulingContext)
    (cookedWithCompanion : Bool) :
    (evalEatCookedPareveWith pot isCharif (.nonKosherIssur iss) ctx cookedWithCompanion).floorRuling =
      .assur .doraisa := by
  rfl

/-- **Tier-Ceiling Invariant (SA YD 87:1):**
When BOTH the pot and the companion are kosher (`pareve | meat | dairy`) and
they are NOT cooked together (`cookedWithCompanion = false`), `evalEatCookedPareveWith`
NEVER returns `.assur .doraisa`! -/
theorem uncooked_meat_dairy_companion_never_doraisa
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (isCharif : Bool) (companion : FlavorKind) (ctx : RulingContext)
    (h_pot_kosher : ∀ iss, pot.absorbed ≠ .nonKosherIssur iss)
    (h_comp_kosher : ∀ iss, companion ≠ .nonKosherIssur iss) :
    (evalEatCookedPareveWith pot isCharif companion ctx false).floorRuling ≠
      .assur .doraisa := by
  rcases pot with ⟨abs, byo, dirty⟩
  cases abs with
  | nonKosherIssur iss => exact False.elim (h_pot_kosher iss rfl)
  | pareve | meat | dairy =>
    cases companion with
    | nonKosherIssur iss => exact False.elim (h_comp_kosher iss rfl)
    | pareve | meat | dairy =>
      cases byo <;> cases dirty <;> cases isCharif <;> cases ctx <;>
        cases h_nr : ‹NatBarNatLchatchilaRule›.permitsLchatchila <;>
        cases h_cr : ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste <;>
        simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
              NatBarNatOutcome.toScopedVerdict, cookPareveInUtensil,
              Seif103_5_6.classifyUtensilTransfer, Seif103_5_6.classifyNonPareveTransfer,
              Seif95_1_2.evalDirectResidueBbcConflictOutcome,
              Seif95_1_2.evalSecondDegreeConflictOutcome,
              Seif96.evalCharifMeatDairyConflictOutcome, FlavorKind.conflictsBasarBeChalav,
              ScopedVerdict.floorRuling, h_nr, h_cr]

/-- **Systemic No-Downgrade Invariant (*Davar Charif*):**
Making a food pungent/sharp (`isCharif := true`) can NEVER weaken the ruling severity. -/
theorem charif_never_weakens_ruling
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (companion : FlavorKind) (ctx : RulingContext) (cooked : Bool) :
    (evalEatCookedPareveWith pot false companion ctx cooked).floorRuling.severity ≤
    (evalEatCookedPareveWith pot true companion ctx cooked).floorRuling.severity := by
  cases companion with
  | nonKosherIssur _ => exact Nat.le_refl _
  | pareve | meat | dairy =>
    rcases pot with ⟨abs, byo, dirty⟩
    cases abs with
    | pareve => exact Nat.le_refl _
    | nonKosherIssur _ =>
      cases dirty
      · cases byo
        · cases ctx <;> cases h_cr : ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste <;>
            simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                  NatBarNatOutcome.toScopedVerdict, cookPareveInUtensil,
                  Seif103_5_6.classifyUtensilTransfer, Seif103_5_6.classifyNonPareveTransfer,
                  Seif103_5_6.evalLifgamIssurOutcome, ScopedVerdict.floorRuling, Ruling.severity, h_cr]
        · simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                NatBarNatOutcome.toScopedVerdict, cookPareveInUtensil,
                Seif103_5_6.classifyUtensilTransfer, Seif103_5_6.classifyNonPareveTransfer,
                ScopedVerdict.floorRuling, Ruling.severity]
      · exact Nat.le_refl _
    | meat | dairy =>
      cases dirty
      · cases byo
        · cases h_cr : ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste <;>
            simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                  NatBarNatOutcome.toScopedVerdict, cookPareveInUtensil,
                  Seif103_5_6.classifyUtensilTransfer, Seif103_5_6.classifyNonPareveTransfer,
                  Seif96.evalCharifMeatDairyConflictOutcome, FlavorKind.conflictsBasarBeChalav,
                  ScopedVerdict.floorRuling, Ruling.severity, h_cr]
        · cases ctx <;> cases cooked <;> cases h_nr : ‹NatBarNatLchatchilaRule›.permitsLchatchila <;>
            simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                  NatBarNatOutcome.toScopedVerdict, cookPareveInUtensil,
                  Seif103_5_6.classifyUtensilTransfer, Seif103_5_6.classifyNonPareveTransfer,
                  Seif95_1_2.evalSecondDegreeConflictOutcome,
                  Seif96.evalCharifMeatDairyConflictOutcome,
                  FlavorKind.conflictsBasarBeChalav, ScopedVerdict.floorRuling, Ruling.severity, h_nr]
      · exact Nat.le_refl _

/-- **Systemic No-Downgrade Invariant (Dirty Pot *B'Ein*):**
Having actual residue in the pot (`hasActualResidueBein := true`) can NEVER weaken
the ruling severity. -/
theorem dirty_pot_never_weakens_ruling
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (abs : FlavorKind) (byo isCharif : Bool) (companion : FlavorKind)
    (ctx : RulingContext) (cooked : Bool) :
    (evalEatCookedPareveWith ⟨abs, byo, false⟩ isCharif companion ctx cooked).floorRuling.severity ≤
    (evalEatCookedPareveWith ⟨abs, byo, true⟩ isCharif companion ctx cooked).floorRuling.severity := by
  cases companion with
  | nonKosherIssur _ => exact Nat.le_refl _
  | pareve | meat | dairy =>
    cases abs with
    | pareve => exact Nat.le_refl _
    | nonKosherIssur _ =>
      cases byo
      · cases isCharif <;> cases ctx <;>
          cases h_cr : ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste <;>
          simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                NatBarNatOutcome.toScopedVerdict, cookPareveInUtensil,
                Seif103_5_6.classifyUtensilTransfer, Seif103_5_6.classifyNonPareveTransfer,
                Seif103_5_6.evalLifgamIssurOutcome, ScopedVerdict.floorRuling, Ruling.severity, h_cr]
      · cases isCharif <;>
          simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
                NatBarNatOutcome.toScopedVerdict, cookPareveInUtensil,
                Seif103_5_6.classifyUtensilTransfer, Seif103_5_6.classifyNonPareveTransfer,
                ScopedVerdict.floorRuling, Ruling.severity]
    | meat | dairy =>
      cases byo <;> cases isCharif <;> cases ctx <;> cases cooked <;>
        cases h_nr : ‹NatBarNatLchatchilaRule›.permitsLchatchila <;>
        cases h_cr : ‹CharifRejuvenatesEinoBenYomoRule›.rejuvenatesStaleTaste <;>
        simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
              NatBarNatOutcome.toScopedVerdict, cookPareveInUtensil,
              Seif103_5_6.classifyUtensilTransfer, Seif103_5_6.classifyNonPareveTransfer,
              Seif95_1_2.evalDirectResidueBbcConflictOutcome,
              Seif95_1_2.evalSecondDegreeConflictOutcome,
              Seif96.evalCharifMeatDairyConflictOutcome, FlavorKind.conflictsBasarBeChalav,
              ScopedVerdict.floorRuling, Ruling.severity, h_nr, h_cr]

/-- **Theorem 1 (*Nat bar Nat d'Issura* is ALWAYS *Assur D'Oraisa L'Kuli Alma*, YD 95:1):**
Cooking ANY pareve food in a clean `benYomo` non-kosher (*treif*) pot produces
forbidden food *D'Oraisa* — regardless of Mechaber vs. Rema, `isCharif`,
`companion`, or `lchatchila`/`bdieved`! -/
theorem nat_bar_nat_dissura_always_assur_kuli_alma
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (iss : IssurId) (dirty isCharif : Bool) (companion : FlavorKind)
    (ctx : RulingContext) (cooked : Bool) :
    (evalEatCookedPareveWith ⟨.nonKosherIssur iss, true, dirty⟩ isCharif companion ctx cooked).floorRuling =
      .assur .doraisa := by
  cases companion <;> cases dirty <;> cases isCharif <;>
    simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
          NatBarNatOutcome.toScopedVerdict, cookPareveInUtensil,
          Seif103_5_6.classifyUtensilTransfer, Seif103_5_6.classifyNonPareveTransfer,
          ScopedVerdict.floorRuling]

/-- **Theorem 2 (*Davar Charif* Breaks *Nat bar Nat* *L'Kuli Alma*, Rema YD 95:2 / YD 96:4):**
Cooking a sharp food (`isCharif = true`, e.g., onions) in a `benYomo` dairy pot
and consuming it with meat is ALWAYS forbidden *L'Kuli Alma* — even under
Mechaber's *Nat bar Nat* rule and even *b'dieved*:
- eaten alongside cold (`cookedWithCompanion = false`) → `ASSUR (D'Rabbanan)` (SA YD 87:1),
- cooked together with meat (`cookedWithCompanion = true`) → `ASSUR (D'Oraisa)`. -/
theorem charif_in_ben_yomo_breaks_nat_bar_nat_kuli_alma
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (dirty : Bool) (ctx : RulingContext) :
    (evalEatCookedPareveWith ⟨.dairy, true, dirty⟩ true .meat ctx false).floorRuling =
      .assur .derabanan ∧
    (evalEatCookedPareveWith ⟨.dairy, true, dirty⟩ true .meat ctx true).floorRuling =
      .assur .doraisa := by
  cases dirty <;>
    simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
          NatBarNatOutcome.toScopedVerdict, cookPareveInUtensil,
          Seif103_5_6.classifyUtensilTransfer, Seif103_5_6.classifyNonPareveTransfer,
          Seif95_1_2.evalDirectResidueBbcConflictOutcome,
          Seif96.evalCharifMeatDairyConflictOutcome,
          FlavorKind.conflictsBasarBeChalav, ScopedVerdict.floorRuling]

/-- **Theorem 3 (*Nat bar Nat d'Heteira B'Dieved* is *Mutar L'Kuli Alma*, YD 95:2):**
Non-charif pareve food cooked in a clean `benYomo` dairy pot and already mixed
with meat (*b'dieved*) is `MUTAR` for EVERY *Posek*! -/
theorem nat_bar_nat_dheteira_bdieved_kuli_alma_mutar
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule] :
    (evalEatCookedPareveWith ⟨.dairy, true, false⟩ false .meat .bdieved).floorRuling = .mutar ∧
    (evalNatBarNatResolution ⟨.dairy, true, false⟩ false .meat .bdieved).isKuliAlma = true := by
  constructor
  · rfl
  · decide

/-- **Theorem 4 (*Nat bar Nat d'Heteira L'Chatchila* — Exact Mechaber vs. Rema Split, YD 95:1–2):**
Eating non-charif pareve food cooked in a clean `benYomo` dairy pot with meat *l'chatchila*:
- Mechaber (`true`) permits (`MUTAR`),
- Rema (`false`) forbids *D'Rabbanan* (`ASSUR`), AND
- `evalNatBarNatResolution` detects ONLY `disputeNatBarNatLchatchila` as active! -/
theorem nat_bar_nat_lchatchila_exact_split :
    (letI : NatBarNatLchatchilaRule := ⟨true⟩
     letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
     (evalEatCookedPareveWith ⟨.dairy, true, false⟩ false .meat .lchatchila).floorRuling = .mutar) ∧
    (letI : NatBarNatLchatchilaRule := ⟨false⟩
     letI : CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     (evalEatCookedPareveWith ⟨.dairy, true, false⟩ false .meat .lchatchila).floorRuling = .assur .derabanan) ∧
    (evalNatBarNatResolution ⟨.dairy, true, false⟩ false .meat .lchatchila).activeDisputes =
      [disputeNatBarNatLchatchila] := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- **Theorem 5 (Clean *Eino Ben Yomo* + Non-Charif = *Nat Lifgam* *L'Kuli Alma*, YD 103:5):**
Cooking non-charif food in ANY clean `einoBenYomo` pot (even a non-kosher pot!)
and eating it with any **kosher** companion (`pareve | meat | dairy`) is `MUTAR`
*b'dieved* *L'Kuli Alma*! -/
theorem clean_eino_ben_yomo_non_charif_bdieved_kuli_alma_mutar
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (absorbed : FlavorKind) (companion : FlavorKind)
    (h_comp_kosher : ∀ iss, companion ≠ .nonKosherIssur iss) :
    (evalEatCookedPareveWith ⟨absorbed, false, false⟩ false companion .bdieved).floorRuling =
      .mutar := by
  cases companion with
  | nonKosherIssur iss => exact False.elim (h_comp_kosher iss rfl)
  | pareve | meat | dairy =>
    cases absorbed <;>
      simp [evalEatCookedPareveWith, evalEatCookedPareveWithOutcome,
            NatBarNatOutcome.toScopedVerdict, cookPareveInUtensil,
            Seif103_5_6.classifyUtensilTransfer, Seif103_5_6.classifyNonPareveTransfer,
            Seif103_5_6.evalLifgamIssurOutcome, FlavorKind.conflictsBasarBeChalav,
            ScopedVerdict.floorRuling]

/-- **Theorem 6 (*Charif* in Clean *Eino Ben Yomo* Dairy Pot — Exact Mechaber vs. Rema Split, YD 96):**
Cooking onions (`isCharif = true`) in a clean `einoBenYomo` dairy pot and eating with meat:
`evalNatBarNatResolution` automatically isolates `disputeCharifEinoBenYomo` as the sole active dispute! -/
theorem charif_eino_ben_yomo_exact_split (ctx : RulingContext) :
    (evalNatBarNatResolution ⟨.dairy, false, false⟩ true .meat ctx).activeDisputes =
      [disputeCharifEinoBenYomo] := by
  cases ctx <;> decide

/-! ## 3. Constructive `Type`-Valued Derivations (`CookInUtensilDeriv`, `NatBarNatDeriv`) & Receipts -/

/-- Fine-grained `ProhibitionSeverity` for an active `IssurId` at `.doraisa`. -/
def doraisaSeverityForIssur : IssurId → ProhibitionSeverity
  | .dam             => .doraisa .kares
  | .basarBeChalav   => .doraisa .lav
  | .maachalosAsuros => .doraisa .lav
  | .marisAyin       => .doraisa .unspecified
  | .custom _        => .doraisa .unspecified

/-! ### 3.1 Step-1 Constructive Utensil Transfer Derivation (`CookInUtensilDeriv`) -/

/-- Constructive `Type`-valued derivation of `cookPareveInUtensil u isCharif`,
recording `disputeCharifEinoBenYomo` in `disputesUsed` ONLY when `isCharif = true`
in a clean *Eino Ben Yomo* non-pareve utensil. -/
inductive CookInUtensilDeriv
    [charifRule : CharifRejuvenatesEinoBenYomoRule]
    (u : Utensil) (isCharif : Bool) : TransferredFlavor → Type where
  | pareve_utensil
      (h : u.absorbed = .pareve) :
      CookInUtensilDeriv u isCharif .none
  | dirty_residue
      (k : FlavorKind) (hk : u.absorbed = k) (hne : k ≠ .pareve)
      (hdirty : u.hasActualResidueBein = true) :
      CookInUtensilDeriv u isCharif (.directResidue k)
  | ben_yomo_charif
      (k : FlavorKind) (hk : u.absorbed = k) (hne : k ≠ .pareve)
      (hclean : u.hasActualResidueBein = false) (hbyo : u.benYomo = true)
      (hch : isCharif = true) :
      CookInUtensilDeriv u isCharif (.fullDegreeFromCharif k)
  | ben_yomo_non_charif
      (k : FlavorKind) (hk : u.absorbed = k) (hne : k ≠ .pareve)
      (hclean : u.hasActualResidueBein = false) (hbyo : u.benYomo = true)
      (hch : isCharif = false) :
      CookInUtensilDeriv u isCharif (.secondDegreeNatBarNat k)
  | eino_ben_yomo_charif_rejuvenated
      (k : FlavorKind) (hk : u.absorbed = k) (hne : k ≠ .pareve)
      (hclean : u.hasActualResidueBein = false) (hbyo : u.benYomo = false)
      (hch : isCharif = true) (hrule : charifRule.rejuvenatesStaleTaste = true) :
      CookInUtensilDeriv u isCharif (.fullDegreeFromCharif k)
  | eino_ben_yomo_charif_lifgam_mechaber
      (k : FlavorKind) (hk : u.absorbed = k) (hne : k ≠ .pareve)
      (hclean : u.hasActualResidueBein = false) (hbyo : u.benYomo = false)
      (hch : isCharif = true) (hrule : charifRule.rejuvenatesStaleTaste = false) :
      CookInUtensilDeriv u isCharif (.lifgamStale k)
  | eino_ben_yomo_non_charif_lifgam
      (k : FlavorKind) (hk : u.absorbed = k) (hne : k ≠ .pareve)
      (hclean : u.hasActualResidueBein = false) (hbyo : u.benYomo = false)
      (hch : isCharif = false) :
      CookInUtensilDeriv u isCharif (.lifgamStale k)

def CookInUtensilDeriv.toDerivationNode
    [CharifRejuvenatesEinoBenYomoRule]
    {u : Utensil} {isCharif : Bool} {f : TransferredFlavor} :
    CookInUtensilDeriv u isCharif f → DerivationNode
  | .pareve_utensil _ =>
    .node "NatBarNat.cook.pareve_utensil"
      "Pareve utensil imparts no meat/dairy/issur flavor -> none"
      anchorYD95_pareve_pot
      [("utensil", u.pretty)] [] []
  | .dirty_residue k _ _ _ =>
    .node "NatBarNat.cook.dirty_residue"
      s!"Dirty utensil with actual residue (b'ein) transfers direct {k.pretty} substance (not Nat bar Nat)"
      anchorYD95_1_transfer_direct_residue
      [("utensil", u.pretty), ("transferredFlavor", (TransferredFlavor.directResidue k).pretty)]
      [] []
  | .ben_yomo_charif k _ _ _ _ _ =>
    .node "NatBarNat.cook.ben_yomo_charif"
      s!"Davar Charif cooked in clean Ben Yomo {k.pretty} utensil breaks Nat bar Nat -> full degree flavor"
      anchorYD96_1_transfer_ben_yomo_charif
      [("utensil", u.pretty), ("isCharif", "true"),
       ("transferredFlavor", (TransferredFlavor.fullDegreeFromCharif k).pretty)]
      [] []
  | .ben_yomo_non_charif k _ _ _ _ _ =>
    .node "NatBarNat.cook.ben_yomo_non_charif"
      s!"Non-charif pareve food cooked in clean Ben Yomo {k.pretty} utensil -> second-degree Nat bar Nat"
      anchorYD95_1_transfer_ben_yomo_nat_bar_nat
      [("utensil", u.pretty), ("isCharif", "false"),
       ("transferredFlavor", (TransferredFlavor.secondDegreeNatBarNat k).pretty)]
      [] []
  | .eino_ben_yomo_charif_rejuvenated k _ _ _ _ _ _ =>
    .node "NatBarNat.cook.eino_ben_yomo_charif_rejuvenated"
      s!"Rema (YD 96 & 103:6): Davar Charif rejuvenates stale Eino Ben Yomo {k.pretty} bliyos back to l'shvach"
      anchorYD103_6_charif_rejuvenation
      [("utensil", u.pretty), ("isCharif", "true"),
       ("transferredFlavor", (TransferredFlavor.fullDegreeFromCharif k).pretty)]
      [⟨disputeCharifEinoBenYomo, true⟩] []
  | .eino_ben_yomo_charif_lifgam_mechaber k _ _ _ _ _ _ =>
    .node "NatBarNat.cook.eino_ben_yomo_charif_lifgam_mechaber"
      s!"Mechaber (SA YD 96 & 103:6): Eino Ben Yomo {k.pretty} utensil remains Nat Lifgam even with Davar Charif"
      anchorYD96_charif_eino_ben_yomo_mechaber
      [("utensil", u.pretty), ("isCharif", "true"),
       ("transferredFlavor", (TransferredFlavor.lifgamStale k).pretty)]
      [⟨disputeCharifEinoBenYomo, false⟩] []
  | .eino_ben_yomo_non_charif_lifgam k _ _ _ _ _ =>
    .node "NatBarNat.cook.eino_ben_yomo_non_charif_lifgam"
      s!"Clean Eino Ben Yomo {k.pretty} utensil with non-charif food imparts stale taste (Nat Lifgam)"
      anchorYD103_5_transfer_eino_ben_yomo_lifgam
      [("utensil", u.pretty), ("isCharif", "false"),
       ("transferredFlavor", (TransferredFlavor.lifgamStale k).pretty)]
      [] []

/-- Helper constructing a `CookInUtensilDeriv` for any non-pareve `FlavorKind`. -/
private def deriveNonPareveCook
    [charifRule : CharifRejuvenatesEinoBenYomoRule]
    (u : Utensil) (isCharif : Bool) (k : FlavorKind)
    (hk : u.absorbed = k) (hne : k ≠ .pareve) :
    Σ f : TransferredFlavor, CookInUtensilDeriv u isCharif f :=
  match hdirty : u.hasActualResidueBein with
  | true => ⟨_, .dirty_residue k hk hne hdirty⟩
  | false =>
    match hbyo : u.benYomo with
    | true =>
      match isCharif with
      | true  => ⟨_, .ben_yomo_charif k hk hne hdirty hbyo rfl⟩
      | false => ⟨_, .ben_yomo_non_charif k hk hne hdirty hbyo rfl⟩
    | false =>
      match isCharif with
      | false => ⟨_, .eino_ben_yomo_non_charif_lifgam k hk hne hdirty hbyo rfl⟩
      | true =>
        match hrule : charifRule.rejuvenatesStaleTaste with
        | true  => ⟨_, .eino_ben_yomo_charif_rejuvenated k hk hne hdirty hbyo rfl hrule⟩
        | false => ⟨_, .eino_ben_yomo_charif_lifgam_mechaber k hk hne hdirty hbyo rfl hrule⟩

/-- Exhaustive constructive deriver for Step 1 (`cookPareveInUtensil`). -/
def deriveCookInUtensil
    [CharifRejuvenatesEinoBenYomoRule]
    (u : Utensil) (isCharif : Bool) :
    Σ f : TransferredFlavor, CookInUtensilDeriv u isCharif f :=
  match hk : u.absorbed with
  | .pareve => ⟨_, .pareve_utensil hk⟩
  | .meat => deriveNonPareveCook u isCharif .meat hk (fun h => nomatch h)
  | .dairy => deriveNonPareveCook u isCharif .dairy hk (fun h => nomatch h)
  | .nonKosherIssur iss => deriveNonPareveCook u isCharif (.nonKosherIssur iss) hk (fun h => nomatch h)

/-- **Exact Soundness Theorem (Step 1 — `CookInUtensilDeriv`):**
`deriveCookInUtensil` produces the EXACT same `TransferredFlavor` as `cookPareveInUtensil`! -/
theorem deriveCookInUtensil_eq_eval
    [charifRule : CharifRejuvenatesEinoBenYomoRule]
    (u : Utensil) (isCharif : Bool) :
    (deriveCookInUtensil u isCharif).1 = cookPareveInUtensil u isCharif := by
  rcases u with ⟨abs, byo, dirty⟩
  rcases charifRule with ⟨rej⟩
  cases abs with
  | pareve => rfl
  | meat | dairy | nonKosherIssur iss =>
    cases dirty <;> cases byo <;> cases isCharif <;> cases rej <;> rfl

/-! ### 3.2 Step-2 Constructive Consumption Derivation (`NatBarNatDeriv`) & Soundness -/

/-- Constructive `Type`-valued derivation for the full 2-step utensil pipeline
(`cookPareveInUtensil` → `evalCookAndEat`), pairing Step 1 (`CookInUtensilDeriv`)
with the exact SA/Rema YD 95–96 / 103 consumption rule. -/
inductive NatBarNatDeriv
    [natRule : NatBarNatLchatchilaRule]
    [charifRule : CharifRejuvenatesEinoBenYomoRule]
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (ctx : RulingContext) (cookedWithCompanion : Bool := false) :
    ScopedVerdict → Type where
  | non_kosher_companion
      (iss : IssurId) (h : eatenWith = .nonKosherIssur iss) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.applies iss .doraisa anchorYD79_1_non_kosher_companion.toCitation)
  | pareve_no_transfer
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (dc : CookInUtensilDeriv u isCharif .none) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation)
  | direct_residue_issur
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (iss : IssurId)
      (dc : CookInUtensilDeriv u isCharif (.directResidue (.nonKosherIssur iss))) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.applies iss .doraisa anchorYD95_1_direct_residue_issur.toCitation)
  | direct_residue_bbc_cooked
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (k : FlavorKind)
      (dc : CookInUtensilDeriv u isCharif (.directResidue k))
      (hconf : k.conflictsBasarBeChalav eatenWith = true)
      (hcook : cookedWithCompanion = true) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.applies .basarBeChalav .doraisa anchorYD95_1_direct_residue_bbc_cooked.toCitation)
  | direct_residue_bbc_cold
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (k : FlavorKind)
      (dc : CookInUtensilDeriv u isCharif (.directResidue k))
      (hconf : k.conflictsBasarBeChalav eatenWith = true)
      (hcold : cookedWithCompanion = false) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.applies .basarBeChalav .derabanan anchorYD95_1_direct_residue_bbc_cold.toCitation)
  | direct_residue_no_conflict
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (k : FlavorKind)
      (dc : CookInUtensilDeriv u isCharif (.directResidue k))
      (hk_kosher : ∀ iss, k ≠ .nonKosherIssur iss)
      (hno_conf : k.conflictsBasarBeChalav eatenWith = false) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation)
  | charif_issur
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (iss : IssurId)
      (dc : CookInUtensilDeriv u isCharif (.fullDegreeFromCharif (.nonKosherIssur iss))) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.applies iss .doraisa anchorYD96_1_4_charif_issur.toCitation)
  | charif_ben_yomo_bbc_cooked
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (k : FlavorKind)
      (dc : CookInUtensilDeriv u isCharif (.fullDegreeFromCharif k))
      (hconf : k.conflictsBasarBeChalav eatenWith = true)
      (hbyo : u.benYomo = true) (hcook : cookedWithCompanion = true) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.applies .basarBeChalav .doraisa anchorYD96_4_charif_ben_yomo_cooked.toCitation)
  | charif_ben_yomo_bbc_cold
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (k : FlavorKind)
      (dc : CookInUtensilDeriv u isCharif (.fullDegreeFromCharif k))
      (hconf : k.conflictsBasarBeChalav eatenWith = true)
      (hbyo : u.benYomo = true) (hcold : cookedWithCompanion = false) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.applies .basarBeChalav .derabanan anchorYD96_4_charif_ben_yomo_cold.toCitation)
  | charif_eino_ben_yomo_bbc
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (k : FlavorKind)
      (dc : CookInUtensilDeriv u isCharif (.fullDegreeFromCharif k))
      (hconf : k.conflictsBasarBeChalav eatenWith = true)
      (hbyo : u.benYomo = false) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.applies .basarBeChalav .derabanan anchorYD96_charif_eino_ben_yomo.toCitation)
  | charif_no_conflict
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (k : FlavorKind)
      (dc : CookInUtensilDeriv u isCharif (.fullDegreeFromCharif k))
      (hk_kosher : ∀ iss, k ≠ .nonKosherIssur iss)
      (hno_conf : k.conflictsBasarBeChalav eatenWith = false) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation)
  | second_degree_dissura
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (iss : IssurId)
      (dc : CookInUtensilDeriv u isCharif (.secondDegreeNatBarNat (.nonKosherIssur iss))) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.applies iss .doraisa anchorYD95_1_dissura.toCitation)
  | second_degree_dheteira_bdieved
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (k : FlavorKind)
      (dc : CookInUtensilDeriv u isCharif (.secondDegreeNatBarNat k))
      (hconf : k.conflictsBasarBeChalav eatenWith = true)
      (hctx : ctx = .bdieved) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.notApplicable .basarBeChalav anchorYD95_2_dheteira_bdieved.toCitation)
  | second_degree_dheteira_mechaber_lchatchila
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (k : FlavorKind)
      (dc : CookInUtensilDeriv u isCharif (.secondDegreeNatBarNat k))
      (hconf : k.conflictsBasarBeChalav eatenWith = true)
      (hctx : ctx = .lchatchila)
      (hrule : natRule.permitsLchatchila = true) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.notApplicable .basarBeChalav anchorYD95_1_2_dheteira_mechaber.toCitation)
  | second_degree_dheteira_rema_lchatchila
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (k : FlavorKind)
      (dc : CookInUtensilDeriv u isCharif (.secondDegreeNatBarNat k))
      (hconf : k.conflictsBasarBeChalav eatenWith = true)
      (hctx : ctx = .lchatchila)
      (hrule : natRule.permitsLchatchila = false) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.applies .basarBeChalav .derabanan anchorYD95_2_dheteira_lchatchila.toCitation)
  | second_degree_no_conflict
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (k : FlavorKind)
      (dc : CookInUtensilDeriv u isCharif (.secondDegreeNatBarNat k))
      (hk_kosher : ∀ iss, k ≠ .nonKosherIssur iss)
      (hno_conf : k.conflictsBasarBeChalav eatenWith = false) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation)
  | lifgam_issur_bdieved
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (iss : IssurId)
      (dc : CookInUtensilDeriv u isCharif (.lifgamStale (.nonKosherIssur iss)))
      (hctx : ctx = .bdieved) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.notApplicable iss anchorYD103_5_eino_ben_yomo_issur_bdieved.toCitation)
  | lifgam_issur_lchatchila
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (iss : IssurId)
      (dc : CookInUtensilDeriv u isCharif (.lifgamStale (.nonKosherIssur iss)))
      (hctx : ctx = .lchatchila) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.applies iss .derabanan anchorYD103_5_eino_ben_yomo_issur_lchatchila.toCitation)
  | lifgam_bbc_permitted
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (k : FlavorKind)
      (dc : CookInUtensilDeriv u isCharif (.lifgamStale k))
      (hconf : k.conflictsBasarBeChalav eatenWith = true) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.notApplicable .basarBeChalav anchorYD103_5_eino_ben_yomo_bbc.toCitation)
  | lifgam_no_conflict
      (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss)
      (k : FlavorKind)
      (dc : CookInUtensilDeriv u isCharif (.lifgamStale k))
      (hk_kosher : ∀ iss, k ≠ .nonKosherIssur iss)
      (hno_conf : k.conflictsBasarBeChalav eatenWith = false) :
      NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion
        (.notApplicable .basarBeChalav anchorYD95_pareve_pot.toCitation)

def NatBarNatDeriv.findings
    [NatBarNatLchatchilaRule] [CharifRejuvenatesEinoBenYomoRule]
    {u : Utensil} {isCharif : Bool} {eatenWith : FlavorStatus}
    {ctx : RulingContext} {cooked : Bool} {v : ScopedVerdict} :
    NatBarNatDeriv u isCharif eatenWith ctx cooked v → List IssurFinding
  | .non_kosher_companion iss _ =>
    [⟨iss, doraisaSeverityForIssur iss, anchorYD79_1_non_kosher_companion⟩]
  | .pareve_no_transfer _ _ => []
  | .direct_residue_issur _ iss _ =>
    [⟨iss, doraisaSeverityForIssur iss, anchorYD95_1_direct_residue_issur⟩]
  | .direct_residue_bbc_cooked _ _ _ _ _ =>
    [⟨.basarBeChalav, .doraisa .lav, anchorYD95_1_direct_residue_bbc_cooked⟩]
  | .direct_residue_bbc_cold _ _ _ _ _ =>
    [⟨.basarBeChalav, .derabanan, anchorYD95_1_direct_residue_bbc_cold⟩]
  | .direct_residue_no_conflict _ _ _ _ _ => []
  | .charif_issur _ iss _ =>
    [⟨iss, doraisaSeverityForIssur iss, anchorYD96_1_4_charif_issur⟩]
  | .charif_ben_yomo_bbc_cooked _ _ _ _ _ _ =>
    [⟨.basarBeChalav, .doraisa .lav, anchorYD96_4_charif_ben_yomo_cooked⟩]
  | .charif_ben_yomo_bbc_cold _ _ _ _ _ _ =>
    [⟨.basarBeChalav, .derabanan, anchorYD96_4_charif_ben_yomo_cold⟩]
  | .charif_eino_ben_yomo_bbc _ _ _ _ _ =>
    [⟨.basarBeChalav, .derabanan, anchorYD96_charif_eino_ben_yomo⟩]
  | .charif_no_conflict _ _ _ _ _ => []
  | .second_degree_dissura _ iss _ =>
    [⟨iss, doraisaSeverityForIssur iss, anchorYD95_1_dissura⟩]
  | .second_degree_dheteira_bdieved _ _ _ _ _ => []
  | .second_degree_dheteira_mechaber_lchatchila _ _ _ _ _ _ => []
  | .second_degree_dheteira_rema_lchatchila _ _ _ _ _ _ =>
    [⟨.basarBeChalav, .derabanan, anchorYD95_2_dheteira_lchatchila⟩]
  | .second_degree_no_conflict _ _ _ _ _ => []
  | .lifgam_issur_bdieved _ _ _ _ => []
  | .lifgam_issur_lchatchila _ iss _ _ =>
    [⟨iss, .derabanan, anchorYD103_5_eino_ben_yomo_issur_lchatchila⟩]
  | .lifgam_bbc_permitted _ _ _ _ => []
  | .lifgam_no_conflict _ _ _ _ _ => []

def NatBarNatDeriv.toDerivationNode
    [NatBarNatLchatchilaRule] [CharifRejuvenatesEinoBenYomoRule]
    {u : Utensil} {isCharif : Bool} {eatenWith : FlavorStatus}
    {ctx : RulingContext} {cooked : Bool} {v : ScopedVerdict} :
    NatBarNatDeriv u isCharif eatenWith ctx cooked v → DerivationNode
  | .non_kosher_companion iss _ =>
    .node "NatBarNat.eat.non_kosher_companion"
      s!"Consuming food alongside/cooked with non-kosher companion ({iss.pretty}) -> ASSUR ({(doraisaSeverityForIssur iss).pretty})"
      anchorYD79_1_non_kosher_companion
      [("companion", eatenWith.pretty)] [] []
  | .pareve_no_transfer _ dc =>
    .node "NatBarNat.eat.pareve_no_transfer"
      "Pareve utensil transferred no conflicting flavor -> Not Applicable"
      anchorYD95_pareve_pot
      [("companion", eatenWith.pretty)] [] [dc.toDerivationNode]
  | .direct_residue_issur _ iss dc =>
    .node "NatBarNat.eat.direct_residue_issur"
      s!"Direct non-kosher residue (b'ein) transferred to food -> ASSUR ({(doraisaSeverityForIssur iss).pretty})"
      anchorYD95_1_direct_residue_issur
      [("utensil", u.pretty), ("companion", eatenWith.pretty)] [] [dc.toDerivationNode]
  | .direct_residue_bbc_cooked _ k dc _ _ =>
    .node "NatBarNat.eat.direct_residue_bbc_cooked"
      s!"Direct {k.pretty} residue (b'ein) cooked with {eatenWith.pretty} -> ASSUR (D'Oraisa — Lav)"
      anchorYD95_1_direct_residue_bbc_cooked
      [("residue", k.pretty), ("companion", eatenWith.pretty), ("cookedWithCompanion", "true")]
      [] [dc.toDerivationNode]
  | .direct_residue_bbc_cold _ k dc _ _ =>
    .node "NatBarNat.eat.direct_residue_bbc_cold"
      s!"Direct {k.pretty} residue (b'ein) eaten cold with {eatenWith.pretty} -> ASSUR (D'Rabbanan)"
      anchorYD95_1_direct_residue_bbc_cold
      [("residue", k.pretty), ("companion", eatenWith.pretty), ("cookedWithCompanion", "false")]
      [] [dc.toDerivationNode]
  | .direct_residue_no_conflict _ k dc _ _ =>
    .node "NatBarNat.eat.direct_residue_no_conflict"
      s!"Direct {k.pretty} residue does not conflict with {eatenWith.pretty} -> Not Applicable"
      anchorYD95_pareve_pot
      [("residue", k.pretty), ("companion", eatenWith.pretty)] [] [dc.toDerivationNode]
  | .charif_issur _ iss dc =>
    .node "NatBarNat.eat.charif_issur"
      s!"Davar Charif absorbed full non-kosher flavor ({iss.pretty}) -> ASSUR ({(doraisaSeverityForIssur iss).pretty})"
      anchorYD96_1_4_charif_issur
      [("utensil", u.pretty), ("isCharif", "true")] [] [dc.toDerivationNode]
  | .charif_ben_yomo_bbc_cooked _ k dc _ _ _ =>
    .node "NatBarNat.eat.charif_ben_yomo_bbc_cooked"
      s!"Davar Charif in Ben Yomo {k.pretty} pot cooked with {eatenWith.pretty} -> ASSUR (D'Oraisa — Lav)"
      anchorYD96_4_charif_ben_yomo_cooked
      [("absorbed", k.pretty), ("companion", eatenWith.pretty), ("cookedWithCompanion", "true")]
      [] [dc.toDerivationNode]
  | .charif_ben_yomo_bbc_cold _ k dc _ _ _ =>
    .node "NatBarNat.eat.charif_ben_yomo_bbc_cold"
      s!"Davar Charif in Ben Yomo {k.pretty} pot eaten cold with {eatenWith.pretty} -> ASSUR (D'Rabbanan)"
      anchorYD96_4_charif_ben_yomo_cold
      [("absorbed", k.pretty), ("companion", eatenWith.pretty), ("cookedWithCompanion", "false")]
      [] [dc.toDerivationNode]
  | .charif_eino_ben_yomo_bbc _ k dc _ _ =>
    .node "NatBarNat.eat.charif_eino_ben_yomo_bbc"
      s!"Rema (YD 96 / 103:6): Davar Charif rejuvenates Eino Ben Yomo {k.pretty} bliyos -> ASSUR (D'Rabbanan) with {eatenWith.pretty}"
      anchorYD96_charif_eino_ben_yomo
      [("absorbed", k.pretty), ("companion", eatenWith.pretty)] [] [dc.toDerivationNode]
  | .charif_no_conflict _ k dc _ _ =>
    .node "NatBarNat.eat.charif_no_conflict"
      s!"Charif-absorbed {k.pretty} flavor does not conflict with {eatenWith.pretty} -> Not Applicable"
      anchorYD95_pareve_pot
      [("absorbed", k.pretty), ("companion", eatenWith.pretty)] [] [dc.toDerivationNode]
  | .second_degree_dissura _ iss dc =>
    .node "NatBarNat.eat.second_degree_dissura"
      s!"Nat bar Nat d'Issura ({iss.pretty} clean Ben Yomo pot) is forbidden D'Oraisa (assuming < 60x)"
      anchorYD95_1_dissura
      [("utensil", u.pretty)] [] [dc.toDerivationNode]
  | .second_degree_dheteira_bdieved _ k dc _ _ =>
    .node "NatBarNat.eat.second_degree_dheteira_bdieved"
      s!"Nat bar Nat d'Heteira ({k.pretty} pot with {eatenWith.pretty}) is permitted b'dieved L'Kuli Alma"
      anchorYD95_2_dheteira_bdieved
      [("absorbed", k.pretty), ("companion", eatenWith.pretty), ("context", ctx.pretty)]
      [] [dc.toDerivationNode]
  | .second_degree_dheteira_mechaber_lchatchila _ k dc _ _ _ =>
    .node "NatBarNat.eat.second_degree_dheteira_mechaber_lchatchila"
      s!"Mechaber (SA YD 95:1–2): Nat bar Nat d'Heteira ({k.pretty} pot with {eatenWith.pretty}) permitted even l'chatchila"
      anchorYD95_1_2_dheteira_mechaber
      [("absorbed", k.pretty), ("companion", eatenWith.pretty), ("context", ctx.pretty)]
      [⟨disputeNatBarNatLchatchila, true⟩] [dc.toDerivationNode]
  | .second_degree_dheteira_rema_lchatchila _ k dc _ _ _ =>
    .node "NatBarNat.eat.second_degree_dheteira_rema_lchatchila"
      s!"Rema (YD 95:2): Nat bar Nat d'Heteira ({k.pretty} pot with {eatenWith.pretty}) forbidden l'chatchila (D'Rabbanan)"
      anchorYD95_2_dheteira_lchatchila
      [("absorbed", k.pretty), ("companion", eatenWith.pretty), ("context", ctx.pretty)]
      [⟨disputeNatBarNatLchatchila, false⟩] [dc.toDerivationNode]
  | .second_degree_no_conflict _ k dc _ _ =>
    .node "NatBarNat.eat.second_degree_no_conflict"
      s!"Second-degree {k.pretty} flavor does not conflict with {eatenWith.pretty} -> Not Applicable"
      anchorYD95_pareve_pot
      [("absorbed", k.pretty), ("companion", eatenWith.pretty)] [] [dc.toDerivationNode]
  | .lifgam_issur_bdieved _ iss dc _ =>
    .node "NatBarNat.eat.lifgam_issur_bdieved"
      s!"Eino Ben Yomo {iss.pretty} pot imparts stale taste (Nat Lifgam) -> permitted b'dieved"
      anchorYD103_5_eino_ben_yomo_issur_bdieved
      [("utensil", u.pretty), ("context", ctx.pretty)] [] [dc.toDerivationNode]
  | .lifgam_issur_lchatchila _ iss dc _ =>
    .node "NatBarNat.eat.lifgam_issur_lchatchila"
      s!"Using Eino Ben Yomo {iss.pretty} pot l'chatchila is forbidden D'Rabbanan (gezeirah atu Ben Yomo)"
      anchorYD103_5_eino_ben_yomo_issur_lchatchila
      [("utensil", u.pretty), ("context", ctx.pretty)] [] [dc.toDerivationNode]
  | .lifgam_bbc_permitted _ k dc _ =>
    .node "NatBarNat.eat.lifgam_bbc_permitted"
      s!"Clean Eino Ben Yomo {k.pretty} pot imparts stale taste (Nat Lifgam) -> permitted with {eatenWith.pretty}"
      anchorYD103_5_eino_ben_yomo_bbc
      [("absorbed", k.pretty), ("companion", eatenWith.pretty)] [] [dc.toDerivationNode]
  | .lifgam_no_conflict _ k dc _ _ =>
    .node "NatBarNat.eat.lifgam_no_conflict"
      s!"Stale {k.pretty} flavor does not conflict with {eatenWith.pretty} -> Not Applicable"
      anchorYD95_pareve_pot
      [("absorbed", k.pretty), ("companion", eatenWith.pretty)] [] [dc.toDerivationNode]

/-- Helper deriving Step 2 once `eatenWith` is proven kosher (non-`nonKosherIssur`). -/
private def deriveEatWithKosherCompanion
    [natRule : NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (ctx : RulingContext) (cookedWithCompanion : Bool)
    (hcomp : ∀ iss, eatenWith ≠ .nonKosherIssur iss) :
    Σ v : ScopedVerdict, NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion v :=
  match deriveCookInUtensil u isCharif with
  | ⟨.none, dc⟩ => ⟨_, .pareve_no_transfer hcomp dc⟩
  | ⟨.directResidue (.nonKosherIssur iss), dc⟩ => ⟨_, .direct_residue_issur hcomp iss dc⟩
  | ⟨.directResidue .pareve, dc⟩ =>
    ⟨_, .direct_residue_no_conflict hcomp .pareve dc (fun _ h => nomatch h)
          (by cases eatenWith <;> rfl)⟩
  | ⟨.directResidue .meat, dc⟩ =>
    match hconf : FlavorKind.conflictsBasarBeChalav .meat eatenWith with
    | true =>
      match cookedWithCompanion with
      | true  => ⟨_, .direct_residue_bbc_cooked hcomp .meat dc hconf rfl⟩
      | false => ⟨_, .direct_residue_bbc_cold hcomp .meat dc hconf rfl⟩
    | false =>
      ⟨_, .direct_residue_no_conflict hcomp .meat dc (fun _ h => nomatch h) hconf⟩
  | ⟨.directResidue .dairy, dc⟩ =>
    match hconf : FlavorKind.conflictsBasarBeChalav .dairy eatenWith with
    | true =>
      match cookedWithCompanion with
      | true  => ⟨_, .direct_residue_bbc_cooked hcomp .dairy dc hconf rfl⟩
      | false => ⟨_, .direct_residue_bbc_cold hcomp .dairy dc hconf rfl⟩
    | false =>
      ⟨_, .direct_residue_no_conflict hcomp .dairy dc (fun _ h => nomatch h) hconf⟩
  | ⟨.fullDegreeFromCharif (.nonKosherIssur iss), dc⟩ => ⟨_, .charif_issur hcomp iss dc⟩
  | ⟨.fullDegreeFromCharif .pareve, dc⟩ =>
    ⟨_, .charif_no_conflict hcomp .pareve dc (fun _ h => nomatch h)
          (by cases eatenWith <;> rfl)⟩
  | ⟨.fullDegreeFromCharif .meat, dc⟩ =>
    match hconf : FlavorKind.conflictsBasarBeChalav .meat eatenWith with
    | true =>
      match hbyo : u.benYomo with
      | true =>
        match cookedWithCompanion with
        | true  => ⟨_, .charif_ben_yomo_bbc_cooked hcomp .meat dc hconf hbyo rfl⟩
        | false => ⟨_, .charif_ben_yomo_bbc_cold hcomp .meat dc hconf hbyo rfl⟩
      | false => ⟨_, .charif_eino_ben_yomo_bbc hcomp .meat dc hconf hbyo⟩
    | false =>
      ⟨_, .charif_no_conflict hcomp .meat dc (fun _ h => nomatch h) hconf⟩
  | ⟨.fullDegreeFromCharif .dairy, dc⟩ =>
    match hconf : FlavorKind.conflictsBasarBeChalav .dairy eatenWith with
    | true =>
      match hbyo : u.benYomo with
      | true =>
        match cookedWithCompanion with
        | true  => ⟨_, .charif_ben_yomo_bbc_cooked hcomp .dairy dc hconf hbyo rfl⟩
        | false => ⟨_, .charif_ben_yomo_bbc_cold hcomp .dairy dc hconf hbyo rfl⟩
      | false => ⟨_, .charif_eino_ben_yomo_bbc hcomp .dairy dc hconf hbyo⟩
    | false =>
      ⟨_, .charif_no_conflict hcomp .dairy dc (fun _ h => nomatch h) hconf⟩
  | ⟨.secondDegreeNatBarNat (.nonKosherIssur iss), dc⟩ => ⟨_, .second_degree_dissura hcomp iss dc⟩
  | ⟨.secondDegreeNatBarNat .pareve, dc⟩ =>
    ⟨_, .second_degree_no_conflict hcomp .pareve dc (fun _ h => nomatch h)
          (by cases eatenWith <;> rfl)⟩
  | ⟨.secondDegreeNatBarNat .meat, dc⟩ =>
    match hconf : FlavorKind.conflictsBasarBeChalav .meat eatenWith with
    | true =>
      match ctx with
      | .bdieved => ⟨_, .second_degree_dheteira_bdieved hcomp .meat dc hconf rfl⟩
      | .lchatchila =>
        match hrule : natRule.permitsLchatchila with
        | true  => ⟨_, .second_degree_dheteira_mechaber_lchatchila hcomp .meat dc hconf rfl hrule⟩
        | false => ⟨_, .second_degree_dheteira_rema_lchatchila hcomp .meat dc hconf rfl hrule⟩
    | false =>
      ⟨_, .second_degree_no_conflict hcomp .meat dc (fun _ h => nomatch h) hconf⟩
  | ⟨.secondDegreeNatBarNat .dairy, dc⟩ =>
    match hconf : FlavorKind.conflictsBasarBeChalav .dairy eatenWith with
    | true =>
      match ctx with
      | .bdieved => ⟨_, .second_degree_dheteira_bdieved hcomp .dairy dc hconf rfl⟩
      | .lchatchila =>
        match hrule : natRule.permitsLchatchila with
        | true  => ⟨_, .second_degree_dheteira_mechaber_lchatchila hcomp .dairy dc hconf rfl hrule⟩
        | false => ⟨_, .second_degree_dheteira_rema_lchatchila hcomp .dairy dc hconf rfl hrule⟩
    | false =>
      ⟨_, .second_degree_no_conflict hcomp .dairy dc (fun _ h => nomatch h) hconf⟩
  | ⟨.lifgamStale (.nonKosherIssur iss), dc⟩ =>
    match ctx with
    | .bdieved    => ⟨_, .lifgam_issur_bdieved hcomp iss dc rfl⟩
    | .lchatchila => ⟨_, .lifgam_issur_lchatchila hcomp iss dc rfl⟩
  | ⟨.lifgamStale .pareve, dc⟩ =>
    ⟨_, .lifgam_no_conflict hcomp .pareve dc (fun _ h => nomatch h)
          (by cases eatenWith <;> rfl)⟩
  | ⟨.lifgamStale .meat, dc⟩ =>
    match hconf : FlavorKind.conflictsBasarBeChalav .meat eatenWith with
    | true  => ⟨_, .lifgam_bbc_permitted hcomp .meat dc hconf⟩
    | false => ⟨_, .lifgam_no_conflict hcomp .meat dc (fun _ h => nomatch h) hconf⟩
  | ⟨.lifgamStale .dairy, dc⟩ =>
    match hconf : FlavorKind.conflictsBasarBeChalav .dairy eatenWith with
    | true  => ⟨_, .lifgam_bbc_permitted hcomp .dairy dc hconf⟩
    | false => ⟨_, .lifgam_no_conflict hcomp .dairy dc (fun _ h => nomatch h) hconf⟩

/-- Exhaustive constructive deriver for the full *Nat bar Nat* + *Charif* + *Eino Ben Yomo* pipeline. -/
def deriveCookAndEat
    [NatBarNatLchatchilaRule]
    [CharifRejuvenatesEinoBenYomoRule]
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (ctx : RulingContext) (cookedWithCompanion : Bool := false) :
    Σ v : ScopedVerdict, NatBarNatDeriv u isCharif eatenWith ctx cookedWithCompanion v :=
  match eatenWith with
  | .nonKosherIssur iss => ⟨_, .non_kosher_companion iss rfl⟩
  | .pareve => deriveEatWithKosherCompanion u isCharif .pareve ctx cookedWithCompanion (fun _ h => nomatch h)
  | .meat   => deriveEatWithKosherCompanion u isCharif .meat   ctx cookedWithCompanion (fun _ h => nomatch h)
  | .dairy  => deriveEatWithKosherCompanion u isCharif .dairy  ctx cookedWithCompanion (fun _ h => nomatch h)

/-- **Strong Soundness Theorem (`NatBarNatDeriv`):**
`deriveCookAndEat` produces the EXACT same `floorRuling` as `evalCookAndEat`
(`evalEatCookedPareveWith`) universally across ALL utensils, `isCharif`, companion foods,
contexts, cooking modes, and *shitos*! -/
theorem deriveCookAndEat_eq_eval
    [natRule : NatBarNatLchatchilaRule]
    [charifRule : CharifRejuvenatesEinoBenYomoRule]
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (ctx : RulingContext) (cookedWithCompanion : Bool := false) :
    (deriveCookAndEat u isCharif eatenWith ctx cookedWithCompanion).1.floorRuling =
      (evalCookAndEat u isCharif eatenWith ctx cookedWithCompanion).floorRuling := by
  rcases u with ⟨abs, byo, dirty⟩
  rcases natRule with ⟨permLch⟩
  rcases charifRule with ⟨rej⟩
  cases eatenWith with
  | nonKosherIssur iss => rfl
  | pareve | meat | dairy =>
    cases abs with
    | pareve => rfl
    | meat | dairy | nonKosherIssur iss =>
      cases dirty <;> cases byo <;> cases isCharif <;> cases ctx <;>
        cases cookedWithCompanion <;> cases permLch <;> cases rej <;> rfl

/-! ### 3.3 Trace-Guided `DisputeTree CertifiedStep` & 4-Part `PsakReceipt` -/

/-- Package a `NatBarNatDeriv` into a proof-carrying `CertifiedStep`. -/
def mkNatBarNatCertifiedStep
    [NatBarNatLchatchilaRule] [CharifRejuvenatesEinoBenYomoRule]
    {u : Utensil} {isCharif : Bool} {eatenWith : FlavorStatus}
    {ctx : RulingContext} {cooked : Bool} {v : ScopedVerdict}
    (d : NatBarNatDeriv u isCharif eatenWith ctx cooked v) : CertifiedStep :=
  { verdict := v, findings := d.findings, derivation := d.toDerivationNode }

/-- Trace-guided `DisputeTree CertifiedStep` for *Nat bar Nat* + *Davar Charif* + *Eino Ben Yomo*.
Queries ONLY the single active dispute axis actually reached by control flow (0 branches on settled paths). -/
def deriveNatBarNatStepTree
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (ctx : RulingContext) (cookedWithCompanion : Bool := false) :
    DisputeTree CertifiedStep :=
  match eatenWith with
  | .nonKosherIssur _ =>
    letI : NatBarNatLchatchilaRule := ⟨true⟩
    letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
    .leaf (mkNatBarNatCertifiedStep (deriveCookAndEat u isCharif eatenWith ctx cookedWithCompanion).2)
  | .pareve | .meat | .dairy =>
    match u.absorbed with
    | .pareve =>
      letI : NatBarNatLchatchilaRule := ⟨true⟩
      letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
      .leaf (mkNatBarNatCertifiedStep (deriveCookAndEat u isCharif eatenWith ctx cookedWithCompanion).2)
    | .nonKosherIssur _ =>
      if !u.hasActualResidueBein && !u.benYomo && isCharif then do
        let rej ← DisputeTree.ask disputeCharifEinoBenYomo
        letI : NatBarNatLchatchilaRule := ⟨true⟩
        letI : CharifRejuvenatesEinoBenYomoRule := ⟨rej⟩
        pure (mkNatBarNatCertifiedStep (deriveCookAndEat u isCharif eatenWith ctx cookedWithCompanion).2)
      else
        letI : NatBarNatLchatchilaRule := ⟨true⟩
        letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
        .leaf (mkNatBarNatCertifiedStep (deriveCookAndEat u isCharif eatenWith ctx cookedWithCompanion).2)
    | .meat | .dairy =>
      if !u.hasActualResidueBein && !u.benYomo && isCharif then do
        let rej ← DisputeTree.ask disputeCharifEinoBenYomo
        letI : NatBarNatLchatchilaRule := ⟨true⟩
        letI : CharifRejuvenatesEinoBenYomoRule := ⟨rej⟩
        pure (mkNatBarNatCertifiedStep (deriveCookAndEat u isCharif eatenWith ctx cookedWithCompanion).2)
      else if !u.hasActualResidueBein && u.benYomo && !isCharif &&
              u.absorbed.conflictsBasarBeChalav eatenWith && ctx == .lchatchila then do
        let perm ← DisputeTree.ask disputeNatBarNatLchatchila
        letI : NatBarNatLchatchilaRule := ⟨perm⟩
        letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
        pure (mkNatBarNatCertifiedStep (deriveCookAndEat u isCharif eatenWith ctx cookedWithCompanion).2)
      else
        letI : NatBarNatLchatchilaRule := ⟨true⟩
        letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
        .leaf (mkNatBarNatCertifiedStep (deriveCookAndEat u isCharif eatenWith ctx cookedWithCompanion).2)

/-- **Certified Trace-Equivalence Theorem (`NatBarNat`):**
Evaluating `deriveNatBarNatStepTree` under ANY valuation `v` agrees identically on
`floorRuling` with `evalCookAndEat` under `v`! -/
theorem deriveNatBarNatStepTree_eval_floorRuling
    (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (ctx : RulingContext) (cookedWithCompanion : Bool := false)
    (v : String → Bool) :
    ((deriveNatBarNatStepTree u isCharif eatenWith ctx cookedWithCompanion).eval v).verdict.floorRuling =
      (letI : NatBarNatLchatchilaRule := ⟨v disputeNatBarNatLchatchila.id⟩
       letI : CharifRejuvenatesEinoBenYomoRule := ⟨v disputeCharifEinoBenYomo.id⟩
       (evalCookAndEat u isCharif eatenWith ctx cookedWithCompanion).floorRuling) := by
  have h_tree := evalEatCookedPareveWithTree_eval u isCharif eatenWith ctx cookedWithCompanion v
  change _ = (letI : NatBarNatLchatchilaRule := ⟨v disputeNatBarNatLchatchila.id⟩
              letI : CharifRejuvenatesEinoBenYomoRule := ⟨v disputeCharifEinoBenYomo.id⟩
              (evalEatCookedPareveWith u isCharif eatenWith ctx cookedWithCompanion).floorRuling)
  rw [← h_tree]
  unfold deriveNatBarNatStepTree evalEatCookedPareveWithTree
  cases eatenWith with
  | nonKosherIssur _ =>
    simp only [DisputeTree.eval_leaf, mkNatBarNatCertifiedStep]
    exact @deriveCookAndEat_eq_eval ⟨true⟩ ⟨false⟩ u isCharif _ ctx cookedWithCompanion
  | pareve | meat | dairy =>
    cases u.absorbed with
    | pareve =>
      simp only [DisputeTree.eval_leaf, mkNatBarNatCertifiedStep]
      exact @deriveCookAndEat_eq_eval ⟨true⟩ ⟨false⟩ u isCharif _ ctx cookedWithCompanion
    | nonKosherIssur _ =>
      cases h1 : (!u.hasActualResidueBein && !u.benYomo && isCharif)
      · simp only [Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_leaf, mkNatBarNatCertifiedStep]
        exact @deriveCookAndEat_eq_eval ⟨true⟩ ⟨false⟩ u isCharif _ ctx cookedWithCompanion
      · simp only [↓reduceIte, Bind.bind, Pure.pure, DisputeTree.eval_bind,
                   DisputeTree.eval_leaf, mkNatBarNatCertifiedStep]
        exact @deriveCookAndEat_eq_eval ⟨true⟩ ⟨(DisputeTree.ask disputeCharifEinoBenYomo).eval v⟩ u isCharif _ ctx cookedWithCompanion
    | meat | dairy =>
      cases h1 : (!u.hasActualResidueBein && !u.benYomo && isCharif)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · simp only [Bind.bind, Pure.pure, DisputeTree.eval_bind,
                     DisputeTree.eval_leaf, mkNatBarNatCertifiedStep]
          exact @deriveCookAndEat_eq_eval ⟨(DisputeTree.ask disputeNatBarNatLchatchila).eval v⟩ ⟨false⟩ u isCharif _ ctx cookedWithCompanion
        · simp only [DisputeTree.eval_leaf, mkNatBarNatCertifiedStep]
          exact @deriveCookAndEat_eq_eval ⟨true⟩ ⟨false⟩ u isCharif _ ctx cookedWithCompanion
      · simp only [↓reduceIte, Bind.bind, Pure.pure, DisputeTree.eval_bind,
                   DisputeTree.eval_leaf, mkNatBarNatCertifiedStep]
        exact @deriveCookAndEat_eq_eval ⟨true⟩ ⟨(DisputeTree.ask disputeCharifEinoBenYomo).eval v⟩ u isCharif _ ctx cookedWithCompanion

/-- **4-Part `PsakReceipt` Entrypoint (*Nat bar Nat*, *Davar Charif* & *Eino Ben Yomo*, SA YD 95–96, 103).** -/
def evalNatBarNatReceipt
    (title : String) (u : Utensil) (isCharif : Bool) (eatenWith : FlavorStatus)
    (ctx : RulingContext) (cookedWithCompanion : Bool := false) : PsakReceipt :=
  composeCompoundReceipt
    title
    (natBarNatScenarioFacts u isCharif eatenWith ctx cookedWithCompanion)
    [deriveNatBarNatStepTree u isCharif eatenWith ctx cookedWithCompanion]
    natBarNatCheckedDomains
    natBarNatUncheckedDomains
    natBarNatAssumedMetzius

end HalachaLib.YorehDeah.NatBarNat
