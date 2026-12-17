import HalachaLib.Spec.YorehDeah.Siman95
import HalachaLib.Text.YorehDeah.Siman95

/-!
# `HalachaLib.Proofs.YorehDeah.Siman95` — Derivations & Soundness Proofs (SA & Rema YD 95:1–2)

Per-Siman constructive `Type`-valued derivations (`NatBarNatDIssuraDeriv`, `SecondDegreeDeriv`),
exact soundness theorems, trace-equivalence proofs, 60× boundary theorems, tier-ceiling invariants,
and *L'Kuli Alma* / *machlokes* regressions for SA & Rema YD 95:1–2 (`Seif01` & `Seif02`).

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman95` and `HalachaLib.Text.YorehDeah.Siman95`
via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman95

open HalachaLib

/-! ## 1. Constructive `Type`-Valued Derivations (`Seif01` & `Seif02`) -/

/-- Constructive derivation for *Nat bar Nat d'Issura* with 60× check (SA YD 95:1, 98:4 & 99:5). -/
inductive NatBarNatDIssuraDeriv
    (iss : IssurId) (query : UtensilQuery)
    (vols : UtensilCookingVols) (effectiveResidue : Nat) : ScopedVerdict → Type where
  | sixty_cook_lchatchila
      (h60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = true)
      (hq : query = .cookLchatchilaInPot) :
      NatBarNatDIssuraDeriv iss query vols effectiveResidue
        (.applies iss .derabanan anchorYD95_1_dissura_60x_cook_lchatchila.toCitation)
  | sixty_already_cooked
      (ctx : RulingContext)
      (h60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = true)
      (hq : query = .eatAlreadyCookedFood ctx) :
      NatBarNatDIssuraDeriv iss query vols effectiveResidue
        (.notApplicable iss anchorYD95_1_dissura_60x_already_cooked.toCitation)
  | below_sixty
      (hno60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = false) :
      NatBarNatDIssuraDeriv iss query vols effectiveResidue
        (.applies iss .doraisa anchorYD95_1_dissura.toCitation)

def deriveNatBarNatDIssura
    (iss : IssurId) (query : UtensilQuery)
    (vols : UtensilCookingVols := {}) (effectiveResidue : Nat := 0) :
    Σ v : ScopedVerdict, NatBarNatDIssuraDeriv iss query vols effectiveResidue v :=
  match h60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) with
  | false => ⟨_, .below_sixty h60⟩
  | true =>
    match query with
    | .cookLchatchilaInPot => ⟨_, .sixty_cook_lchatchila h60 rfl⟩
    | .eatAlreadyCookedFood .lchatchila => ⟨_, .sixty_already_cooked .lchatchila h60 rfl⟩
    | .eatAlreadyCookedFood .bdieved => ⟨_, .sixty_already_cooked .bdieved h60 rfl⟩

theorem deriveNatBarNatDIssura_eq_eval
    (iss : IssurId) (query : UtensilQuery)
    (vols : UtensilCookingVols) (effectiveResidue : Nat) :
    (deriveNatBarNatDIssura iss query vols effectiveResidue).1 =
      Seif01.evalNatBarNatDIssura iss query vols effectiveResidue := by
  unfold deriveNatBarNatDIssura Seif01.evalNatBarNatDIssura Seif01.seif_95_1_natBarNatDIssura
  split
  · next h60 => simp [h60, Seif01.NatBarNatDIssuraOutcome.toScopedVerdict]
  · next h60 =>
    cases query with
    | cookLchatchilaInPot => simp [h60, Seif01.NatBarNatDIssuraOutcome.toScopedVerdict]
    | eatAlreadyCookedFood ctx => cases ctx <;> simp [h60, Seif01.NatBarNatDIssuraOutcome.toScopedVerdict]

/-- Constructive derivation for conflicting *Nat bar Nat d'Heteira* (SA & Rema YD 95:2). -/
inductive SecondDegreeDeriv
    [natRule : NatBarNatLchatchilaRule] (query : UtensilQuery) : ScopedVerdict → Type where
  | bdieved (h : query = .eatAlreadyCookedFood .bdieved) :
      SecondDegreeDeriv query
        (.notApplicable .basarBeChalav anchorYD95_2_dheteira_bdieved.toCitation)
  | lchatchila_mechaber
      (h : query = .eatAlreadyCookedFood .lchatchila ∨ query = .cookLchatchilaInPot)
      (hrule : natRule.permitsLchatchila = true) :
      SecondDegreeDeriv query
        (.notApplicable .basarBeChalav anchorYD95_1_2_dheteira_mechaber.toCitation)
  | lchatchila_rema
      (h : query = .eatAlreadyCookedFood .lchatchila ∨ query = .cookLchatchilaInPot)
      (hrule : natRule.permitsLchatchila = false) :
      SecondDegreeDeriv query
        (.applies .basarBeChalav .derabanan anchorYD95_2_dheteira_lchatchila.toCitation)

def deriveNatBarNatDHeteira
    [natRule : NatBarNatLchatchilaRule] (query : UtensilQuery) :
    Σ v : ScopedVerdict, SecondDegreeDeriv query v :=
  match query with
  | .eatAlreadyCookedFood .bdieved => ⟨_, .bdieved rfl⟩
  | .eatAlreadyCookedFood .lchatchila =>
    match hrule : natRule.permitsLchatchila with
    | true  => ⟨_, .lchatchila_mechaber (Or.inl rfl) hrule⟩
    | false => ⟨_, .lchatchila_rema (Or.inl rfl) hrule⟩
  | .cookLchatchilaInPot =>
    match hrule : natRule.permitsLchatchila with
    | true  => ⟨_, .lchatchila_mechaber (Or.inr rfl) hrule⟩
    | false => ⟨_, .lchatchila_rema (Or.inr rfl) hrule⟩

theorem deriveNatBarNatDHeteira_eq_eval
    [natRule : NatBarNatLchatchilaRule] (query : UtensilQuery) :
    (deriveNatBarNatDHeteira query).1 = Seif02.evalNatBarNatDHeteira query := by
  rcases natRule with ⟨perm⟩
  cases query with
  | cookLchatchilaInPot => cases perm <;> rfl
  | eatAlreadyCookedFood ctx => cases ctx <;> cases perm <;> rfl

/-! ## 2. Trace Equivalence, 60× Boundary, Tier-Ceiling & *Machlokes* Theorems -/

/-- Exact trace equivalence for `Seif02.evalNatBarNatDHeteiraTree`. -/
theorem evalNatBarNatDHeteiraTree_eval (query : UtensilQuery) (v : String → Bool) :
    (Seif02.evalNatBarNatDHeteiraTree query).eval v =
      (letI : NatBarNatLchatchilaRule := ⟨v disputeNatBarNatLchatchila.id⟩
       Seif02.evalNatBarNatDHeteira query) := by
  cases query with
  | cookLchatchilaInPot =>
    cases h : v disputeNatBarNatLchatchila.id <;>
      simp [Seif02.evalNatBarNatDHeteiraTree, Seif02.evalNatBarNatDHeteira,
            Seif02.seif_95_2_natBarNatDHeteira, Seif02.SecondDegreeOutcome.toScopedVerdict,
            Bind.bind, Pure.pure, h]
  | eatAlreadyCookedFood ctx =>
    cases ctx with
    | bdieved => rfl
    | lchatchila =>
      cases h : v disputeNatBarNatLchatchila.id <;>
        simp [Seif02.evalNatBarNatDHeteiraTree, Seif02.evalNatBarNatDHeteira,
              Seif02.seif_95_2_natBarNatDHeteira, Seif02.SecondDegreeOutcome.toScopedVerdict,
              Bind.bind, Pure.pure, h]

/-- SA YD 95:1 — Dirty utensil residue with ≥ 60× in the food is nullified (`seif_95_1_dirtyPotResidue = none`). -/
theorem dirtyPotResidue_sixtyFold_nullified
    (pot : Utensil) (companion : FlavorKind) (cooked : Bool) (vols : UtensilCookingVols)
    (h60 : hasSixtyFold vols.foodVol vols.residueVol = true) :
    Seif01.seif_95_1_dirtyPotResidue pot companion cooked vols = none := by
  rcases pot with ⟨abs, byo, dirty⟩
  cases dirty
  · rfl
  · cases abs with
    | pareve => rfl
    | nonKosherIssur _ => simp [Seif01.seif_95_1_dirtyPotResidue, h60]
    | meat =>
      cases FlavorKind.conflictsBasarBeChalav .meat companion <;>
        simp [Seif01.seif_95_1_dirtyPotResidue, h60]
    | dairy =>
      cases FlavorKind.conflictsBasarBeChalav .dairy companion <;>
        simp [Seif01.seif_95_1_dirtyPotResidue, h60]

/-- SA YD 95:1 — Dirty dairy pot without 60× against residue is `D'Rabbanan` cold and `D'Oraisa` cooked. -/
theorem dirtyPotResidue_bbc_cold_vs_cooked
    (byo : Bool) (vols : UtensilCookingVols)
    (hno60 : hasSixtyFold vols.foodVol vols.residueVol = false) :
    (Seif01.evalDirtyPotResidue ⟨.dairy, byo, true⟩ .meat false vols).map ScopedVerdict.floorRuling =
      some (.assur .derabanan) ∧
    (Seif01.evalDirtyPotResidue ⟨.dairy, byo, true⟩ .meat true vols).map ScopedVerdict.floorRuling =
      some (.assur .doraisa) := by
  constructor <;>
    simp [Seif01.evalDirtyPotResidue, Seif01.seif_95_1_dirtyPotResidue,
          Seif01.DirtyResidueOutcome.toScopedVerdict,
          FlavorKind.conflictsBasarBeChalav, ScopedVerdict.floorRuling, hno60]

/-- *Nat bar Nat d'Heteira* is NEVER *D'Oraisa* under any *shita* or query (SA & Rema YD 95:2). -/
theorem secondDegree_dheteira_never_doraisa
    [natRule : NatBarNatLchatchilaRule] (query : UtensilQuery) :
    (Seif02.evalNatBarNatDHeteira query).floorRuling ≠ .assur .doraisa := by
  rcases natRule with ⟨perm⟩
  cases query with
  | cookLchatchilaInPot => cases perm <;> decide
  | eatAlreadyCookedFood ctx => cases ctx <;> cases perm <;> decide

/-- *Nat bar Nat d'Heteira* *b'dieved* is `MUTAR` *L'Kuli Alma* (SA & Rema YD 95:2). -/
theorem secondDegree_bdieved_kuli_alma_mutar [NatBarNatLchatchilaRule] :
    (Seif02.evalNatBarNatDHeteira (.eatAlreadyCookedFood .bdieved)).floorRuling = .mutar ∧
    (combineVerdictTrees [Seif02.evalNatBarNatDHeteiraTree (.eatAlreadyCookedFood .bdieved)]).toResolution.isKuliAlma = true := by
  exact ⟨rfl, by decide⟩

/-- *Nat bar Nat d'Heteira* *l'chatchila* splits cleanly between Mechaber (`MUTAR`) and Rema (`ASSUR D'Rabbanan`). -/
theorem secondDegree_lchatchila_exact_split :
    (letI : NatBarNatLchatchilaRule := ⟨true⟩
     (Seif02.evalNatBarNatDHeteira (.eatAlreadyCookedFood .lchatchila)).floorRuling = .mutar) ∧
    (letI : NatBarNatLchatchilaRule := ⟨false⟩
     (Seif02.evalNatBarNatDHeteira (.eatAlreadyCookedFood .lchatchila)).floorRuling = .assur .derabanan) ∧
    (combineVerdictTrees [Seif02.evalNatBarNatDHeteiraTree (.eatAlreadyCookedFood .lchatchila)]).toResolution.activeDisputes =
      [disputeNatBarNatLchatchila] := by
  exact ⟨rfl, rfl, by decide⟩

end HalachaLib.YorehDeah.Siman95
