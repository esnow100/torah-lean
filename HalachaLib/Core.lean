/-!
# `HalachaLib.Core` — Compositional Foundations for Halachic Normativity, Receipts & Sfeikos

Upgraded Step-1 core architecture shared across all Simanim:
1. **Normative Lattice (`NormTier`, `Ruling`, `Ruling.combine`)**:
   Prohibitions combine monotonically via their supremum (`doraisa > derabanan > mutar`),
   with proved algebraic laws (`combine_comm`, `combine_assoc`, `combine_never_weakens`).
2. **Multi-Issur Composition & Open-Texture Boundaries (`ScopedVerdict`, `PsakResult`)**:
   - Individual halachic modules (e.g., *Basar B'Chalav*) return a `ScopedVerdict`
     (`notApplicable`, `applies`, or `needsPosek`), NEVER claiming global permissibility on their own.
   - `combineVerdicts` aggregates all active *issur* modules into a `PsakResult` with
     full citation receipts and explicit *She'eilas Chacham* (`needsPosek`) boundaries
     (inspired by LegalLean's `FormalisationBoundary`).
   - Proved safety theorem (`combineVerdicts_preserves_doraisa`): if ANY module flags a
     *D'Oraisa* prohibition, the combined psak can NEVER resolve to `.mutar`.
3. **Generic, Coherent *Sfek Sfeika* (`SfekSfeikaWitness` & 2×2 Outcome-Space *Rov* Model)**:
   - Parameterized over any `Ground` type (no hardcoded Shabbos/Shechita enums in `Core`).
   - Enforces *Ein Efshar L'varer*, *Ein Shem Echad*, and *Ein Satrei Ahadei* (coherence).
   - Includes a mathematical 2×2 world-space model deriving *why* two independent doubts
     yield a 3-of-4 majority (*Rov*) while *Shem Echad* collapses to 2-of-4 (50/50).
4. **Parameterized Cross-Torah Meta-Principles**:
   - `SafekDoraisaRule`, `SafekDerabananRule`
   - `MarisAyinOnDerabananRule` + `applyMarisAyin` (with explicit `hekerEffective` flag)
   - Exact `Nat` volume arithmetic for *Bitul b'Shishim* (`hasSixtyFold`) + `applyMaamidAndBitul`
     (*Davar HaMa'amid Lo Batel* + *Zeh V'Zeh Gorem*).
-/

namespace HalachaLib

/-! ## 1. Normative Tiers & Ruling Lattice -/

/-- Normative authority tier of a prohibition. -/
inductive NormTier where
  | doraisa
  | derabanan
  deriving DecidableEq, Repr

/-- Practical halachic ruling (*psak*). -/
inductive Ruling where
  | mutar
  | assur (tier : NormTier)
  deriving DecidableEq, Repr

/-- Numeric severity rank for ordering (`mutar < derabanan < doraisa`). -/
def Ruling.severity : Ruling → Nat
  | .mutar => 0
  | .assur .derabanan => 1
  | .assur .doraisa => 2

/-- Whether a `Ruling` permits the action *l'ma'aseh*. -/
def Ruling.isPermitted : Ruling → Bool
  | .mutar => true
  | .assur _ => false

/-- Formatting helper for CLI reports and tables. -/
def Ruling.pretty : Ruling → String
  | .mutar => "MUTAR"
  | .assur .doraisa => "ASSUR (D'Oraisa)"
  | .assur .derabanan => "ASSUR (D'Rabbanan)"

/-- Supremum (strictest ruling) when two independent halachic prohibitions apply
to the same scenario. -/
def Ruling.combine (r1 r2 : Ruling) : Ruling :=
  match r1, r2 with
  | .assur .doraisa, _ => .assur .doraisa
  | _, .assur .doraisa => .assur .doraisa
  | .assur .derabanan, _ => .assur .derabanan
  | _, .assur .derabanan => .assur .derabanan
  | .mutar, .mutar => .mutar

theorem Ruling.combine_comm (r1 r2 : Ruling) :
    r1.combine r2 = r2.combine r1 := by
  cases r1 with
  | mutar =>
    cases r2 with
    | mutar => rfl
    | assur t2 => cases t2 <;> rfl
  | assur t1 =>
    cases t1 <;> cases r2 with
    | mutar => rfl
    | assur t2 => cases t2 <;> rfl

theorem Ruling.combine_assoc (r1 r2 r3 : Ruling) :
    (r1.combine r2).combine r3 = r1.combine (r2.combine r3) := by
  cases r1 with
  | mutar =>
    cases r2 with
    | mutar =>
      cases r3 with
      | mutar => rfl
      | assur t3 => cases t3 <;> rfl
    | assur t2 =>
      cases t2 <;> cases r3 with
      | mutar => rfl
      | assur t3 => cases t3 <;> rfl
  | assur t1 =>
    cases t1 <;> cases r2 with
    | mutar =>
      cases r3 with
      | mutar => rfl
      | assur t3 => cases t3 <;> rfl
    | assur t2 =>
      cases t2 <;> cases r3 with
      | mutar => rfl
      | assur t3 => cases t3 <;> rfl

theorem Ruling.combine_mutar_left (r : Ruling) :
    Ruling.mutar.combine r = r := by
  cases r with
  | mutar => rfl
  | assur t => cases t <;> rfl

theorem Ruling.combine_mutar_right (r : Ruling) :
    r.combine .mutar = r := by
  rw [Ruling.combine_comm, Ruling.combine_mutar_left]

theorem Ruling.combine_doraisa_left (r : Ruling) :
    (Ruling.assur .doraisa).combine r = .assur .doraisa :=
  rfl

theorem Ruling.combine_doraisa_right (r : Ruling) :
    r.combine (.assur .doraisa) = .assur .doraisa := by
  rw [Ruling.combine_comm]
  rfl

/-- Combining another prohibition can NEVER weaken an existing ruling's severity. -/
theorem Ruling.combine_never_weakens_left (r1 r2 : Ruling) :
    r1.severity ≤ (r1.combine r2).severity := by
  cases r1 with
  | mutar => simp [Ruling.severity]
  | assur t1 =>
    cases t1 <;> cases r2 with
    | mutar => simp [Ruling.combine, Ruling.severity]
    | assur t2 => cases t2 <;> simp [Ruling.combine, Ruling.severity]

theorem Ruling.combine_never_weakens_right (r1 r2 : Ruling) :
    r2.severity ≤ (r1.combine r2).severity := by
  rw [Ruling.combine_comm]
  exact Ruling.combine_never_weakens_left r2 r1

/-! ## 2. Scoped Multi-Issur Verdicts, Receipts & *She'eilas Chacham* Boundaries -/

/-- Identifies which halachic prohibition (*shem issur*) produced a ruling.
Includes `.custom` so future Simanim never need to edit `Core.lean`. -/
inductive IssurId where
  | maachalosAsuros   -- Non-kosher animal species / neveilah / treifah (YD 79–81)
  | dam               -- Blood (YD 66)
  | basarBeChalav     -- Meat and milk (YD 87–97)
  | marisAyin         -- Appearance of transgression (cross-Torah)
  | custom (name : String)
  deriving DecidableEq, Repr

/-- Human-auditable source citation attached to every verdict ("psak receipt"). -/
structure Citation where
  source : String       -- e.g. "SA YD 87:3"
  principle : String    -- concise halachic rationale
  deriving DecidableEq, Repr

/-- Output of a **single** halachic topic/module (e.g., *Basar B'Chalav* alone).
Crucially, a module returns `.notApplicable` rather than `.mutar`, preventing
single-topic exemptions (like pork in milk in YD 87:3) from masquerading as
globally permitted food. -/
inductive ScopedVerdict where
  | notApplicable (issur : IssurId) (citation : Citation)
  | applies (issur : IssurId) (tier : NormTier) (citation : Citation)
  | needsPosek
      (issur : IssurId)
      (formalFloor : Ruling)
      (openQuestion : String)
      (citation : Citation)
  deriving DecidableEq, Repr

/-- The machine-verified floor ruling contributed by a single `ScopedVerdict`. -/
def ScopedVerdict.floorRuling : ScopedVerdict → Ruling
  | .notApplicable _ _ => .mutar
  | .applies _ tier _ => .assur tier
  | .needsPosek _ floor _ _ => floor

/-- Extract the citation attached to any `ScopedVerdict`. -/
def ScopedVerdict.citation : ScopedVerdict → Citation
  | .notApplicable _ c => c
  | .applies _ _ c => c
  | .needsPosek _ _ _ c => c

/-- Open-textured question requiring a human *Posek* (*Asei Lecha Rav*). -/
structure PosekBoundary where
  issur : IssurId
  question : String
  citation : Citation
  deriving DecidableEq, Repr

/-- Combined final *psak* across all evaluated halachic modules:
- `ruling`: strictest machine-verified ruling across all active *issurim*.
- `activeIssurim`: which specific prohibitions fired (`IssurId × NormTier`).
- `posekBoundaries`: non-empty whenever human *Posek* judgment is required
  (e.g., *hefsed merubah*, *sha'as hadchak*, contested *metzius*).
- `receipts`: full ordered audit trail of citations from every consulted module. -/
structure PsakResult where
  ruling : Ruling
  activeIssurim : List (IssurId × NormTier)
  posekBoundaries : List PosekBoundary
  receipts : List Citation
  deriving DecidableEq, Repr

/-- Whether the ruling is completely resolved by formal rules with no open
human-judgment boundaries. -/
def PsakResult.isFullyFormal (res : PsakResult) : Bool :=
  res.posekBoundaries.isEmpty

/-- Single fold step for `combineVerdicts`.
Note: `.needsPosek` verdicts with an `.assur tier` formal floor ALSO record
`(issur, tier)` in `activeIssurim`, ensuring `ruling` and `activeIssurim`
can never drift out of sync. -/
@[simp] def combineStep (acc : PsakResult) (v : ScopedVerdict) : PsakResult :=
  let nextRuling := acc.ruling.combine v.floorRuling
  let nextActive :=
    match v with
    | .applies issur tier _ => acc.activeIssurim ++ [(issur, tier)]
    | .needsPosek issur (.assur tier) _ _ => acc.activeIssurim ++ [(issur, tier)]
    | _ => acc.activeIssurim
  let nextBoundaries :=
    match v with
    | .needsPosek issur _ q c => acc.posekBoundaries ++ [⟨issur, q, c⟩]
    | _ => acc.posekBoundaries
  { ruling := nextRuling
    activeIssurim := nextActive
    posekBoundaries := nextBoundaries
    receipts := acc.receipts ++ [v.citation] }

/-- Combine a list of independent `ScopedVerdict`s from multiple halachic
modules into one unified `PsakResult`. -/
def combineVerdicts (verdicts : List ScopedVerdict) : PsakResult :=
  verdicts.foldl combineStep
    { ruling := .mutar
      activeIssurim := []
      posekBoundaries := []
      receipts := [] }

/-- Helper lemma: folding `Ruling.combine` starting from `.assur .doraisa`
always remains `.assur .doraisa`. -/
private theorem foldl_ruling_doraisa_invariant
    (acc : PsakResult)
    (vs : List ScopedVerdict)
    (h : acc.ruling = .assur .doraisa) :
    (vs.foldl combineStep acc).ruling = .assur .doraisa := by
  induction vs generalizing acc with
  | nil => exact h
  | cons v rest ih =>
    apply ih
    simp [combineStep, h, Ruling.combine_doraisa_left]

private theorem foldl_ruling_preserves_doraisa_member
    (acc : PsakResult)
    (vs : List ScopedVerdict)
    (v0 : ScopedVerdict)
    (h_mem : v0 ∈ vs)
    (h_dor : v0.floorRuling = .assur .doraisa) :
    (vs.foldl combineStep acc).ruling = .assur .doraisa := by
  induction vs generalizing acc with
  | nil => cases h_mem
  | cons v rest ih =>
    simp only [List.foldl_cons]
    cases List.mem_cons.mp h_mem with
    | inl h_eq =>
      subst h_eq
      apply foldl_ruling_doraisa_invariant
      simp [combineStep, h_dor, Ruling.combine_doraisa_right]
    | inr h_rest =>
      exact ih _ h_rest

/-- **Generalized Universal Safety Theorem (No Silent Permissiveness):**
If ANY consulted halachic module has a *D'Oraisa* floor ruling (whether
`.applies` OR `.needsPosek` with `.assur .doraisa` floor), then
`combineVerdicts` is mathematically guaranteed to rule `.assur .doraisa`. -/
theorem combineVerdicts_preserves_doraisa_floor
    (vs : List ScopedVerdict)
    (v0 : ScopedVerdict)
    (h_mem : v0 ∈ vs)
    (h_dor : v0.floorRuling = .assur .doraisa) :
    (combineVerdicts vs).ruling = .assur .doraisa :=
  foldl_ruling_preserves_doraisa_member _ vs v0 h_mem h_dor

/-- **Universal Safety Theorem (No Silent Permissiveness):**
If ANY consulted halachic module finds a *D'Oraisa* prohibition, then
`combineVerdicts` is mathematically guaranteed to rule `.assur .doraisa`
— no matter how many other modules return `.notApplicable`! -/
theorem combineVerdicts_preserves_doraisa
    (vs : List ScopedVerdict)
    (issur : IssurId)
    (c : Citation)
    (h_mem : ScopedVerdict.applies issur .doraisa c ∈ vs) :
    (combineVerdicts vs).ruling = .assur .doraisa :=
  combineVerdicts_preserves_doraisa_floor vs _ h_mem rfl

private theorem foldl_activeIssurim_consistent
    (acc : PsakResult)
    (vs : List ScopedVerdict)
    (h_acc : ∀ t, acc.ruling = .assur t → ∃ iss, (iss, t) ∈ acc.activeIssurim) :
    ∀ t, (vs.foldl combineStep acc).ruling = .assur t →
      ∃ iss, (iss, t) ∈ (vs.foldl combineStep acc).activeIssurim := by
  induction vs generalizing acc with
  | nil => exact h_acc
  | cons v rest ih =>
    apply ih
    intro t ht
    simp only [combineStep] at ht ⊢
    cases h_ar : acc.ruling with
    | mutar =>
      rw [h_ar, Ruling.combine_mutar_left] at ht
      cases v with
      | notApplicable _ _ => simp [ScopedVerdict.floorRuling] at ht
      | applies iss tier _ =>
        simp [ScopedVerdict.floorRuling] at ht
        subst ht
        exact ⟨iss, List.mem_append_right _ (by simp)⟩
      | needsPosek iss floor _ _ =>
        simp [ScopedVerdict.floorRuling] at ht
        subst ht
        exact ⟨iss, List.mem_append_right _ (by simp)⟩
    | assur t_acc =>
      cases h_vf : v.floorRuling with
      | mutar =>
        rw [h_ar, h_vf, Ruling.combine_mutar_right] at ht
        cases ht
        rcases h_acc t h_ar with ⟨iss, hiss⟩
        cases v with
        | notApplicable _ _ => exact ⟨iss, hiss⟩
        | applies _ _ _ => exact ⟨iss, List.mem_append_left _ hiss⟩
        | needsPosek _ floor _ _ =>
          cases floor with
          | mutar => exact ⟨iss, hiss⟩
          | assur _ => exact ⟨iss, List.mem_append_left _ hiss⟩
      | assur t_v =>
        cases t_acc <;> cases t_v <;> rw [h_ar, h_vf] at ht
        · -- doraisa, doraisa -> doraisa
          simp [Ruling.combine] at ht; subst ht
          rcases h_acc .doraisa h_ar with ⟨iss, hiss⟩
          cases v with
          | notApplicable _ _ => simp [ScopedVerdict.floorRuling] at h_vf
          | applies _ _ _ => exact ⟨iss, List.mem_append_left _ hiss⟩
          | needsPosek _ floor _ _ =>
            simp [ScopedVerdict.floorRuling] at h_vf; subst h_vf
            exact ⟨iss, List.mem_append_left _ hiss⟩
        · -- doraisa, derabanan -> doraisa
          simp [Ruling.combine] at ht; subst ht
          rcases h_acc .doraisa h_ar with ⟨iss, hiss⟩
          cases v with
          | notApplicable _ _ => simp [ScopedVerdict.floorRuling] at h_vf
          | applies _ _ _ => exact ⟨iss, List.mem_append_left _ hiss⟩
          | needsPosek _ floor _ _ =>
            simp [ScopedVerdict.floorRuling] at h_vf; subst h_vf
            exact ⟨iss, List.mem_append_left _ hiss⟩
        · -- derabanan, doraisa -> doraisa (comes from v)
          simp [Ruling.combine] at ht; subst ht
          cases v with
          | notApplicable _ _ => simp [ScopedVerdict.floorRuling] at h_vf
          | applies iss tier _ =>
            simp [ScopedVerdict.floorRuling] at h_vf; subst h_vf
            exact ⟨iss, List.mem_append_right _ (by simp)⟩
          | needsPosek iss floor _ _ =>
            simp [ScopedVerdict.floorRuling] at h_vf; subst h_vf
            exact ⟨iss, List.mem_append_right _ (by simp)⟩
        · -- derabanan, derabanan -> derabanan
          simp [Ruling.combine] at ht; subst ht
          rcases h_acc .derabanan h_ar with ⟨iss, hiss⟩
          cases v with
          | notApplicable _ _ => simp [ScopedVerdict.floorRuling] at h_vf
          | applies _ _ _ => exact ⟨iss, List.mem_append_left _ hiss⟩
          | needsPosek _ floor _ _ =>
            simp [ScopedVerdict.floorRuling] at h_vf; subst h_vf
            exact ⟨iss, List.mem_append_left _ hiss⟩

/-- **Structural Consistency Invariant:** Whenever `combineVerdicts` returns an
`.assur t` ruling, `activeIssurim` is guaranteed to contain at least one
`IssurId` at tier `t` (no orphaned prohibition rulings without an active *issur*). -/
theorem combineVerdicts_assur_has_activeIssur
    (vs : List ScopedVerdict) (t : NormTier)
    (h_assur : (combineVerdicts vs).ruling = .assur t) :
    ∃ iss, (iss, t) ∈ (combineVerdicts vs).activeIssurim :=
  foldl_activeIssurim_consistent _ vs (fun _ h => by cases h) t h_assur

/-! ### Dispute-Driven Resolution (*L'Kuli Alma* vs. Active *Machlokes* Axes)

Instead of polling every *Posek* in history (`O(N poskim)`), queries return a
uniform `HalachicResolution` whose `positions` list has:
- **1 unconditional entry (`conditions = []`, `activeDisputes = []`)** whenever
  no dispute affects the scenario (*L'Kuli Alma* — zero *Posek*-list bloat!), or
- **1 entry per active-dispute side** anchored only by the canonical *Poskim*
  for the specific dispute(s) that actually alter the outcome. -/

/-- Metadata & canonical anchor *Poskim* for a single atomic *machlokes* axis.
Extensible by string ID/metadata so new Simanim never edit `Core.lean`. -/
structure DisputeMeta where
  id : String                 -- e.g. "YD87:6.maleAnimalMilk"
  title : String              -- e.g. "Male Animal Milk (Chalav Zachar)"
  source : String             -- e.g. "SA & Rema YD 87:6"
  trueLabel : String          -- meaning when axis = true
  trueAnchors : List String   -- canonical Poskim holding true
  falseLabel : String         -- meaning when axis = false
  falseAnchors : List String  -- canonical Poskim holding false
  deriving DecidableEq, Repr

/-- One chosen side (`true` or `false`) of an active *machlokes*. -/
structure DisputeSide where
  dispute : DisputeMeta
  setting : Bool
  deriving DecidableEq, Repr

def DisputeSide.label (s : DisputeSide) : String :=
  if s.setting then s.dispute.trueLabel else s.dispute.falseLabel

def DisputeSide.anchors (s : DisputeSide) : List String :=
  if s.setting then s.dispute.trueAnchors else s.dispute.falseAnchors

/-- One distinct halachic position in a scenario's resolution:
- `assumptions = []` means this ruling holds **unconditionally (*L'Kuli Alma*)**.
- `assumptions ≠ []` lists the exact *shita* premise(s) under which `result` holds. -/
structure HalachicPosition where
  assumptions : List DisputeSide
  result : PsakResult
  deriving DecidableEq, Repr

/-- Uniform, single-source-of-truth halachic resolution:
Stores ONLY `positions : List HalachicPosition` (no redundant header field that
could drift out of sync!).
- *L'Kuli Alma* = a 1-element list whose `assumptions = []`.
- *Machlokes* = one entry per active-dispute side with its canonical anchors & receipts. -/
structure HalachicResolution where
  positions : List HalachicPosition
  deriving DecidableEq, Repr

/-- Derived table-header summary: all distinct active *machlokes* axes referenced
across `res.positions` (empty iff *L'Kuli Alma*). -/
def HalachicResolution.activeDisputes (res : HalachicResolution) : List DisputeMeta :=
  (res.positions.flatMap (fun p => p.assumptions.map (fun s => s.dispute))).eraseDups

/-- True iff there is a single unconditional ruling (`assumptions = []`). -/
def HalachicResolution.isKuliAlma (res : HalachicResolution) : Bool :=
  match res.positions with
  | [p] => p.assumptions.isEmpty
  | _   => false

/-- Recursively expands a list of active boolean dispute axes into one
`HalachicPosition` per assignment (1 unconditional position when `rem = []`). -/
def expandDisputes {Cfg : Type}
    (evalCfg : Cfg → PsakResult)
    (rem : List (DisputeMeta × (Cfg → Bool → Cfg)))
    (cfg : Cfg)
    (assumps : List DisputeSide) : List HalachicPosition :=
  match rem with
  | [] => [⟨assumps, evalCfg cfg⟩]
  | (dm, setter) :: rest =>
    expandDisputes evalCfg rest (setter cfg true) (assumps ++ [⟨dm, true⟩]) ++
    expandDisputes evalCfg rest (setter cfg false) (assumps ++ [⟨dm, false⟩])

/-- Observable halachic outcome key for dispute sensitivity analysis:
captures BOTH the formal `ruling` AND any open `posekBoundaries`, so a
dispute that splits formal `ASSUR` vs. `needsPosek` is never misclassified
as *L'Kuli Alma*. -/
def PsakResult.outcomeKey (res : PsakResult) : Ruling × List PosekBoundary :=
  (res.ruling, res.posekBoundaries)

/-- Generic builder over an arbitrary finite list of boolean dispute axes (`axes`),
an initial base configuration `baseCfg`, and an evaluator `evalCfg`:
1. Detects which axes are **sensitive** across the full configuration space `allConfigs`
   (i.e. flipping that axis changes `ruling` or `posekBoundaries` for at least one
   assignment of the other axes).
2. Expands ONLY the sensitive axes, producing 1 unconditional position when
   zero axes are sensitive, or $2^k$ positions for $k$ active disputes. -/
def buildDisputeResolution {Cfg : Type}
    (axes : List (DisputeMeta × (Cfg → Bool → Cfg)))
    (allConfigs : List Cfg)
    (baseCfg : Cfg)
    (evalCfg : Cfg → PsakResult) : HalachicResolution :=
  let isSensitive (setter : Cfg → Bool → Cfg) : Bool :=
    allConfigs.any (fun c =>
      (evalCfg (setter c true)).outcomeKey != (evalCfg (setter c false)).outcomeKey)
  let activePairs := axes.filter (fun p => isSensitive p.2)
  { positions := expandDisputes evalCfg activePairs baseCfg [] }

/-- Helper lemma: `expandDisputes` always produces a non-empty list of positions. -/
private theorem expandDisputes_nonempty {Cfg : Type}
    (evalCfg : Cfg → PsakResult)
    (rem : List (DisputeMeta × (Cfg → Bool → Cfg)))
    (cfg : Cfg)
    (assumps : List DisputeSide) :
    expandDisputes evalCfg rem cfg assumps ≠ [] := by
  induction rem generalizing cfg assumps with
  | nil => simp [expandDisputes]
  | cons p rest ih =>
    rcases p with ⟨dm, setter⟩
    simp only [expandDisputes, ne_eq, List.append_eq_nil_iff, not_and]
    intro h
    exact absurd h (ih _ _)

/-- Helper lemma: `expandDisputes` produces an unconditional singleton `[⟨[], _⟩]`
only when `rem = []` (since any non-empty `rem` produces at least 2 positions). -/
private theorem expandDisputes_length {Cfg : Type}
    (evalCfg : Cfg → PsakResult)
    (rem : List (DisputeMeta × (Cfg → Bool → Cfg)))
    (cfg : Cfg)
    (assumps : List DisputeSide) :
    (expandDisputes evalCfg rem cfg assumps).length = 2 ^ rem.length := by
  induction rem generalizing cfg assumps with
  | nil => simp [expandDisputes]
  | cons p rest ih =>
    rcases p with ⟨dm, setter⟩
    simp only [expandDisputes, List.length_append, ih, List.length_cons, Nat.pow_succ]
    omega

/-- **Non-Emptiness Theorem:** `buildDisputeResolution` ALWAYS returns at least
one halachic position (never an empty ruling list). -/
theorem buildDisputeResolution_nonempty {Cfg : Type}
    (axes : List (DisputeMeta × (Cfg → Bool → Cfg)))
    (allConfigs : List Cfg)
    (baseCfg : Cfg)
    (evalCfg : Cfg → PsakResult) :
    (buildDisputeResolution axes allConfigs baseCfg evalCfg).positions ≠ [] :=
  expandDisputes_nonempty evalCfg _ baseCfg []

/-- **Unconditional *L'Kuli Alma* Structural Theorem:** `isKuliAlma = true`
if and only if zero axes are sensitive, in which case `positions` is the
unconditional singleton `[⟨[], evalCfg baseCfg⟩]`. -/
theorem buildDisputeResolution_kuliAlma_iff_no_sensitive {Cfg : Type}
    (axes : List (DisputeMeta × (Cfg → Bool → Cfg)))
    (allConfigs : List Cfg)
    (baseCfg : Cfg)
    (evalCfg : Cfg → PsakResult) :
    (buildDisputeResolution axes allConfigs baseCfg evalCfg).isKuliAlma = true ↔
      axes.filter (fun p =>
        allConfigs.any (fun c =>
          (evalCfg (p.2 c true)).outcomeKey != (evalCfg (p.2 c false)).outcomeKey)) = [] := by
  unfold buildDisputeResolution HalachicResolution.isKuliAlma
  dsimp only
  cases h_act : axes.filter (fun p =>
    allConfigs.any (fun c =>
      (evalCfg (p.2 c true)).outcomeKey != (evalCfg (p.2 c false)).outcomeKey)) with
  | nil =>
    simp [expandDisputes]
  | cons p rest =>
    constructor
    · intro h_ka
      have hlen : (expandDisputes evalCfg (p :: rest) baseCfg []).length = 2 ^ (rest.length + 1) := by
        simpa [List.length_cons] using expandDisputes_length evalCfg (p :: rest) baseCfg []
      have hge2 : 2 ≤ (expandDisputes evalCfg (p :: rest) baseCfg []).length := by
        rw [hlen]
        have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by omega)
        rw [Nat.pow_succ]
        omega
      cases h_exp : expandDisputes evalCfg (p :: rest) baseCfg [] with
      | nil => rw [h_exp] at hge2; simp at hge2
      | cons a l =>
        cases l with
        | nil => rw [h_exp] at hge2; simp at hge2
        | cons b l' => simp [h_exp] at h_ka
    · intro h_nil
      cases h_nil

theorem buildDisputeResolution_kuliAlma_singleton {Cfg : Type}
    (axes : List (DisputeMeta × (Cfg → Bool → Cfg)))
    (allConfigs : List Cfg)
    (baseCfg : Cfg)
    (evalCfg : Cfg → PsakResult)
    (h_kuli : (buildDisputeResolution axes allConfigs baseCfg evalCfg).isKuliAlma = true) :
    (buildDisputeResolution axes allConfigs baseCfg evalCfg).positions =
      [⟨[], evalCfg baseCfg⟩] := by
  have h_nil := (buildDisputeResolution_kuliAlma_iff_no_sensitive axes allConfigs baseCfg evalCfg).mp h_kuli
  unfold buildDisputeResolution
  simp [h_nil, expandDisputes]

/-! ## 3. Epistemic States & Generic *Sfek Sfeika* (Shach YD 110) -/

/-- Epistemic status of a factual or halachic proposition. -/
inductive Epistemic where
  | vadaiTrue
  | vadaiFalse
  | safek
  deriving DecidableEq, Repr

/-- A single doubt branch parameterized over an extensible `Ground` type
(so each tractate/Siman defines its own grounds without modifying `Core`). -/
structure SafekBranch (Ground : Type) where
  label : String
  status : Epistemic
  ground : Ground
  resolvesToMutar : Bool
  deriving DecidableEq, Repr

/-- Constructive proof witness that two doubts form a halachically valid
*Sfek Sfeika* under *Shach* YD 110:
- Both doubts are genuinely unresolved (`status = .safek`).
- Each lenient branch suffices independently to permit.
- Distinct grounds (`ground₁ ≠ ground₂`, forbidding *Shem Echad*).
- Coherent / non-contradictory (`branchesCoherent = true`, forbidding *Trei d'Satrei Ahadei*).
- Not trivially verifiable beforehand (`easilyCheckableBeforehand = false`, *Ein Efshar L'varer*). -/
structure SfekSfeikaWitness
    (Ground : Type)
    (easilyCheckableBeforehand : Bool)
    (branchesCoherent : Bool) where
  safek1 : SafekBranch Ground
  safek2 : SafekBranch Ground
  h_s1_safek : safek1.status = .safek
  h_s2_safek : safek2.status = .safek
  h_s1_permits : safek1.resolvesToMutar = true
  h_s2_permits : safek2.resolvesToMutar = true
  h_distinct_grounds : safek1.ground ≠ safek2.ground
  h_coherent : branchesCoherent = true
  h_not_checkable : easilyCheckableBeforehand = false

/-- Shach YD 110 Invariant 1 (*Efshar L'varer*). -/
theorem efshar_levarer_blocks_sfek_sfeika
    {G : Type} {coh : Bool}
    (w : SfekSfeikaWitness G true coh) : False := by
  cases w.h_not_checkable

/-- Shach YD 110 Invariant 2 (*Shem Echad*). -/
theorem shem_echad_blocks_sfek_sfeika
    {G : Type} {chk coh : Bool}
    (w : SfekSfeikaWitness G chk coh)
    (h_same : w.safek1.ground = w.safek2.ground) : False :=
  w.h_distinct_grounds h_same

/-- Shach YD 110 Invariant 3 (*Trei d'Satrei Ahadei* — mutually contradictory doubts). -/
theorem satrei_ahadei_blocks_sfek_sfeika
    {G : Type} {chk : Bool}
    (w : SfekSfeikaWitness G chk false) : False := by
  cases w.h_coherent

/-- Shach YD 110 Invariant 4: A certainty (`vadaiFalse`) collapses the *Sfek Sfeika*. -/
theorem vadai_branch_blocks_sfek_sfeika
    {G : Type} {chk coh : Bool}
    (w : SfekSfeikaWitness G chk coh)
    (h_vadai : w.safek1.status = .vadaiFalse) : False := by
  rw [w.h_s1_safek] at h_vadai
  nomatch h_vadai

/-! ### Level-3 *Lomdus* Preview: *Sfek Sfeika* as *Rov* (Outcome-Space Derivation)

Under the *Shach* / *R' Shimon Shkop* (*Sha'arei Yosher*) explanation of *Sfek Sfeika*
as a form of *Rov* (majority):
- Two **independent** doubts generate 4 equally weighted epistemic worlds `(b1, b2) : Bool × Bool`.
  If `b1 = true` permits OR `b2 = true` permits, then **3 of 4 worlds** are permitted
  (`permitted > forbidden`, a strict majority!).
- Two doubts of the **same ground** (*Shem Echad*, so `b2 = b1`) collapse to the 2 diagonal
  worlds `(true, true)` and `(false, false)`: **1 permitted vs. 1 forbidden** — NO majority!
-/

/-- All 4 epistemic worlds for two independent boolean propositions. -/
def independentWorlds : List (Bool × Bool) :=
  [(true, true), (true, false), (false, true), (false, false)]

/-- The 2 collapsed epistemic worlds when both doubts share the exact same underlying fact (*Shem Echad*). -/
def sameGroundWorlds : List (Bool × Bool) :=
  [(true, true), (false, false)]

/-- Count of worlds where at least one lenient branch holds (`b1 || b2`). -/
def countPermittedWorlds (worlds : List (Bool × Bool)) : Nat :=
  (worlds.filter (fun p => p.1 || p.2)).length

/-- Count of worlds where neither lenient branch holds (`!(b1 || b2)`). -/
def countForbiddenWorlds (worlds : List (Bool × Bool)) : Nat :=
  (worlds.filter (fun p => !(p.1 || p.2))).length

/-- **Lomdus Theorem (*Sfek Sfeika M'Ta'am Rov*):**
Independent doubts yield a strict majority of permitted worlds (3 > 1),
whereas *Shem Echad* yields a 1-to-1 tie (no majority)! -/
theorem sfek_sfeika_rov_vs_shem_echad :
    countPermittedWorlds independentWorlds > countForbiddenWorlds independentWorlds ∧
    ¬ (countPermittedWorlds sameGroundWorlds > countForbiddenWorlds sameGroundWorlds) := by
  decide

/-! ## 4. Parameterized Meta-Halachic Rules & Cross-Torah Principles -/

/-- Meta-halachic rule resolving an unresolved single doubt in a *D'Oraisa* law. -/
class SafekDoraisaRule where
  onSafekDoraisa : Ruling

/-- Meta-halachic rule resolving an unresolved single doubt in a *D'Rabbanan* law. -/
class SafekDerabananRule where
  onSafekDerabanan : Ruling

/-- Standard Talmudic canon (Beitzah 3b): *Safek D'Oraisa L'Chumra*. -/
@[instance_reducible]
def safekDoraisaLechumra : SafekDoraisaRule :=
  { onSafekDoraisa := .assur .doraisa }

/-- Standard Talmudic canon (Beitzah 3b): *Safek D'Rabbanan L'Kula*. -/
@[instance_reducible]
def safekDerabananLekula : SafekDerabananRule :=
  { onSafekDerabanan := .mutar }

/-- Resolve a single unresolved doubt according to its normative tier. -/
def resolveSingleSafek
    [dOr : SafekDoraisaRule]
    [dRab : SafekDerabananRule]
    (tier : NormTier) : Ruling :=
  match tier with
  | .doraisa => dOr.onSafekDoraisa
  | .derabanan => dRab.onSafekDerabanan

/-- Parameterized meta-rule: Does *Mar'is Ayin* apply when the resembled case is
only *Assur D'Rabbanan*? (Rema YD 87:3 holds `false`: *ein mar'is ayin b'derabanan*.) -/
class MarisAyinOnDerabananRule where
  appliesOnDerabanan : Bool

/-- Standard Rema YD 87:3 rule: *Ein Mar'is Ayin b'Derabanan*. -/
scoped instance instEinMarisAyinBderabanan : MarisAyinOnDerabananRule := ⟨false⟩

/-- General rule of *Mar'is Ayin* (shared across YD 66:9 fish blood, Rema YD 87:3
almond milk, YD 87:4 human milk, etc.):
- `resembledRuling`: what the dish looks like to an onlooker.
- `hasHeker`: whether a visible distinguishing marker is present.
- `hekerEffective`: whether Chazal accepted a *heker* for this case (e.g., `true`
  for almonds in YD 87:3 and fish scales in YD 66:9; `false` for human milk in YD 87:4). -/
def applyMarisAyin
    [maRule : MarisAyinOnDerabananRule]
    (baseRuling : Ruling)
    (resembledRuling : Option Ruling)
    (hasHeker : Bool)
    (hekerEffective : Bool := true) : Ruling :=
  match baseRuling with
  | .assur tier => .assur tier
  | .mutar =>
    let triggered : Bool :=
      match resembledRuling with
      | some (.assur .doraisa) => true
      | some (.assur .derabanan) => maRule.appliesOnDerabanan
      | _ => false
    if triggered then
      if hasHeker && hekerEffective then .mutar else .assur .derabanan
    else
      .mutar

/-- Universal theorem: Under *Ein Mar'is Ayin b'Derabanan* (`false`),
resembling a *D'Rabbanan* case never triggers *Mar'is Ayin*. -/
theorem no_maris_ayin_on_derabanan
    [maRule : MarisAyinOnDerabananRule]
    (h_ein : maRule.appliesOnDerabanan = false)
    (hasHeker hekerEffective : Bool) :
    applyMarisAyin .mutar (some (.assur .derabanan)) hasHeker hekerEffective = .mutar := by
  simp [applyMarisAyin, h_ein]

/-- Universal theorem: When a *heker* is accepted (`hekerEffective = true`) and
present (`hasHeker = true`), *Mar'is Ayin* is always resolved. -/
theorem effective_heker_resolves_maris_ayin
    [MarisAyinOnDerabananRule]
    (resembled : Option Ruling) :
    applyMarisAyin .mutar resembled true true = .mutar := by
  cases resembled with
  | none => rfl
  | some r =>
    cases r with
    | mutar => rfl
    | assur t =>
      cases t <;> simp [applyMarisAyin]

/-! ## 5. Exact Arithmetic *Bitul b'Shishim*, *Davar HaMa'amid* & *Zeh V'Zeh Gorem* -/

/-- Exact 60x volume nullification predicate (*Bitul b'Shishim*):
true iff there is zero forbidden volume OR `permittedVol ≥ 60 * forbiddenVol`.
Using exact `Nat` units avoids floating-point bugs and enables arithmetic proofs. -/
def hasSixtyFold (permittedVol forbiddenVol : Nat) : Bool :=
  (forbiddenVol == 0) || decide (permittedVol ≥ 60 * forbiddenVol)

/-- Exact arithmetic theorem: Adding more permitted volume can never break 60x nullification. -/
theorem adding_permitted_preserves_sixty_fold
    (perm extra forb : Nat)
    (h : hasSixtyFold perm forb = true) :
    hasSixtyFold (perm + extra) forb = true := by
  unfold hasSixtyFold at *
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  cases h with
  | inl h0 => exact Or.inl h0
  | inr hge => exact Or.inr (by omega)

/-- Exact arithmetic theorem: 60× ratio is strictly violated whenever
`0 < forbiddenVol` and `permittedVol < 60 * forbiddenVol`. -/
theorem below_sixty_fold_fails_bitul
    (perm forb : Nat)
    (h_pos : 0 < forb)
    (h_lt : perm < 60 * forb) :
    hasSixtyFold perm forb = false := by
  unfold hasSixtyFold
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
  constructor <;> omega

/-- Universal *Davar HaMa'amid* + *Zeh V'Zeh Gorem* evaluator using exact volumes:
- If `forbiddenVol = 0`, nothing forbidden is present → `.mutar`.
- If an intrinsically forbidden agent (`agentIsIntrinsicallyAssur = true`) is the
  **sole** active coagulant (`isActiveMaamid = true`, `hasPermittedCoagulantAlso = false`),
  it is NEVER nullified, even in 1000× volume (*Davar HaMa'amid Lo Batel*).
- If a permitted coagulant also acts (*Zeh V'Zeh Gorem*, Rema YD 87:11), standard
  60× *bitul* is restored! -/
def applyMaamidAndBitul
    (agentIsIntrinsicallyAssur : Bool)
    (isActiveMaamid : Bool)
    (hasPermittedCoagulantAlso : Bool)
    (permittedVol forbiddenVol : Nat)
    (tierIfForbidden : NormTier) : Ruling :=
  if forbiddenVol == 0 then
    .mutar
  else if agentIsIntrinsicallyAssur && isActiveMaamid && (!hasPermittedCoagulantAlso) then
    .assur tierIfForbidden
  else if hasSixtyFold permittedVol forbiddenVol then
    .mutar
  else
    .assur tierIfForbidden

/-- Universal theorem (*Davar HaMa'amid Lo Batel*): Any non-zero intrinsically
forbidden sole coagulant forbids even when `permittedVol = 1000 * forbiddenVol` (or ANY volume!). -/
theorem sole_assur_maamid_never_nullified
    (perm forb : Nat) (h_pos : 0 < forb) (t : NormTier) :
    applyMaamidAndBitul true true false perm forb t = .assur t := by
  unfold applyMaamidAndBitul
  have h_ne : (forb == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  simp [h_ne]

/-- Universal theorem (*Zeh V'Zeh Gorem*, Rema YD 87:11): When a permitted
coagulant acts alongside the forbidden one and `perm ≥ 60 * forb`, nullification succeeds. -/
theorem zeh_vezeh_gorem_restores_bitul
    (isAssur isMaamid : Bool)
    (perm forb : Nat)
    (h_60 : perm ≥ 60 * forb)
    (t : NormTier) :
    applyMaamidAndBitul isAssur isMaamid true perm forb t = .mutar := by
  unfold applyMaamidAndBitul
  by_cases h0 : forb = 0
  · simp [h0]
  · have h_ne : (forb == 0) = false := by simp [h0]
    have h_sf : hasSixtyFold perm forb = true := by
      unfold hasSixtyFold
      simp [h_60]
    simp [h_ne, h_sf]

/-- Universal theorem (Kosher *Ma'amid*, YD 87:11): A coagulant that is NOT
intrinsically forbidden (e.g., kosher slaughtered stomach skin) IS nullified
in 60× even as the sole coagulant. -/
theorem kosher_maamid_nullified_in_60x
    (isMaamid hasPermitted : Bool)
    (perm forb : Nat)
    (h_60 : perm ≥ 60 * forb)
    (t : NormTier) :
    applyMaamidAndBitul false isMaamid hasPermitted perm forb t = .mutar := by
  unfold applyMaamidAndBitul
  by_cases h0 : forb = 0
  · simp [h0]
  · have h_ne : (forb == 0) = false := by simp [h0]
    have h_sf : hasSixtyFold perm forb = true := by
      unfold hasSixtyFold
      simp [h_60]
    simp [h_ne, h_sf]

end HalachaLib
