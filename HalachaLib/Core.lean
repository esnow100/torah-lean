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

/-- A named canonical halachic profile (*shita* / *minhag*, e.g. Mechaber/Sefard,
Rema/Ashkenaz, Shach, Rambam/Rif) defining a coherent valuation across all
modeled *machlokes* axes so synthetic cross-shita combinations can be filtered
or labeled in multi-Siman resolutions. -/
structure HalachicProfile where
  name : String
  valuation : String → Bool

/-- True iff `pos`'s dispute assumptions are all satisfied by `prof`. -/
def HalachicPosition.matchesProfile (prof : HalachicProfile) (pos : HalachicPosition) : Bool :=
  pos.assumptions.all (fun side => prof.valuation side.dispute.id == side.setting)

/-- Return the names of all canonical profiles from `profiles` that match `pos`. -/
def HalachicPosition.matchingProfiles (profiles : List HalachicProfile) (pos : HalachicPosition) : List String :=
  (profiles.filter (fun p => pos.matchesProfile p)).map (·.name)

/-- Filter a `HalachicResolution` to positions held by at least one canonical profile
(unconditional *L'Kuli Alma* positions are always retained). -/
def HalachicResolution.canonicalPositions
    (profiles : List HalachicProfile) (res : HalachicResolution) : List HalachicPosition :=
  res.positions.filter (fun pos =>
    pos.assumptions.isEmpty || profiles.any (fun p => pos.matchesProfile p))

/-- Observable halachic outcome key for dispute sensitivity analysis:
captures BOTH the formal `ruling` AND any open `posekBoundaries`, so a
dispute that splits formal `ASSUR` vs. `needsPosek` is never misclassified
as *L'Kuli Alma*. -/
def PsakResult.outcomeKey (res : PsakResult) : Ruling × List PosekBoundary :=
  (res.ruling, res.posekBoundaries)

/-- Helper: `combineStep`'s `outcomeKey` depends ONLY on `acc.outcomeKey` and `v`
(never on `receipts` or `activeIssurim`), enabling exact stepwise simplification. -/
theorem combineStep_congr_outcomeKey
    (acc1 acc2 : PsakResult) (v : ScopedVerdict)
    (h : acc1.outcomeKey = acc2.outcomeKey) :
    (combineStep acc1 v).outcomeKey = (combineStep acc2 v).outcomeKey := by
  have hr : acc1.ruling = acc2.ruling := congrArg Prod.fst h
  have hb : acc1.posekBoundaries = acc2.posekBoundaries := congrArg Prod.snd h
  cases v <;> simp [combineStep, PsakResult.outcomeKey, hr, hb]

/-! ### Trace-Guided `DisputeTree` Monad (Eliminates $O(N \cdot 2^N)$ `allConfigs` Scanning)

Instead of pre-enumerating all $2^N$ global *shita* configurations upfront,
evaluators in `DisputeTree α` only branch on a `DisputeMeta` when control flow
actually consults that dispute. Unread disputes incur $O(1)$ cost, making
multi-Siman composition scale with the number of *active* disputes $k$ in a
given scenario rather than total library disputes $N$. -/

/-- Trace-guided decision tree over halachic *machlokes* (dispute) axes. -/
inductive DisputeTree (α : Type) where
  | leaf (val : α)
  | branch (dispute : DisputeMeta) (onTrue : DisputeTree α) (onFalse : DisputeTree α)
  deriving DecidableEq, Repr

/-- Query a single halachic *machlokes* axis lazily inside `DisputeTree`. -/
def DisputeTree.ask (d : DisputeMeta) : DisputeTree Bool :=
  .branch d (.leaf true) (.leaf false)

/-- Functor map over a `DisputeTree`. -/
def DisputeTree.map {α β : Type} (f : α → β) : DisputeTree α → DisputeTree β
  | .leaf a => .leaf (f a)
  | .branch d t e => .branch d (t.map f) (e.map f)

/-- Monadic bind over a `DisputeTree`. -/
def DisputeTree.bind {α β : Type} : DisputeTree α → (α → DisputeTree β) → DisputeTree β
  | .leaf a, f => f a
  | .branch d t e, f => .branch d (t.bind f) (e.bind f)

instance : Monad DisputeTree where
  pure := DisputeTree.leaf
  bind := DisputeTree.bind

/-- Number of internal *machlokes* decision nodes in a `DisputeTree` (`0` iff pure leaf). -/
def DisputeTree.branchCount {α : Type} : DisputeTree α → Nat
  | .leaf _ => 0
  | .branch _ t e => 1 + t.branchCount + e.branchCount

/-- Semantics of a `DisputeTree`: evaluate under any valuation `v : String → Bool`
mapping each `DisputeMeta.id` to its chosen boolean setting. -/
def DisputeTree.eval {α : Type} (v : String → Bool) : DisputeTree α → α
  | .leaf a => a
  | .branch d t e => if v d.id then t.eval v else e.eval v

@[simp] theorem DisputeTree.eval_leaf {α : Type} (v : String → Bool) (a : α) :
    (DisputeTree.leaf a).eval v = a := rfl

@[simp] theorem DisputeTree.eval_branch {α : Type} (v : String → Bool)
    (d : DisputeMeta) (t e : DisputeTree α) :
    (DisputeTree.branch d t e).eval v = if v d.id then t.eval v else e.eval v := rfl

@[simp] theorem DisputeTree.eval_ask (v : String → Bool) (d : DisputeMeta) :
    (DisputeTree.ask d).eval v = v d.id := by
  unfold DisputeTree.ask
  cases h : v d.id <;> simp [h]

@[simp] theorem DisputeTree.eval_map {α β : Type} (v : String → Bool) (f : α → β)
    (t : DisputeTree α) :
    (t.map f).eval v = f (t.eval v) := by
  induction t with
  | leaf a => rfl
  | branch d l r ihl ihr =>
    simp only [DisputeTree.map, DisputeTree.eval_branch]
    cases v d.id <;> simp [ihl, ihr]

@[simp] theorem DisputeTree.eval_bind {α β : Type} (v : String → Bool)
    (t : DisputeTree α) (f : α → DisputeTree β) :
    (t.bind f).eval v = (f (t.eval v)).eval v := by
  induction t with
  | leaf a => rfl
  | branch d l r ihl ihr =>
    simp only [DisputeTree.bind, DisputeTree.eval_branch]
    cases v d.id <;> simp [ihl, ihr]

@[simp] theorem DisputeTree.eval_pure {α : Type} (v : String → Bool) (a : α) :
    (pure a : DisputeTree α).eval v = a := rfl

/-- Lookup a previously decided dispute ID along the current tree path. -/
def lookupDispute (id : String) : List (String × Bool) → Option Bool
  | [] => none
  | (k, b) :: rest => if k == id then some b else lookupDispute id rest

private theorem lookupDispute_sound (v : String → Bool) (env : List (String × Bool))
    (h_env : ∀ p, p ∈ env → v p.1 = p.2) (id : String) (b : Bool)
    (h_lu : lookupDispute id env = some b) :
    v id = b := by
  induction env with
  | nil => simp [lookupDispute] at h_lu
  | cons hd tl ih =>
    rcases hd with ⟨k, b0⟩
    simp only [lookupDispute] at h_lu
    by_cases hk : (k == id) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h_lu
      have h_eq : k = id := beq_iff_eq.mp hk
      subst h_eq
      subst h_lu
      exact h_env (k, b0) (List.mem_cons_self ..)
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h_lu
      exact ih (fun p hp => h_env p (List.mem_cons_of_mem _ hp)) h_lu

/-- Eliminate repeated or inconsistent queries of the same `DisputeMeta.id`
along any root-to-leaf path, tracking prior branch assignments in `env`. -/
def DisputeTree.pruneWith {α : Type} (env : List (String × Bool)) :
    DisputeTree α → DisputeTree α
  | .leaf a => .leaf a
  | .branch d t e =>
    match lookupDispute d.id env with
    | some true  => t.pruneWith env
    | some false => e.pruneWith env
    | none       =>
      .branch d
        (t.pruneWith ((d.id, true) :: env))
        (e.pruneWith ((d.id, false) :: env))

/-- Soundness of path-consistency pruning: for any valuation consistent with `env`,
`pruneWith env` preserves `eval` identically. -/
theorem DisputeTree.pruneWith_eval {α : Type} (v : String → Bool)
    (env : List (String × Bool)) (h_env : ∀ p, p ∈ env → v p.1 = p.2)
    (t : DisputeTree α) :
    (t.pruneWith env).eval v = t.eval v := by
  induction t generalizing env with
  | leaf a => rfl
  | branch d l r ihl ihr =>
    unfold DisputeTree.pruneWith
    cases h_lu : lookupDispute d.id env with
    | some b =>
      have hv : v d.id = b := lookupDispute_sound v env h_env d.id b h_lu
      cases b
      · simp [hv, ihr env h_env]
      · simp [hv, ihl env h_env]
    | none =>
      simp only [DisputeTree.eval_branch]
      cases hv : v d.id
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply ihr
        intro p hp
        cases List.mem_cons.mp hp with
        | inl h_eq => subst h_eq; exact hv
        | inr h_tl => exact h_env p h_tl
      · simp only [↓reduceIte]
        apply ihl
        intro p hp
        cases List.mem_cons.mp hp with
        | inl h_eq => subst h_eq; exact hv
        | inr h_tl => exact h_env p h_tl

/-- Structural equivalence of two `DisputeTree PsakResult` trees up to
`PsakResult.outcomeKey` (`ruling` and `posekBoundaries`). -/
def DisputeTree.sameOutcome : DisputeTree PsakResult → DisputeTree PsakResult → Bool
  | .leaf r1, .leaf r2 => r1.outcomeKey == r2.outcomeKey
  | .branch d1 t1 e1, .branch d2 t2 e2 =>
    d1.id == d2.id && t1.sameOutcome t2 && e1.sameOutcome e2
  | _, _ => false

theorem DisputeTree.sameOutcome_eval (t1 t2 : DisputeTree PsakResult)
    (h : t1.sameOutcome t2 = true) (v : String → Bool) :
    (t1.eval v).outcomeKey = (t2.eval v).outcomeKey := by
  induction t1 generalizing t2 with
  | leaf r1 =>
    cases t2 with
    | leaf r2 =>
      simp only [DisputeTree.sameOutcome, beq_iff_eq] at h
      exact h
    | branch _ _ _ => simp [DisputeTree.sameOutcome] at h
  | branch d1 l1 r1 ihl ihr =>
    cases t2 with
    | leaf _ => simp [DisputeTree.sameOutcome] at h
    | branch d2 l2 r2 =>
      simp only [DisputeTree.sameOutcome, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hid, hl⟩, hr⟩
      simp only [DisputeTree.eval_branch, hid]
      cases v d2.id
      · exact ihr r2 hr
      · exact ihl l2 hl

/-- Append citations from `ys` not already present in `xs`, preserving order. -/
def appendUniqueCitations (xs ys : List Citation) : List Citation :=
  xs ++ ys.filter (fun c => !xs.contains c)

/-- Merge two subtrees known to have identical `outcomeKey`s:
- When an upstream `.assur` short-circuited a downstream dispute and both sides
  share unanimous upstream receipts (`!shared.isEmpty` and `r1.ruling ≠ .mutar`),
  retain ONLY those shared receipts (no leaked one-sided downstream citations).
- When both sides agree on `.mutar` OR agree on an `.assur` for differently worded
  reasons (`shared.isEmpty`), retain the deduplicated union of both sides' receipts
  so a collapsed ruling NEVER ends up with zero citations! -/
def DisputeTree.mergeReceipts :
    DisputeTree PsakResult → DisputeTree PsakResult → DisputeTree PsakResult
  | .leaf r1, .leaf r2 =>
    let shared := r1.receipts.filter (fun c => r2.receipts.contains c)
    let merged :=
      if r1.ruling == .mutar || shared.isEmpty then
        appendUniqueCitations r1.receipts r2.receipts
      else
        shared
    let sharedIss := r1.activeIssurim.filter (fun x => r2.activeIssurim.contains x)
    let mergedIss :=
      if sharedIss.isEmpty then
        (r1.activeIssurim ++ r2.activeIssurim).eraseDups
      else
        sharedIss
    .leaf { r1 with activeIssurim := mergedIss, receipts := merged }
  | .branch d1 t1 e1, .branch _ t2 e2 =>
    .branch d1 (t1.mergeReceipts t2) (e1.mergeReceipts e2)
  | t1, _ => t1

theorem DisputeTree.mergeReceipts_eval_outcomeKey
    (t1 t2 : DisputeTree PsakResult) (v : String → Bool) :
    ((t1.mergeReceipts t2).eval v).outcomeKey = (t1.eval v).outcomeKey := by
  induction t1 generalizing t2 with
  | leaf r1 =>
    cases t2 with
    | leaf r2 => rfl
    | branch _ _ _ => rfl
  | branch d1 l1 r1 ihl ihr =>
    cases t2 with
    | leaf _ => rfl
    | branch _ l2 r2 =>
      simp only [DisputeTree.mergeReceipts, DisputeTree.eval_branch]
      cases v d1.id
      · exact ihr r2
      · exact ihl l2

/-- Bottom-up reduction collapsing any *machlokes* branch whose `true` and `false`
subtrees yield identical `outcomeKey`s (`ruling` and `posekBoundaries`), keeping
only shared citation receipts across both collapsed sides. -/
def DisputeTree.reduce : DisputeTree PsakResult → DisputeTree PsakResult
  | .leaf r => .leaf r
  | .branch d t e =>
    let t' := t.reduce
    let e' := e.reduce
    if t'.sameOutcome e' then t'.mergeReceipts e' else .branch d t' e'

theorem DisputeTree.reduce_eval_outcomeKey (v : String → Bool)
    (t : DisputeTree PsakResult) :
    (t.reduce.eval v).outcomeKey = (t.eval v).outcomeKey := by
  induction t with
  | leaf r => rfl
  | branch d l r ihl ihr =>
    simp only [DisputeTree.reduce, DisputeTree.eval_branch]
    cases h_same : l.reduce.sameOutcome r.reduce
    · simp only [Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_branch]
      cases v d.id
      · exact ihr
      · exact ihl
    · simp only [↓reduceIte]
      rw [DisputeTree.mergeReceipts_eval_outcomeKey]
      cases v d.id
      · rw [DisputeTree.sameOutcome_eval l.reduce r.reduce h_same v]
        exact ihr
      · exact ihl

/-- Full trace-guided simplification: prune duplicate/contradictory dispute
queries along each path, then collapse insensitive branches bottom-up. -/
def DisputeTree.simplify (t : DisputeTree PsakResult) : DisputeTree PsakResult :=
  (t.pruneWith []).reduce

/-- **Exact Simplification Soundness:** `simplify` preserves `outcomeKey`
(`ruling` and `posekBoundaries`) for EVERY possible valuation `v : String → Bool`. -/
theorem DisputeTree.simplify_eval_outcomeKey (v : String → Bool)
    (t : DisputeTree PsakResult) :
    (t.simplify.eval v).outcomeKey = (t.eval v).outcomeKey := by
  unfold DisputeTree.simplify
  rw [DisputeTree.reduce_eval_outcomeKey]
  rw [DisputeTree.pruneWith_eval v [] (fun _ h => by cases h)]

/-- Flatten a simplified `DisputeTree PsakResult` into minimal path-sensitive
`HalachicPosition`s (1 unconditional position when the tree is a `.leaf`). -/
def DisputeTree.toPositions (assumps : List DisputeSide) :
    DisputeTree PsakResult → List HalachicPosition
  | .leaf r => [⟨assumps, r⟩]
  | .branch d onTrue onFalse =>
    onTrue.toPositions (assumps ++ [⟨d, true⟩]) ++
    onFalse.toPositions (assumps ++ [⟨d, false⟩])

/-- Compile any `DisputeTree PsakResult` into a uniform `HalachicResolution`. -/
def DisputeTree.toResolution (t : DisputeTree PsakResult) : HalachicResolution :=
  { positions := t.simplify.toPositions [] }

private theorem DisputeTree.toPositions_nonempty (assumps : List DisputeSide)
    (t : DisputeTree PsakResult) :
    t.toPositions assumps ≠ [] := by
  induction t generalizing assumps with
  | leaf r => simp [DisputeTree.toPositions]
  | branch d l r ihl _ =>
    simp only [DisputeTree.toPositions, ne_eq, List.append_eq_nil_iff, not_and]
    intro h
    exact absurd h (ihl _)

private theorem DisputeTree.toPositions_length_pos (assumps : List DisputeSide)
    (t : DisputeTree PsakResult) :
    1 ≤ (t.toPositions assumps).length := by
  have hne := DisputeTree.toPositions_nonempty assumps t
  cases h : t.toPositions assumps with
  | nil => exact absurd h hne
  | cons _ _ => simp

/-- **Non-Emptiness Theorem:** `toResolution` ALWAYS returns at least one
halachic position (never an empty ruling list). -/
theorem DisputeTree.toResolution_nonempty (t : DisputeTree PsakResult) :
    t.toResolution.positions ≠ [] :=
  DisputeTree.toPositions_nonempty [] t.simplify

/-- **Unconditional *L'Kuli Alma* Characterization:** `t.toResolution.isKuliAlma = true`
if and only if `t.simplify` collapses to a single `.leaf r`. -/
theorem DisputeTree.toResolution_kuliAlma_iff_leaf (t : DisputeTree PsakResult) :
    t.toResolution.isKuliAlma = true ↔ ∃ r, t.simplify = .leaf r := by
  unfold DisputeTree.toResolution HalachicResolution.isKuliAlma
  cases hs : t.simplify with
  | leaf r =>
    simp [DisputeTree.toPositions]
  | branch d l r =>
    constructor
    · intro h_ka
      have hl : 1 ≤ (l.toPositions [⟨d, true⟩]).length :=
        DisputeTree.toPositions_length_pos _ l
      have hr : 1 ≤ (r.toPositions [⟨d, false⟩]).length :=
        DisputeTree.toPositions_length_pos _ r
      have hge2 : 2 ≤ ((DisputeTree.branch d l r).toPositions []).length := by
        simp only [DisputeTree.toPositions, List.length_append, List.nil_append]
        omega
      cases h_pos : (DisputeTree.branch d l r).toPositions [] with
      | nil => rw [h_pos] at hge2; simp at hge2
      | cons a rest =>
        cases rest with
        | nil => rw [h_pos] at hge2; simp at hge2
        | cons b rest' => simp [h_pos] at h_ka
    · intro ⟨_, h_eq⟩
      cases h_eq

/-- **Universal *L'Kuli Alma* Outcome Theorem (Arbitrary Library Size $N$):**
Whenever `t.toResolution.isKuliAlma = true`, BOTH `ruling` and `posekBoundaries`
(`outcomeKey`) are mathematically guaranteed to be IDENTICAL across EVERY
possible dispute valuation `v1, v2 : String → Bool` — without enumerating $2^N$
configurations! -/
theorem DisputeTree.toResolution_kuliAlma_universal_outcome
    (t : DisputeTree PsakResult)
    (h_kuli : t.toResolution.isKuliAlma = true)
    (v1 v2 : String → Bool) :
    (t.eval v1).outcomeKey = (t.eval v2).outcomeKey := by
  rcases (DisputeTree.toResolution_kuliAlma_iff_leaf t).mp h_kuli with ⟨r, h_leaf⟩
  rw [← DisputeTree.simplify_eval_outcomeKey v1 t,
      ← DisputeTree.simplify_eval_outcomeKey v2 t, h_leaf]
  rfl

/-- **Singleton *L'Kuli Alma* Theorem:** When `isKuliAlma = true`, `positions` is
an unconditional singleton `[⟨[], r⟩]` whose `outcomeKey` matches `t.eval v`
for every valuation `v`. -/
theorem DisputeTree.toResolution_kuliAlma_singleton
    (t : DisputeTree PsakResult)
    (h_kuli : t.toResolution.isKuliAlma = true) :
    ∃ r, t.toResolution.positions = [⟨[], r⟩] ∧
      ∀ v, r.outcomeKey = (t.eval v).outcomeKey := by
  rcases (DisputeTree.toResolution_kuliAlma_iff_leaf t).mp h_kuli with ⟨r, h_leaf⟩
  refine ⟨r, ?_, ?_⟩
  · simp [DisputeTree.toResolution, h_leaf, DisputeTree.toPositions]
  · intro v
    rw [← DisputeTree.simplify_eval_outcomeKey v t, h_leaf]
    rfl

/-- Compose a list of independent halachic module `DisputeTree ScopedVerdict`s
into one unified `DisputeTree PsakResult`, applying `.simplify` incrementally
at each fold step so once a *D'Oraisa* prohibition is established (without
new `PosekBoundary` splits), downstream irrelevant *machlokos* collapse
immediately instead of multiplying! -/
def combineVerdictTrees (vts : List (DisputeTree ScopedVerdict)) : DisputeTree PsakResult :=
  vts.foldl
    (fun accT vt => (accT.bind (fun acc => vt.map (combineStep acc))).simplify)
    (.leaf { ruling := .mutar
             activeIssurim := []
             posekBoundaries := []
             receipts := [] })

private theorem foldl_combineVerdictTrees_eval_outcomeKey
    (v : String → Bool)
    (accT : DisputeTree PsakResult)
    (acc0 : PsakResult)
    (h_acc : (accT.eval v).outcomeKey = acc0.outcomeKey)
    (vts : List (DisputeTree ScopedVerdict)) :
    ((vts.foldl (fun t vt => (t.bind (fun acc => vt.map (combineStep acc))).simplify) accT).eval v).outcomeKey =
    ((vts.map (·.eval v)).foldl combineStep acc0).outcomeKey := by
  induction vts generalizing accT acc0 with
  | nil => exact h_acc
  | cons vt rest ih =>
    simp only [List.foldl_cons, List.map_cons]
    apply ih
    rw [DisputeTree.simplify_eval_outcomeKey, DisputeTree.eval_bind, DisputeTree.eval_map]
    exact combineStep_congr_outcomeKey (accT.eval v) acc0 (vt.eval v) h_acc

/-- **Compositional Multi-Module Soundness Theorem:**
Stepwise-simplified `combineVerdictTrees` produces the EXACT same `outcomeKey`
(`ruling` and `posekBoundaries`) as evaluating each module under `v` and merging
via `combineVerdicts` — for EVERY valuation `v` and ANY number of modules! -/
theorem combineVerdictTrees_eval_outcomeKey
    (v : String → Bool)
    (vts : List (DisputeTree ScopedVerdict)) :
    ((combineVerdictTrees vts).eval v).outcomeKey =
    (combineVerdicts (vts.map (·.eval v))).outcomeKey :=
  foldl_combineVerdictTrees_eval_outcomeKey v _ _ rfl vts

/-- **Universal Multi-Module *D'Oraisa* Safety Theorem (for `DisputeTree`):**
If ANY module in `vts` produces a `.doraisa` floor ruling under `v`, then
`combineVerdictTrees vts` is guaranteed to rule `.assur .doraisa` under `v`. -/
theorem combineVerdictTrees_preserves_doraisa_floor
    (v : String → Bool)
    (vts : List (DisputeTree ScopedVerdict))
    (vt0 : DisputeTree ScopedVerdict)
    (h_mem : vt0 ∈ vts)
    (h_dor : (vt0.eval v).floorRuling = .assur .doraisa) :
    ((combineVerdictTrees vts).eval v).ruling = .assur .doraisa := by
  have h_key := congrArg Prod.fst (combineVerdictTrees_eval_outcomeKey v vts)
  dsimp only [PsakResult.outcomeKey] at h_key
  rw [h_key]
  exact combineVerdicts_preserves_doraisa_floor (vts.map (·.eval v)) (vt0.eval v)
    (List.mem_map_of_mem h_mem) h_dor

/-- **Stepwise Lattice Short-Circuiting Theorem:**
Once a *D'Oraisa* floor ruling is already established in a pure leaf `acc`,
combining a downstream disputed module (`branch d (.leaf vT) (.leaf vF)`) that
adds no `PosekBoundary` collapses IMMEDIATELY back to a pure leaf (`branchCount = 0`)
instead of branching! -/
theorem combineVerdictTrees_doraisa_short_circuits_branch
    (acc : PsakResult) (h_dor : acc.ruling = .assur .doraisa)
    (d : DisputeMeta) (vT vF : ScopedVerdict)
    (h_noB_T : ∀ iss f q c, vT ≠ .needsPosek iss f q c)
    (h_noB_F : ∀ iss f q c, vF ≠ .needsPosek iss f q c) :
    (((DisputeTree.leaf acc).bind
        (fun a => (DisputeTree.branch d (.leaf vT) (.leaf vF)).map (combineStep a))).simplify).branchCount = 0 := by
  have h_bT : (combineStep acc vT).posekBoundaries = acc.posekBoundaries := by
    cases vT with
    | notApplicable _ _ => rfl
    | applies _ _ _ => rfl
    | needsPosek iss f q c => exact False.elim (h_noB_T iss f q c rfl)
  have h_bF : (combineStep acc vF).posekBoundaries = acc.posekBoundaries := by
    cases vF with
    | notApplicable _ _ => rfl
    | applies _ _ _ => rfl
    | needsPosek iss f q c => exact False.elim (h_noB_F iss f q c rfl)
  have h_rT : (combineStep acc vT).ruling = .assur .doraisa := by
    simp [combineStep, h_dor, Ruling.combine_doraisa_left]
  have h_rF : (combineStep acc vF).ruling = .assur .doraisa := by
    simp [combineStep, h_dor, Ruling.combine_doraisa_left]
  have h_eq : (combineStep acc vT).outcomeKey = (combineStep acc vF).outcomeKey := by
    simp only [PsakResult.outcomeKey, h_rT, h_rF, h_bT, h_bF]
  simp only [DisputeTree.bind, DisputeTree.map, DisputeTree.simplify, DisputeTree.pruneWith,
             lookupDispute, DisputeTree.reduce, DisputeTree.sameOutcome, h_eq,
             beq_self_eq_true, ↓reduceIte, DisputeTree.mergeReceipts, DisputeTree.branchCount]

/-- Structural invariant: every leaf in a `DisputeTree PsakResult` carries at
least one citation receipt. -/
def DisputeTree.allLeavesHaveReceipts : DisputeTree PsakResult → Prop
  | .leaf r => r.receipts ≠ []
  | .branch _ t e => t.allLeavesHaveReceipts ∧ e.allLeavesHaveReceipts

private theorem appendUniqueCitations_ne_nil (xs ys : List Citation) (h : xs ≠ []) :
    appendUniqueCitations xs ys ≠ [] := by
  unfold appendUniqueCitations
  intro hnil
  exact h (List.append_eq_nil_iff.mp hnil).1

private theorem DisputeTree.mergeReceipts_preserves_receipts
    (t1 t2 : DisputeTree PsakResult)
    (h : t1.allLeavesHaveReceipts) :
    (t1.mergeReceipts t2).allLeavesHaveReceipts := by
  induction t1 generalizing t2 with
  | leaf r1 =>
    cases t2 with
    | leaf r2 =>
      unfold DisputeTree.mergeReceipts DisputeTree.allLeavesHaveReceipts
      dsimp only
      split
      · exact appendUniqueCitations_ne_nil r1.receipts r2.receipts h
      · rename_i h_else
        intro hnil
        rw [hnil] at h_else
        simp at h_else
    | branch _ _ _ => exact h
  | branch d1 l1 r1 ihl ihr =>
    cases t2 with
    | leaf _ => exact h
    | branch _ l2 r2 => exact ⟨ihl l2 h.1, ihr r2 h.2⟩

private theorem DisputeTree.pruneWith_preserves_receipts
    (env : List (String × Bool)) (t : DisputeTree PsakResult)
    (h : t.allLeavesHaveReceipts) :
    (t.pruneWith env).allLeavesHaveReceipts := by
  induction t generalizing env with
  | leaf r => exact h
  | branch d l r ihl ihr =>
    unfold DisputeTree.pruneWith
    cases lookupDispute d.id env with
    | some b =>
      cases b
      · exact ihr env h.2
      · exact ihl env h.1
    | none =>
      exact ⟨ihl _ h.1, ihr _ h.2⟩

private theorem DisputeTree.reduce_preserves_receipts
    (t : DisputeTree PsakResult)
    (h : t.allLeavesHaveReceipts) :
    t.reduce.allLeavesHaveReceipts := by
  induction t with
  | leaf r => exact h
  | branch d l r ihl ihr =>
    unfold DisputeTree.reduce
    dsimp only
    split
    · exact DisputeTree.mergeReceipts_preserves_receipts _ _ (ihl h.1)
    · exact ⟨ihl h.1, ihr h.2⟩

private theorem DisputeTree.simplify_preserves_receipts
    (t : DisputeTree PsakResult)
    (h : t.allLeavesHaveReceipts) :
    t.simplify.allLeavesHaveReceipts :=
  DisputeTree.reduce_preserves_receipts _ (DisputeTree.pruneWith_preserves_receipts [] t h)

private theorem DisputeTree.map_combineStep_has_receipts
    (acc : PsakResult) (vt : DisputeTree ScopedVerdict) :
    (vt.map (combineStep acc)).allLeavesHaveReceipts := by
  induction vt with
  | leaf v =>
    simp [DisputeTree.map, DisputeTree.allLeavesHaveReceipts, combineStep]
  | branch d l r ihl ihr =>
    exact ⟨ihl, ihr⟩

private theorem DisputeTree.bind_has_receipts
    (t : DisputeTree PsakResult) (f : PsakResult → DisputeTree PsakResult)
    (hf : ∀ a, (f a).allLeavesHaveReceipts) :
    (t.bind f).allLeavesHaveReceipts := by
  induction t with
  | leaf a => exact hf a
  | branch d l r ihl ihr => exact ⟨ihl, ihr⟩

private theorem DisputeTree.toPositions_preserves_receipts
    (assumps : List DisputeSide) (t : DisputeTree PsakResult)
    (h : t.allLeavesHaveReceipts) :
    ∀ p ∈ t.toPositions assumps, p.result.receipts ≠ [] := by
  induction t generalizing assumps with
  | leaf r =>
    intro p hp
    simp only [DisputeTree.toPositions, List.mem_singleton] at hp
    subst hp
    exact h
  | branch d l r ihl ihr =>
    intro p hp
    simp only [DisputeTree.toPositions, List.mem_append] at hp
    cases hp with
    | inl hl => exact ihl _ h.1 p hl
    | inr hr => exact ihr _ h.2 p hr

private theorem foldl_combineVerdictTrees_has_receipts
    (accT : DisputeTree PsakResult)
    (h_acc : accT.allLeavesHaveReceipts)
    (vts : List (DisputeTree ScopedVerdict)) :
    (vts.foldl (fun t vt => (t.bind (fun acc => vt.map (combineStep acc))).simplify) accT).allLeavesHaveReceipts := by
  induction vts generalizing accT with
  | nil => exact h_acc
  | cons vt rest ih =>
    simp only [List.foldl_cons]
    apply ih
    apply DisputeTree.simplify_preserves_receipts
    exact DisputeTree.bind_has_receipts accT _ (fun a => DisputeTree.map_combineStep_has_receipts a vt)

/-- **Universal Non-Empty Citation Invariant (Eliminates Zero-Citation Rulings):**
Whenever at least one halachic module is evaluated (`vts ≠ []`), EVERY position
in `(combineVerdictTrees vts).toResolution.positions` is mathematically
guaranteed to carry at least one citation receipt (`p.result.receipts ≠ []`)! -/
theorem combineVerdictTrees_nonempty_receipts
    (vts : List (DisputeTree ScopedVerdict))
    (h_nonempty : vts ≠ []) :
    ∀ p ∈ (combineVerdictTrees vts).toResolution.positions, p.result.receipts ≠ [] := by
  cases vts with
  | nil => exact absurd rfl h_nonempty
  | cons vt rest =>
    unfold DisputeTree.toResolution
    apply DisputeTree.toPositions_preserves_receipts
    apply DisputeTree.simplify_preserves_receipts
    unfold combineVerdictTrees
    simp only [List.foldl_cons]
    apply foldl_combineVerdictTrees_has_receipts
    apply DisputeTree.simplify_preserves_receipts
    exact DisputeTree.bind_has_receipts _ _ (fun a => DisputeTree.map_combineStep_has_receipts a vt)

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

/-! ## 6. Proof-Carrying Derivations, Fine-Grained Severity & 4-Part `PsakReceipt` -/

/-- Canonical halachic source corpus (cross-Torah: section/chelek lives in `SourceAnchor.section`). -/
inductive SourceCorpus where
  | chumash
  | talmudBavli
  | rambam
  | shulchanAruch
  | rema
  | shach
  | taz
  | noseiKeilim
  deriving DecidableEq, Repr

def SourceCorpus.pretty : SourceCorpus → String
  | .chumash       => "Chumash"
  | .talmudBavli   => "Talmud Bavli"
  | .rambam        => "Rambam"
  | .shulchanAruch => "Shulchan Aruch"
  | .rema          => "Rema"
  | .shach         => "Shach"
  | .taz           => "Taz"
  | .noseiKeilim   => "Nosei Keilim"

def SourceCorpus.jsonTag : SourceCorpus → String
  | .chumash       => "chumash"
  | .talmudBavli   => "talmud_bavli"
  | .rambam        => "rambam"
  | .shulchanAruch => "shulchan_aruch"
  | .rema          => "rema"
  | .shach         => "shach"
  | .taz           => "taz"
  | .noseiKeilim   => "nosei_keilim"

/-- Typed primary-source anchor binding a derivation step to a canonical textual source. -/
structure SourceAnchor where
  id : String           -- canonical key, e.g. "SA.YD.87.1", "REMA.YD.87.3", "SA.YD.79.1"
  corpus : SourceCorpus -- e.g. .shulchanAruch, .rema, .shach
  division : String     -- chelek / tractate / book, e.g. "YD", "OC", "Bechoros", "Vayikra"
  ref : String          -- human ref, e.g. "SA YD 87:1–2"
  principle : String    -- concise canonical halachic rule
  deriving DecidableEq, Repr

/-- Bridge a typed `SourceAnchor` to legacy `Citation` for backwards compatibility. -/
def SourceAnchor.toCitation (a : SourceAnchor) : Citation :=
  ⟨a.ref, a.principle⟩

/-- Fine-grained Torah severity rungs (ordered from lightest to strictest).
`unspecified` is the honest bottom rung when only coarse `NormTier.doraisa` is known
without a specific penalty classification, preventing any overclaim to *Lav (Malkos)*. -/
inductive DoraisaRung where
  | unspecified           -- Honest floor when only coarse D'Oraisa is known (never overclaims Lav/Malkos)
  | issurAseh             -- Positive-commandment implication (e.g., Rambam on human flesh, YD 79:1)
  | lav                   -- Negative prohibition / Malkos (e.g., Basar B'Chalav, Ma'achalos Asuros)
  | kares                 -- Excision (e.g., Dam YD 66:1, Cheilev, Chametz)
  | misahBiyedeiShamayim  -- Death at the hands of Heaven
  | chenek                -- Arba Misos Beis Din: Chenek
  | hereg                 -- Arba Misos Beis Din: Hereg
  | sereifah              -- Arba Misos Beis Din: Sereifah
  | sekilah               -- Arba Misos Beis Din: Sekilah (strictest rung)
  deriving DecidableEq, Repr

def DoraisaRung.rank : DoraisaRung → Nat
  | .unspecified          => 2
  | .issurAseh            => 3
  | .lav                  => 4
  | .kares                => 5
  | .misahBiyedeiShamayim => 6
  | .chenek               => 7
  | .hereg                => 8
  | .sereifah             => 9
  | .sekilah              => 10

def DoraisaRung.pretty : DoraisaRung → String
  | .unspecified          => "Unspecified Rung"
  | .issurAseh            => "Issur Aseh"
  | .lav                  => "Lav (Malkos)"
  | .kares                => "Kares"
  | .misahBiyedeiShamayim => "Misah B'Yedei Shamayim"
  | .chenek               => "Chenek"
  | .hereg                => "Hereg"
  | .sereifah             => "Sereifah"
  | .sekilah              => "Sekilah"

def DoraisaRung.jsonTag : DoraisaRung → String
  | .unspecified          => "unspecified"
  | .issurAseh            => "issur_aseh"
  | .lav                  => "lav"
  | .kares                => "kares"
  | .misahBiyedeiShamayim => "misah_biyedei_shamayim"
  | .chenek               => "chenek"
  | .hereg                => "hereg"
  | .sereifah             => "sereifah"
  | .sekilah              => "sekilah"

/-- Fine-grained prohibition severity refining `NormTier`. -/
inductive ProhibitionSeverity where
  | derabanan
  | doraisa (rung : DoraisaRung)
  deriving DecidableEq, Repr

def ProhibitionSeverity.rank : ProhibitionSeverity → Nat
  | .derabanan => 1
  | .doraisa r => r.rank

def ProhibitionSeverity.toNormTier : ProhibitionSeverity → NormTier
  | .derabanan => .derabanan
  | .doraisa _ => .doraisa

def ProhibitionSeverity.pretty : ProhibitionSeverity → String
  | .derabanan => "D'Rabbanan"
  | .doraisa r => s!"D'Oraisa — {r.pretty}"

def ProhibitionSeverity.jsonTag : ProhibitionSeverity → String
  | .derabanan => "derabanan"
  | .doraisa r => s!"doraisa:{r.jsonTag}"

/-- Supremum (strictest) of two `ProhibitionSeverity` values. -/
def ProhibitionSeverity.max (s1 s2 : ProhibitionSeverity) : ProhibitionSeverity :=
  if s2.rank > s1.rank then s2 else s1

theorem ProhibitionSeverity.rank_pos (s : ProhibitionSeverity) : 1 ≤ s.rank := by
  cases s with
  | derabanan => decide
  | doraisa r => cases r <;> decide

theorem ProhibitionSeverity.max_never_weakens_left (s1 s2 : ProhibitionSeverity) :
    s1.rank ≤ (s1.max s2).rank := by
  unfold ProhibitionSeverity.max
  split <;> omega

theorem ProhibitionSeverity.max_never_weakens_right (s1 s2 : ProhibitionSeverity) :
    s2.rank ≤ (s1.max s2).rank := by
  unfold ProhibitionSeverity.max
  split <;> omega

theorem ProhibitionSeverity.derabanan_lt_doraisa (r : DoraisaRung) :
    ProhibitionSeverity.derabanan.rank < (ProhibitionSeverity.doraisa r).rank := by
  cases r <;> decide

def IssurId.pretty : IssurId → String
  | .maachalosAsuros => "Ma'achalos Asuros"
  | .dam             => "Dam (Blood)"
  | .basarBeChalav   => "Basar B'Chalav"
  | .marisAyin       => "Mar'is Ayin"
  | .custom name     => name

def IssurId.jsonTag : IssurId → String
  | .maachalosAsuros => "maachalos_asuros"
  | .dam             => "dam"
  | .basarBeChalav   => "basar_bechalav"
  | .marisAyin       => "maris_ayin"
  | .custom name     => name

/-- One concrete active prohibition finding, preserving BOTH its *shem issur*
(reason/category) AND its exact `ProhibitionSeverity` rung for *nafkah minah* preservation. -/
structure IssurFinding where
  issur : IssurId
  severity : ProhibitionSeverity
  anchor : SourceAnchor
  deriving DecidableEq, Repr

/-- Constructive, inspectable proof tree rendered directly from a Siman's `Type`-valued
inductive derivation — binding human-readable *teshuvah* steps to kernel-checked proofs.
`disputesUsed` is a `List DisputeSide` so a single step consulting multiple axes
(e.g. `MarisAyinOnTemeah` + `MarisAyinOnDerabanan`) preserves every active fork. -/
inductive DerivationNode where
  | node
      (ruleId : String)
      (conclusion : String)
      (anchor : SourceAnchor)
      (witnesses : List (String × String))
      (disputesUsed : List DisputeSide)
      (premises : List DerivationNode)
  deriving Repr

def DerivationNode.ruleId : DerivationNode → String
  | .node r _ _ _ _ _ => r

def DerivationNode.conclusion : DerivationNode → String
  | .node _ c _ _ _ _ => c

def DerivationNode.anchor : DerivationNode → SourceAnchor
  | .node _ _ a _ _ _ => a

def DerivationNode.witnesses : DerivationNode → List (String × String)
  | .node _ _ _ w _ _ => w

def DerivationNode.disputesUsed : DerivationNode → List DisputeSide
  | .node _ _ _ _ ds _ => ds

def DerivationNode.premises : DerivationNode → List DerivationNode
  | .node _ _ _ _ _ ps => ps

/-- Structural equality on `DerivationNode` (avoiding `partial` so everything remains kernel-reducible). -/
def DerivationNode.beq : DerivationNode → DerivationNode → Bool
  | .node r1 c1 a1 w1 d1 p1, .node r2 c2 a2 w2 d2 p2 =>
    r1 == r2 && c1 == c2 && a1 == a2 && w1 == w2 && d1 == d2 &&
      beqList p1 p2
where
  beqList : List DerivationNode → List DerivationNode → Bool
    | [], [] => true
    | x :: xs, y :: ys => DerivationNode.beq x y && beqList xs ys
    | _, _ => false

instance : BEq DerivationNode := ⟨DerivationNode.beq⟩

/-- Flatten all `ruleId`s in pre-order (useful for structural diffing & regression assertions). -/
def DerivationNode.collectRuleIds : DerivationNode → List String
  | .node r _ _ _ _ ps => r :: collectRuleIdsList ps
where
  collectRuleIdsList : List DerivationNode → List String
    | [] => []
    | x :: xs => x.collectRuleIds ++ collectRuleIdsList xs

/-- One halachic module's proof-carrying output: pairs its `ScopedVerdict` with
fine-grained `IssurFinding`s and its constructive `DerivationNode` tree. -/
structure CertifiedStep where
  verdict : ScopedVerdict
  findings : List IssurFinding
  derivation : DerivationNode
  deriving Repr

/-- Combined multi-module proof-carrying evaluation, keeping every active *shem issur*
(`activeFindings`) and every module's constructive proof tree (`derivations`). -/
structure CertifiedPsak where
  result : PsakResult
  activeFindings : List IssurFinding
  derivations : List DerivationNode
  deriving Repr

/-- Observable outcome key for `CertifiedPsak` dispute sensitivity:
compares `ruling`, `posekBoundaries`, AND `(issur, severity)` pairs of `activeFindings`
(deliberately ignoring cosmetic `SourceAnchor` differences so *L'Kuli Alma* outcomes
with identical *shemos issur* and severity rungs collapse cleanly, while any difference
in *shem issur* or *D'Oraisa* rung is NEVER collapsed!). -/
def CertifiedPsak.outcomeKey (cp : CertifiedPsak) :
    Ruling × List PosekBoundary × List (IssurId × ProhibitionSeverity) :=
  (cp.result.ruling, cp.result.posekBoundaries,
    cp.activeFindings.map (fun f => (f.issur, f.severity)))

@[simp] def combineCertifiedStep (acc : CertifiedPsak) (s : CertifiedStep) : CertifiedPsak :=
  { result := combineStep acc.result s.verdict
    activeFindings := acc.activeFindings ++ s.findings
    derivations := acc.derivations ++ [s.derivation] }

def emptyCertifiedPsak : CertifiedPsak :=
  { result := { ruling := .mutar, activeIssurim := [], posekBoundaries := [], receipts := [] }
    activeFindings := []
    derivations := [] }

def combineCertifiedSteps (steps : List CertifiedStep) : CertifiedPsak :=
  steps.foldl combineCertifiedStep emptyCertifiedPsak

private theorem foldl_combineCertifiedSteps_result
    (acc : CertifiedPsak) (steps : List CertifiedStep) :
    (steps.foldl combineCertifiedStep acc).result =
    (steps.map (·.verdict)).foldl combineStep acc.result := by
  induction steps generalizing acc with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.foldl_cons, List.map_cons, combineCertifiedStep]
    exact ih _

/-- **Certified Composition Soundness:** `combineCertifiedSteps` produces the EXACT
same `PsakResult` as `combineVerdicts` over the underlying verdicts. -/
theorem combineCertifiedSteps_result_eq_combineVerdicts (steps : List CertifiedStep) :
    (combineCertifiedSteps steps).result = combineVerdicts (steps.map (·.verdict)) :=
  foldl_combineCertifiedSteps_result emptyCertifiedPsak steps

theorem combineCertifiedStep_congr_outcomeKey
    (acc1 acc2 : CertifiedPsak) (s : CertifiedStep)
    (h : acc1.outcomeKey = acc2.outcomeKey) :
    (combineCertifiedStep acc1 s).outcomeKey = (combineCertifiedStep acc2 s).outcomeKey := by
  have hr : acc1.result.ruling = acc2.result.ruling := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have hb : acc1.result.posekBoundaries = acc2.result.posekBoundaries := congrArg Prod.fst h2
  have hf : acc1.activeFindings.map (fun f => (f.issur, f.severity)) =
            acc2.activeFindings.map (fun f => (f.issur, f.severity)) := congrArg Prod.snd h2
  have h_step := combineStep_congr_outcomeKey acc1.result acc2.result s.verdict
    (Prod.ext hr hb)
  have hr' : (combineStep acc1.result s.verdict).ruling = (combineStep acc2.result s.verdict).ruling :=
    congrArg Prod.fst h_step
  have hb' : (combineStep acc1.result s.verdict).posekBoundaries = (combineStep acc2.result s.verdict).posekBoundaries :=
    congrArg Prod.snd h_step
  simp only [combineCertifiedStep, CertifiedPsak.outcomeKey, List.map_append, hr', hb', hf]

/-- Structural equivalence of two `DisputeTree CertifiedPsak` trees up to
`CertifiedPsak.outcomeKey` (`ruling`, `posekBoundaries`, AND `(issur, severity)` findings). -/
def DisputeTree.sameCertifiedOutcome :
    DisputeTree CertifiedPsak → DisputeTree CertifiedPsak → Bool
  | .leaf r1, .leaf r2 => r1.outcomeKey == r2.outcomeKey
  | .branch d1 t1 e1, .branch d2 t2 e2 =>
    d1.id == d2.id && t1.sameCertifiedOutcome t2 && e1.sameCertifiedOutcome e2
  | _, _ => false

theorem DisputeTree.sameCertifiedOutcome_eval (t1 t2 : DisputeTree CertifiedPsak)
    (h : t1.sameCertifiedOutcome t2 = true) (v : String → Bool) :
    (t1.eval v).outcomeKey = (t2.eval v).outcomeKey := by
  induction t1 generalizing t2 with
  | leaf r1 =>
    cases t2 with
    | leaf r2 =>
      simp only [DisputeTree.sameCertifiedOutcome, beq_iff_eq] at h
      exact h
    | branch _ _ _ => simp [DisputeTree.sameCertifiedOutcome] at h
  | branch d1 l1 r1 ihl ihr =>
    cases t2 with
    | leaf _ => simp [DisputeTree.sameCertifiedOutcome] at h
    | branch d2 l2 r2 =>
      simp only [DisputeTree.sameCertifiedOutcome, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hid, hl⟩, hr⟩
      simp only [DisputeTree.eval_branch, hid]
      cases v d2.id
      · exact ihr r2 hr
      · exact ihl l2 hl

/-- Pairwise *M'Mah Nafshach* (*L'Kuli Alma* convergence) merger for derivations from two
branches of dispute `d` that proved identical `outcomeKey`s:
- Identical module derivations (`d1 == d2`) are kept once cleanly.
- Differing module derivations (`d1 != d2`) are wrapped in an explicit
  `Core.kuli_alma_convergence` node presenting BOTH sides — never dropping a module's
  derivation AND never silently leaking one *shita* as unanimous! -/
private def mergeDerivationLists (d : DisputeMeta) :
    List DerivationNode → List DerivationNode → List DerivationNode
  | [], [] => []
  | d1 :: rest1, d2 :: rest2 =>
    let merged :=
      if d1 == d2 then d1
      else
        let convAnchor : SourceAnchor :=
          { id := s!"CONVERGENCE.{d.id}"
            corpus := .noseiKeilim
            division := "Machlokes"
            ref := d.source
            principle := s!"M'Mah Nafshach: both sides of {d.title} yield the same halachic outcome" }
        .node "Core.kuli_alma_convergence"
          s!"Both sides of {d.title} converge to the same outcome (*L'Kuli Alma*)"
          convAnchor
          [("dispute", d.id), ("convergence", "L'Kuli Alma")]
          []
          [d1, d2]
    merged :: mergeDerivationLists d rest1 rest2
  | xs, [] => xs
  | [], ys => ys

/-- Merge two `DisputeTree CertifiedPsak` subtrees with identical `outcomeKey`s under
collapsed dispute `d`, preserving shared receipts and applying pairwise *M'Mah Nafshach*
convergence over derivations so no module proof is ever dropped and no single *shita* leaks. -/
def DisputeTree.mergeCertified (d : DisputeMeta) :
    DisputeTree CertifiedPsak → DisputeTree CertifiedPsak → DisputeTree CertifiedPsak
  | .leaf r1, .leaf r2 =>
    let sharedReceipts := r1.result.receipts.filter (fun c => r2.result.receipts.contains c)
    let mergedDerivs := mergeDerivationLists d r1.derivations r2.derivations
    .leaf { r1 with
              result := { r1.result with receipts := sharedReceipts }
              derivations := mergedDerivs }
  | .branch d1 t1 e1, .branch _ t2 e2 =>
    .branch d1 (t1.mergeCertified d t2) (e1.mergeCertified d e2)
  | t1, _ => t1

theorem DisputeTree.mergeCertified_eval_outcomeKey
    (d : DisputeMeta) (t1 t2 : DisputeTree CertifiedPsak) (v : String → Bool) :
    ((t1.mergeCertified d t2).eval v).outcomeKey = (t1.eval v).outcomeKey := by
  induction t1 generalizing t2 with
  | leaf r1 =>
    cases t2 with
    | leaf r2 => rfl
    | branch _ _ _ => rfl
  | branch d1 l1 r1 ihl ihr =>
    cases t2 with
    | leaf _ => rfl
    | branch _ l2 r2 =>
      simp only [DisputeTree.mergeCertified, DisputeTree.eval_branch]
      cases v d1.id
      · exact ihr r2
      · exact ihl l2

/-- Bottom-up reduction for `DisputeTree CertifiedPsak`, collapsing branches whose
`ruling`, `posekBoundaries`, AND `(issur, severity)` findings are identical via
pairwise *M'Mah Nafshach* derivation convergence. -/
def DisputeTree.reduceCertified : DisputeTree CertifiedPsak → DisputeTree CertifiedPsak
  | .leaf r => .leaf r
  | .branch d t e =>
    let t' := t.reduceCertified
    let e' := e.reduceCertified
    if t'.sameCertifiedOutcome e' then t'.mergeCertified d e' else .branch d t' e'

theorem DisputeTree.reduceCertified_eval_outcomeKey (v : String → Bool)
    (t : DisputeTree CertifiedPsak) :
    (t.reduceCertified.eval v).outcomeKey = (t.eval v).outcomeKey := by
  induction t with
  | leaf r => rfl
  | branch d l r ihl ihr =>
    simp only [DisputeTree.reduceCertified, DisputeTree.eval_branch]
    cases h_same : l.reduceCertified.sameCertifiedOutcome r.reduceCertified
    · simp only [Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_branch]
      cases v d.id
      · exact ihr
      · exact ihl
    · simp only [↓reduceIte]
      rw [DisputeTree.mergeCertified_eval_outcomeKey]
      cases v d.id
      · rw [DisputeTree.sameCertifiedOutcome_eval l.reduceCertified r.reduceCertified h_same v]
        exact ihr
      · exact ihl

def DisputeTree.simplifyCertified (t : DisputeTree CertifiedPsak) : DisputeTree CertifiedPsak :=
  (t.pruneWith []).reduceCertified

theorem DisputeTree.simplifyCertified_eval_outcomeKey (v : String → Bool)
    (t : DisputeTree CertifiedPsak) :
    (t.simplifyCertified.eval v).outcomeKey = (t.eval v).outcomeKey := by
  unfold DisputeTree.simplifyCertified
  rw [DisputeTree.reduceCertified_eval_outcomeKey]
  rw [DisputeTree.pruneWith_eval v [] (fun _ h => by cases h)]

/-- Compose a list of proof-carrying module trees into a unified `DisputeTree CertifiedPsak`. -/
def combineCertifiedTrees (ts : List (DisputeTree CertifiedStep)) : DisputeTree CertifiedPsak :=
  ts.foldl
    (fun accT st => (accT.bind (fun acc => st.map (combineCertifiedStep acc))).simplifyCertified)
    (.leaf emptyCertifiedPsak)

private theorem foldl_combineCertifiedTrees_eval_outcomeKey
    (v : String → Bool)
    (accT : DisputeTree CertifiedPsak)
    (acc0 : CertifiedPsak)
    (h_acc : (accT.eval v).outcomeKey = acc0.outcomeKey)
    (ts : List (DisputeTree CertifiedStep)) :
    ((ts.foldl (fun t st => (t.bind (fun acc => st.map (combineCertifiedStep acc))).simplifyCertified) accT).eval v).outcomeKey =
    ((ts.map (·.eval v)).foldl combineCertifiedStep acc0).outcomeKey := by
  induction ts generalizing accT acc0 with
  | nil => exact h_acc
  | cons st rest ih =>
    simp only [List.foldl_cons, List.map_cons]
    apply ih
    rw [DisputeTree.simplifyCertified_eval_outcomeKey, DisputeTree.eval_bind, DisputeTree.eval_map]
    exact combineCertifiedStep_congr_outcomeKey (accT.eval v) acc0 (st.eval v) h_acc

/-- **Compositional Certified-Tree Soundness:**
`combineCertifiedTrees` preserves `ruling`, `posekBoundaries`, AND `(issur, severity)` findings
for EVERY valuation `v` and ANY list of modules. -/
theorem combineCertifiedTrees_eval_outcomeKey
    (v : String → Bool)
    (ts : List (DisputeTree CertifiedStep)) :
    ((combineCertifiedTrees ts).eval v).outcomeKey =
    (combineCertifiedSteps (ts.map (·.eval v))).outcomeKey :=
  foldl_combineCertifiedTrees_eval_outcomeKey v _ _ rfl ts

/-- Anti-overclaiming status tier for a certified halachic position:
- `assurFloor maxSeverity`: proved AT LEAST `ASSUR` at `maxSeverity` (unchecked domains
  cannot permit it, but may still add stricter *D'Oraisa* rungs or additional *shemos issur*).
- `mutarScoped`: permitted ONLY within checked domains — never an unqualified `MUTAR`.
- `needsPosek formalFloor`: open `PosekBoundary` requires human rabbinic judgment, while
  preserving the exact fine-grained `Option ProhibitionSeverity` formal floor (e.g., *Kares*). -/
inductive ReceiptStatusTier where
  | assurFloor (maxSeverity : ProhibitionSeverity)
  | mutarScoped
  | needsPosek (formalFloor : Option ProhibitionSeverity)
  deriving DecidableEq, Repr

def ReceiptStatusTier.pretty : ReceiptStatusTier → String
  | .assurFloor sev         => s!"ASSUR [FLOOR: {sev.pretty}]"
  | .mutarScoped            => "MUTAR [SCOPED — checked domains only]"
  | .needsPosek none        => "POSEK BOUNDARY [Formal Floor: MUTAR (SCOPED)]"
  | .needsPosek (some sev)  => s!"POSEK BOUNDARY [Formal Floor: ASSUR ({sev.pretty})]"

def ReceiptStatusTier.jsonTag : ReceiptStatusTier → String
  | .assurFloor sev         => s!"assur_floor:{sev.jsonTag}"
  | .mutarScoped            => "mutar_scoped"
  | .needsPosek none        => "needs_posek:mutar_scoped"
  | .needsPosek (some sev)  => s!"needs_posek:{sev.jsonTag}"

/-- Strictest `ProhibitionSeverity` across a list of `IssurFinding`s, if non-empty. -/
def maxFindingSeverity : List IssurFinding → Option ProhibitionSeverity
  | [] => none
  | f :: rest =>
    match maxFindingSeverity rest with
    | none => some f.severity
    | some s => some (f.severity.max s)

theorem maxFindingSeverity_dominates
    (fs : List IssurFinding) (f : IssurFinding) (h_mem : f ∈ fs) :
    ∃ s, maxFindingSeverity fs = some s ∧ f.severity.rank ≤ s.rank := by
  induction fs with
  | nil => cases h_mem
  | cons hd tl ih =>
    cases List.mem_cons.mp h_mem with
    | inl h_eq =>
      subst h_eq
      unfold maxFindingSeverity
      cases htl : maxFindingSeverity tl with
      | none => exact ⟨f.severity, rfl, Nat.le_refl _⟩
      | some s => exact ⟨f.severity.max s, rfl, ProhibitionSeverity.max_never_weakens_left f.severity s⟩
    | inr h_tl =>
      rcases ih h_tl with ⟨s, hs, hle⟩
      unfold maxFindingSeverity
      rw [hs]
      exact ⟨hd.severity.max s, rfl,
        Nat.le_trans hle (ProhibitionSeverity.max_never_weakens_right hd.severity s)⟩

/-- Compute the strictest witnessed `ProhibitionSeverity` floor from `ruling` + `findings`.
Never overclaims `.lav` when only coarse `NormTier.doraisa` is known (uses `.unspecified`),
and never drops an active `IssurFinding` even if `ruling = .mutar`. -/
def effectiveFloorSeverity (r : Ruling) (findings : List IssurFinding) :
    Option ProhibitionSeverity :=
  let baseOpt : Option ProhibitionSeverity :=
    match r with
    | .mutar => none
    | .assur .derabanan => some .derabanan
    | .assur .doraisa   => some (.doraisa .unspecified)
  match baseOpt, maxFindingSeverity findings with
  | none, none         => none
  | some b, none       => some b
  | none, some f       => some f
  | some b, some f     => some (b.max f)

/-- Compute the anti-overclaiming `ReceiptStatusTier` from a `PsakResult` and its
`IssurFinding`s:
- Any open `PosekBoundary` surfaces `.needsPosek (effectiveFloorSeverity res.ruling findings)`
  (preserving fine-grained rungs like *Kares*!).
- Otherwise, any prohibition (from `res.ruling` or `findings`) surfaces `.assurFloor sev`.
- Only when both `res.ruling = .mutar`, `findings = []`, and `posekBoundaries = []` does
  it emit `.mutarScoped`. -/
def deriveStatusTier (res : PsakResult) (findings : List IssurFinding) : ReceiptStatusTier :=
  let floorSev := effectiveFloorSeverity res.ruling findings
  if !res.posekBoundaries.isEmpty then
    .needsPosek floorSev
  else
    match floorSev with
    | none     => .mutarScoped
    | some sev => .assurFloor sev

/-- **Anti-Overclaiming Theorem 1:** Whenever any `PosekBoundary` is open,
`deriveStatusTier` NEVER emits `.mutarScoped` — it always surfaces `.needsPosek`
preserving the exact `effectiveFloorSeverity`. -/
theorem deriveStatusTier_never_mutar_when_posek_open
    (res : PsakResult) (findings : List IssurFinding)
    (h_open : res.posekBoundaries ≠ []) :
    deriveStatusTier res findings =
      .needsPosek (effectiveFloorSeverity res.ruling findings) := by
  unfold deriveStatusTier
  cases hb : res.posekBoundaries with
  | nil => exact False.elim (h_open hb)
  | cons _ _ => simp

/-- **Anti-Overclaiming Theorem 2 (Strong Floor & Dominance Guarantee):**
Whenever `res.ruling = .assur t` with no open `PosekBoundary`, `deriveStatusTier`
ALWAYS emits `.assurFloor sev` such that:
1. `sev` is at least as strict as `t` (`t = .doraisa → sev.toNormTier = .doraisa`), AND
2. `sev` dominates EVERY `f ∈ findings` (`f.severity.rank ≤ sev.rank`) — a stricter
   rung like *Kares* can NEVER be downgraded! -/
theorem deriveStatusTier_preserves_assur_floor
    (res : PsakResult) (findings : List IssurFinding) (t : NormTier)
    (h_assur : res.ruling = .assur t)
    (h_closed : res.posekBoundaries = []) :
    ∃ sev,
      deriveStatusTier res findings = .assurFloor sev ∧
      (t = .doraisa → sev.toNormTier = .doraisa) ∧
      (∀ f, f ∈ findings → f.severity.rank ≤ sev.rank) := by
  unfold deriveStatusTier effectiveFloorSeverity
  simp only [h_closed, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h_assur]
  cases t with
  | derabanan =>
    cases hmf : maxFindingSeverity findings with
    | none =>
      refine ⟨.derabanan, rfl, (fun h => nomatch h), ?_⟩
      intro f hf
      rcases maxFindingSeverity_dominates findings f hf with ⟨s, hs, _⟩
      rw [hmf] at hs; cases hs
    | some s =>
      refine ⟨ProhibitionSeverity.derabanan.max s, rfl, (fun h => nomatch h), ?_⟩
      intro f hf
      rcases maxFindingSeverity_dominates findings f hf with ⟨s', hs', hle⟩
      rw [hmf] at hs'; cases hs'
      exact Nat.le_trans hle (ProhibitionSeverity.max_never_weakens_right .derabanan s)
  | doraisa =>
    cases hmf : maxFindingSeverity findings with
    | none =>
      refine ⟨.doraisa .unspecified, rfl, (fun _ => rfl), ?_⟩
      intro f hf
      rcases maxFindingSeverity_dominates findings f hf with ⟨s, hs, _⟩
      rw [hmf] at hs; cases hs
    | some s =>
      refine ⟨(ProhibitionSeverity.doraisa .unspecified).max s, rfl, ?_, ?_⟩
      · intro _
        unfold ProhibitionSeverity.max
        cases s with
        | derabanan => decide
        | doraisa r =>
          split <;> rfl
      · intro f hf
        rcases maxFindingSeverity_dominates findings f hf with ⟨s', hs', hle⟩
        rw [hmf] at hs'; cases hs'
        exact Nat.le_trans hle (ProhibitionSeverity.max_never_weakens_right (.doraisa .unspecified) s)

/-- **Anti-Overclaiming Theorem 3:** Any active `IssurFinding` in `findings` prevents
`deriveStatusTier` from ever returning `.mutarScoped` — even if `res.ruling` were `.mutar`. -/
theorem deriveStatusTier_never_mutar_when_finding_present
    (res : PsakResult) (findings : List IssurFinding)
    (f : IssurFinding) (hf : f ∈ findings) :
    deriveStatusTier res findings ≠ .mutarScoped := by
  unfold deriveStatusTier effectiveFloorSeverity
  rcases maxFindingSeverity_dominates findings f hf with ⟨s, hs, _⟩
  rw [hs]
  cases hb : res.posekBoundaries.isEmpty with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    intro h; cases h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases res.ruling with
    | mutar => intro h; cases h
    | assur t => cases t <;> (intro h; cases h)

/-- One certified halachic position in a `PsakReceipt`. -/
structure CertifiedPosition where
  assumptions : List DisputeSide
  status : ReceiptStatusTier
  result : PsakResult
  activeFindings : List IssurFinding
  derivations : List DerivationNode
  deriving Repr

/-- Flatten a simplified `DisputeTree CertifiedPsak` into `CertifiedPosition`s. -/
def DisputeTree.toCertifiedPositions (assumps : List DisputeSide) :
    DisputeTree CertifiedPsak → List CertifiedPosition
  | .leaf cp =>
    [{ assumptions := assumps
       status := deriveStatusTier cp.result cp.activeFindings
       result := cp.result
       activeFindings := cp.activeFindings
       derivations := cp.derivations }]
  | .branch d onTrue onFalse =>
    onTrue.toCertifiedPositions (assumps ++ [⟨d, true⟩]) ++
    onFalse.toCertifiedPositions (assumps ++ [⟨d, false⟩])

/-- Classification confidence of one *Metzius* → *Geder* intake mapping:
- `exactGeder`: direct physical match to an explicit Shulchan Aruch *geder* (e.g., `מעורה בגידין`).
- `justifiedAbstraction`: real-world modern *metzius* mapped to a finite SA *geder* with explicit rationale
  (e.g., `"oat milk" ↦ pareveSubstitute` under Rema YD 87:3).
- `contestedSafek`: mapping is disputed among contemporary *poskim* and must surface a `PosekBoundary`
  or `Safek` flag rather than silent assumption. -/
inductive MetziusMappingStatus where
  | exactGeder
  | justifiedAbstraction
  | contestedSafek
  deriving DecidableEq, Repr

def MetziusMappingStatus.pretty : MetziusMappingStatus → String
  | .exactGeder           => "Exact SA Geder"
  | .justifiedAbstraction => "Justified Metzius→Geder Abstraction"
  | .contestedSafek       => "Contested / Safek Mapping (Requires Posek Review)"

def MetziusMappingStatus.jsonTag : MetziusMappingStatus → String
  | .exactGeder           => "exact_geder"
  | .justifiedAbstraction => "justified_abstraction"
  | .contestedSafek       => "contested_safek"

/-- One auditable entry in the *Metzius* → *Geder* intake bridge explaining how a concrete
user detail was mapped into a finite formal Se'if input predicate. -/
structure MetziusMapping where
  userDetail : String
  mappedGeder : String
  status : MetziusMappingStatus
  justification : String
  deriving DecidableEq, Repr

/-- 4-Part Anneal-style Human-Readable & Machine-Checkable *Psak* Receipt:
1. Proven Ruling, Active *Shemos Issur* & Constructive Derivations (`positions`)
2. Scenario Facts (`scenarioFacts`) & *Metzius* → *Geder* Bridge (`metziusMappings`)
3. Explicit Scope Boundary (`checkedDomains` vs. `uncheckedDomains`)
4. TCB Assumptions & Taint (`assumedMetzius`, `taintReasons`) -/
structure PsakReceipt where
  schemaVersion : Nat := 1
  title : String
  scenarioFacts : List (String × String)
  metziusMappings : List MetziusMapping := []
  checkedDomains : List String
  uncheckedDomains : List String
  assumedMetzius : List String
  taintReasons : List String := []
  positions : List CertifiedPosition
  deriving Repr

/-- Attach explicit *Metzius* → *Geder* intake mappings to a `PsakReceipt`.
Any `.contestedSafek` mapping automatically:
1. Records a visible receipt-level taint flag in `taintReasons`, AND
2. Appends an explicit `PosekBoundary` to every position and recomputes `status` via
   `deriveStatusTier` so a contested mapping NEVER silently emits `.mutarScoped`! -/
def PsakReceipt.withMetziusMappings (r : PsakReceipt) (ms : List MetziusMapping) : PsakReceipt :=
  let contestedFlags :=
    ms.filterMap fun m =>
      match m.status with
      | .contestedSafek =>
        some s!"Contested Metzius→Geder mapping '{m.userDetail}' -> '{m.mappedGeder}' ({m.justification})"
      | .exactGeder | .justifiedAbstraction => none
  let contestedBoundaries : List PosekBoundary :=
    ms.filterMap fun m =>
      match m.status with
      | .contestedSafek =>
        some
          { issur := .custom "Metzius→Geder Intake Bridge"
            question := s!"Contested Metzius→Geder mapping '{m.userDetail}' -> '{m.mappedGeder}': {m.justification}"
            citation := ⟨"Metzius→Geder Intake Bridge", s!"Poskim / human Posek must validate mapping '{m.userDetail}' -> '{m.mappedGeder}'"⟩ }
      | .exactGeder | .justifiedAbstraction => none
  let updatedPositions :=
    if contestedBoundaries.isEmpty then r.positions
    else
      r.positions.map fun pos =>
        let nextRes := { pos.result with posekBoundaries := pos.result.posekBoundaries ++ contestedBoundaries }
        { pos with
            result := nextRes
            status := deriveStatusTier nextRes pos.activeFindings }
  { r with
      metziusMappings := r.metziusMappings ++ ms
      taintReasons := (r.taintReasons ++ contestedFlags).eraseDups
      positions := updatedPositions }

private theorem filterMap_contested_nonempty
    (ms : List MetziusMapping) (m : MetziusMapping)
    (hm : m ∈ ms) (hstat : m.status = .contestedSafek)
    (f : MetziusMapping → Option α)
    (hf : ∀ x, x.status = .contestedSafek → (f x).isSome = true) :
    (ms.filterMap f).isEmpty = false := by
  induction ms with
  | nil => cases hm
  | cons hd tl ih =>
    simp only [List.filterMap_cons]
    cases List.mem_cons.mp hm with
    | inl heq =>
      subst heq
      have hs := hf m hstat
      cases hfx : f m with
      | none => simp [hfx] at hs
      | some _ => rfl
    | inr htl =>
      have hne := ih htl
      cases f hd with
      | none => exact hne
      | some _ => rfl

/-- **H3 Anti-Overclaiming Theorem:** Whenever ANY `.contestedSafek` mapping is attached via
`withMetziusMappings`, NO position in the resulting receipt can have `status = .mutarScoped` —
every position is guaranteed to surface `.needsPosek`! -/
theorem withMetziusMappings_contested_never_mutarScoped
    (r : PsakReceipt) (ms : List MetziusMapping) (m : MetziusMapping)
    (hm : m ∈ ms) (hstat : m.status = .contestedSafek) :
    ∀ pos, pos ∈ (r.withMetziusMappings ms).positions → pos.status ≠ .mutarScoped := by
  intro pos hpos
  unfold PsakReceipt.withMetziusMappings at hpos
  dsimp only at hpos
  have hcb_ne :
      (ms.filterMap (fun m =>
        match m.status with
        | .contestedSafek =>
          some ({ issur := .custom "Metzius→Geder Intake Bridge"
                  question := s!"Contested Metzius→Geder mapping '{m.userDetail}' -> '{m.mappedGeder}': {m.justification}"
                  citation := ⟨"Metzius→Geder Intake Bridge", s!"Poskim / human Posek must validate mapping '{m.userDetail}' -> '{m.mappedGeder}'"⟩ } : PosekBoundary)
        | .exactGeder | .justifiedAbstraction => none)).isEmpty = false :=
    filterMap_contested_nonempty ms m hm hstat _ (fun x hx => by simp [hx])
  rw [hcb_ne] at hpos
  simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map] at hpos
  rcases hpos with ⟨p0, _, rfl⟩
  dsimp only
  have hne : p0.result.posekBoundaries ++
      ms.filterMap (fun m =>
        match m.status with
        | .contestedSafek =>
          some ({ issur := .custom "Metzius→Geder Intake Bridge"
                  question := s!"Contested Metzius→Geder mapping '{m.userDetail}' -> '{m.mappedGeder}': {m.justification}"
                  citation := ⟨"Metzius→Geder Intake Bridge", s!"Poskim / human Posek must validate mapping '{m.userDetail}' -> '{m.mappedGeder}'"⟩ } : PosekBoundary)
        | .exactGeder | .justifiedAbstraction => none) ≠ [] := by
    intro heq
    have h2 : (ms.filterMap (fun m =>
        match m.status with
        | .contestedSafek =>
          some ({ issur := .custom "Metzius→Geder Intake Bridge"
                  question := s!"Contested Metzius→Geder mapping '{m.userDetail}' -> '{m.mappedGeder}': {m.justification}"
                  citation := ⟨"Metzius→Geder Intake Bridge", s!"Poskim / human Posek must validate mapping '{m.userDetail}' -> '{m.mappedGeder}'"⟩ } : PosekBoundary)
        | .exactGeder | .justifiedAbstraction => none)) = [] := (List.append_eq_nil_iff.mp heq).2
    rw [h2] at hcb_ne
    cases hcb_ne
  rw [deriveStatusTier_never_mutar_when_posek_open _ _ hne]
  intro hc; cases hc

/-- Compose multiple module `DisputeTree CertifiedStep`s into a unified multi-Siman
`PsakReceipt`, preserving all active *shemos issur*, fine-grained `DoraisaRung`s,
*machlokos*, *M'Mah Nafshach* collapses, and explicit TCB/scope boundaries.
Never emits `.mutarScoped` when `moduleTrees` or `checkedDomains` is empty (H4 guard). -/
def composeCompoundReceipt
    (title : String)
    (scenarioFacts : List (String × String))
    (moduleTrees : List (DisputeTree CertifiedStep))
    (checkedDomains : List String)
    (uncheckedDomains : List String)
    (assumedMetzius : List String)
    (metziusMappings : List MetziusMapping := [])
    (taintReasons : List String := []) : PsakReceipt :=
  let checkedClean := checkedDomains.eraseDups
  let uncheckedClean := (uncheckedDomains.eraseDups).filter (fun u => !checkedClean.contains u)
  let tree := (combineCertifiedTrees moduleTrees).simplifyCertified
  let rawPositions := tree.toCertifiedPositions []
  let emptyScope := moduleTrees.isEmpty || checkedClean.isEmpty
  let emptyBoundary : PosekBoundary :=
    { issur := .custom "Audit Scope"
      question := "No halachic modules or checked domains were evaluated — cannot certify MUTAR [SCOPED]."
      citation := ⟨"Audit Scope Boundary", "Empty evaluation scope requires domain selection or Posek review"⟩ }
  let positions :=
    if emptyScope then
      rawPositions.map fun pos =>
        let nextRes := { pos.result with posekBoundaries := pos.result.posekBoundaries ++ [emptyBoundary] }
        { pos with
            result := nextRes
            status := deriveStatusTier nextRes pos.activeFindings }
    else rawPositions
  let extraTaint :=
    if emptyScope then ["No halachic modules/domains were evaluated"] else []
  let base : PsakReceipt :=
    { schemaVersion := 1
      title := title
      scenarioFacts := scenarioFacts
      checkedDomains := checkedClean
      uncheckedDomains := uncheckedClean
      assumedMetzius := assumedMetzius.eraseDups
      taintReasons := (taintReasons ++ extraTaint).eraseDups
      positions := positions }
  base.withMetziusMappings metziusMappings

/-- **H4 Anti-Overclaiming Theorem:** Composing an empty `moduleTrees` (or empty `checkedDomains`)
NEVER emits `.mutarScoped` — every position surfaces `.needsPosek` and `taintReasons ≠ []`! -/
theorem composeCompoundReceipt_empty_never_mutarScoped
    (title : String) (unchecked assumed : List String) (sf : List (String × String)) :
    let r := composeCompoundReceipt title sf [] [] unchecked assumed
    (∀ pos, pos ∈ r.positions → pos.status ≠ .mutarScoped) ∧ r.taintReasons ≠ [] := by
  unfold composeCompoundReceipt PsakReceipt.withMetziusMappings
  simp only [List.eraseDups_nil, List.isEmpty_nil, Bool.or_self, ↓reduceIte,
             combineCertifiedTrees, List.foldl_nil, DisputeTree.simplifyCertified,
             DisputeTree.pruneWith, DisputeTree.reduceCertified,
             DisputeTree.toCertifiedPositions, List.map_cons, List.map_nil,
             List.filterMap_nil, List.append_nil, List.nil_append, List.mem_singleton]
  refine ⟨?_, ?_⟩
  · intro pos hpos
    subst hpos
    decide
  · decide

def PsakReceipt.activeDisputes (r : PsakReceipt) : List DisputeMeta :=
  (r.positions.flatMap (fun p => p.assumptions.map (fun s => s.dispute))).eraseDups

def PsakReceipt.isKuliAlma (r : PsakReceipt) : Bool :=
  match r.positions with
  | [p] => p.assumptions.isEmpty
  | _   => false

/-! ### Deterministic Markdown *Teshuvah* Renderer -/

private def repeatIndent (depth : Nat) : String :=
  String.ofList (List.replicate (depth * 2) ' ')

private def renderDerivationNodeMd (depth : Nat) : DerivationNode → String
  | .node ruleId conclusion anchor witnesses disputesUsed premises =>
    let pad := repeatIndent depth
    let witnessStr :=
      if witnesses.isEmpty then ""
      else
        let pairs := witnesses.map (fun kv => s!"{kv.1}={kv.2}")
        s!" | witnesses: [{String.intercalate ", " pairs}]"
    let disputeStr :=
      if disputesUsed.isEmpty then ""
      else
        let dParts := disputesUsed.map fun ds =>
          s!"{ds.dispute.title} -> {String.intercalate ", " ds.anchors} ({ds.label})"
        s!" | machlokes: {String.intercalate "; " dParts}"
    let line := s!"{pad}- **[{ruleId}]** {conclusion} _({anchor.ref})_ `{anchor.id}`{witnessStr}{disputeStr}"
    let childLines := renderDerivationNodeListMd (depth + 1) premises
    if childLines.isEmpty then line else line ++ "\n" ++ childLines
where
  renderDerivationNodeListMd (depth : Nat) : List DerivationNode → String
    | [] => ""
    | [x] => renderDerivationNodeMd depth x
    | x :: xs => renderDerivationNodeMd depth x ++ "\n" ++ renderDerivationNodeListMd depth xs

/-- Render a `PsakReceipt` as a deterministic, human-readable Markdown *Teshuvah*
containing Scenario Facts, *Metzius* → *Geder* Bridge, Ruling/Active *Shemos Issur*,
Step-by-Step Proof Tree, and Audit Boundary (TCB). -/
def PsakReceipt.renderMarkdown (r : PsakReceipt) : String :=
  let factsBlock :=
    if r.scenarioFacts.isEmpty then "- _(none)_"
    else String.intercalate "\n" (r.scenarioFacts.map (fun kv => s!"- **{kv.1}:** {kv.2}"))
  let mappingsSection : List String :=
    if r.metziusMappings.isEmpty then []
    else
      let rows := r.metziusMappings.map fun m =>
        s!"- `{m.userDetail}` → `{m.mappedGeder}` **[{m.status.pretty}]** — {m.justification}"
      [ "", "#### *Metzius* → *Geder* Intake Bridge" ] ++ rows
  let disputes := r.activeDisputes
  let disputeLine :=
    if disputes.isEmpty then "None (*L'Kuli Alma* across all modeled *shitos*)"
    else String.intercalate "; " (disputes.map (fun d => s!"{d.title} [{d.source}]"))
  let posBlocks := r.positions.map fun pos =>
    let header :=
      if pos.assumptions.isEmpty then
        s!"#### Position: Unconditional (*L'Kuli Alma*) — `{pos.status.pretty}`"
      else
        let assumps := String.intercalate " AND " (pos.assumptions.map fun ds =>
          s!"{String.intercalate ", " ds.anchors} ({ds.label})")
        s!"#### Position: {assumps} — `{pos.status.pretty}`"
    let findingsBlock :=
      if pos.activeFindings.isEmpty then
        "- **Active Prohibitions (*Shemos Issur*):** None within checked domains"
      else
        let items := pos.activeFindings.map fun f =>
          s!"  - `{f.issur.pretty}` — **{f.severity.pretty}** ({f.anchor.ref}: {f.anchor.principle})"
        "- **Active Prohibitions (*Shemos Issur*):**\n" ++ String.intercalate "\n" items
    let boundaryBlock :=
      if pos.result.posekBoundaries.isEmpty then ""
      else
        let items := pos.result.posekBoundaries.map fun b =>
          s!"  - **[{b.citation.source}]** {b.question}"
        "\n- **Open *Posek* Boundaries (*Asei Lecha Rav*):**\n" ++ String.intercalate "\n" items
    let derivBlock :=
      if pos.derivations.isEmpty then
        "- **Constructive Derivation (*Shakla v'Tarya*):** _(none recorded)_"
      else
        let derivLines := pos.derivations.map (renderDerivationNodeMd 1)
        "- **Constructive Derivation (*Shakla v'Tarya*):**\n" ++ String.intercalate "\n" derivLines
    header ++ "\n" ++ findingsBlock ++ boundaryBlock ++ "\n" ++ derivBlock
  let checkedLine :=
    if r.checkedDomains.isEmpty then "_(none)_"
    else String.intercalate ", " r.checkedDomains
  let uncheckedBlock :=
    if r.uncheckedDomains.isEmpty then "  - _(none declared)_"
    else String.intercalate "\n" (r.uncheckedDomains.map (fun u => s!"  - {u}"))
  let metziusBlock :=
    if r.assumedMetzius.isEmpty then "  - _(none declared)_"
    else String.intercalate "\n" (r.assumedMetzius.map (fun m => s!"  - {m}"))
  let taintLine :=
    if r.taintReasons.isEmpty then
      "No receipt-level taint flags (run `lake exe AxiomAndShitaAudit` / CI for full-environment 0-`sorry` / 0-custom-axiom check)"
    else "TAINTED: " ++ String.intercalate "; " r.taintReasons
  String.intercalate "\n"
    ([ s!"## Teshuvah Receipt: {r.title}"
     , s!"_Schema v{r.schemaVersion} | Active Machlokos: {disputeLine}_"
     , ""
     , "### 1. Scenario (*Metzius*)"
     , factsBlock ] ++
     mappingsSection ++
     [ ""
     , "### 2. Verified Ruling & Proof Tree"
     , String.intercalate "\n\n" posBlocks
     , ""
     , "### 3. Audit Boundary (TCB & Scope)"
     , s!"- **Checked Domains:** {checkedLine}"
     , "- **Unchecked Domains** _(cannot weaken an `ASSUR`, but may add stricter D'Oraisa rungs or additional shemos issur with practical nafkah minahs; a `MUTAR [SCOPED]` holds ONLY within checked domains)_:"
     , uncheckedBlock
     , "- **Assumed *Metzius* & Model TCB:**"
     , metziusBlock
     , s!"- **Receipt Taint Status:** {taintLine}"
     ])

/-! ### Canonical Zero-Dependency RFC 8259 JSON Renderer -/

private def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _  => 'f'

/-- RFC 8259-compliant JSON character escaping (handles quotes, backslashes,
common escapes, and all remaining U+0000–U+001F control characters). -/
private def jsonEscapeChar (c : Char) : String :=
  match c with
  | '"'  => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _    =>
    let n := c.toNat
    if n < 0x20 then
      String.ofList ['\\', 'u', '0', '0', hexDigit (n / 16), hexDigit (n % 16)]
    else
      String.singleton c

private def jsonStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map jsonEscapeChar) ++ "\""

private def jsonArr (items : List String) : String :=
  "[" ++ String.intercalate ", " items ++ "]"

private def jsonObj (fields : List (String × String)) : String :=
  "{" ++ String.intercalate ", " (fields.map (fun kv => s!"{jsonStr kv.1}: {kv.2}")) ++ "}"

private def jsonKvList (kvs : List (String × String)) : String :=
  jsonArr (kvs.map (fun kv => jsonObj [("key", jsonStr kv.1), ("value", jsonStr kv.2)]))

private def MetziusMapping.renderJson (m : MetziusMapping) : String :=
  jsonObj
    [ ("user_detail", jsonStr m.userDetail)
    , ("mapped_geder", jsonStr m.mappedGeder)
    , ("status", jsonStr m.status.jsonTag)
    , ("status_label", jsonStr m.status.pretty)
    , ("justification", jsonStr m.justification) ]

private def SourceAnchor.renderJson (a : SourceAnchor) : String :=
  jsonObj
    [ ("id", jsonStr a.id)
    , ("corpus", jsonStr a.corpus.jsonTag)
    , ("division", jsonStr a.division)
    , ("ref", jsonStr a.ref)
    , ("principle", jsonStr a.principle) ]

private def DisputeSide.renderJson (ds : DisputeSide) : String :=
  jsonObj
    [ ("dispute_id", jsonStr ds.dispute.id)
    , ("title", jsonStr ds.dispute.title)
    , ("source", jsonStr ds.dispute.source)
    , ("setting", if ds.setting then "true" else "false")
    , ("label", jsonStr ds.label)
    , ("anchors", jsonArr (ds.anchors.map jsonStr)) ]

private def IssurFinding.renderJson (f : IssurFinding) : String :=
  jsonObj
    [ ("issur", jsonStr f.issur.jsonTag)
    , ("issur_label", jsonStr f.issur.pretty)
    , ("severity", jsonStr f.severity.jsonTag)
    , ("severity_label", jsonStr f.severity.pretty)
    , ("severity_rank", toString f.severity.rank)
    , ("anchor", f.anchor.renderJson) ]

private def PosekBoundary.renderJson (b : PosekBoundary) : String :=
  jsonObj
    [ ("issur", jsonStr b.issur.jsonTag)
    , ("source", jsonStr b.citation.source)
    , ("question", jsonStr b.question) ]

private def DerivationNode.renderJson : DerivationNode → String
  | .node ruleId conclusion anchor witnesses disputesUsed premises =>
    jsonObj
      [ ("rule_id", jsonStr ruleId)
      , ("conclusion", jsonStr conclusion)
      , ("anchor", anchor.renderJson)
      , ("witnesses", jsonKvList witnesses)
      , ("disputes_used", jsonArr (disputesUsed.map DisputeSide.renderJson))
      , ("premises", jsonArr (renderJsonList premises)) ]
where
  renderJsonList : List DerivationNode → List String
    | [] => []
    | x :: xs => x.renderJson :: renderJsonList xs

private def CertifiedPosition.renderJson (p : CertifiedPosition) : String :=
  jsonObj
    [ ("assumptions", jsonArr (p.assumptions.map DisputeSide.renderJson))
    , ("status", jsonStr p.status.jsonTag)
    , ("status_label", jsonStr p.status.pretty)
    , ("ruling", jsonStr p.result.ruling.pretty)
    , ("active_findings", jsonArr (p.activeFindings.map IssurFinding.renderJson))
    , ("posek_boundaries", jsonArr (p.result.posekBoundaries.map PosekBoundary.renderJson))
    , ("derivations", jsonArr (p.derivations.map DerivationNode.renderJson)) ]

/-- Render a `PsakReceipt` as canonical, machine-checkable Schema v1 JSON. -/
def PsakReceipt.renderJson (r : PsakReceipt) : String :=
  jsonObj
    [ ("schema_version", toString r.schemaVersion)
    , ("title", jsonStr r.title)
    , ("is_kuli_alma", if r.isKuliAlma then "true" else "false")
    , ("scenario_facts", jsonKvList r.scenarioFacts)
    , ("metzius_mappings", jsonArr (r.metziusMappings.map MetziusMapping.renderJson))
    , ("checked_domains", jsonArr (r.checkedDomains.map jsonStr))
    , ("unchecked_domains", jsonArr (r.uncheckedDomains.map jsonStr))
    , ("assumed_metzius", jsonArr (r.assumedMetzius.map jsonStr))
    , ("taint_reasons", jsonArr (r.taintReasons.map jsonStr))
    , ("active_disputes", jsonArr (r.activeDisputes.map (fun d => jsonStr d.id)))
    , ("positions", jsonArr (r.positions.map CertifiedPosition.renderJson)) ]

/-! ### Structural Receipt Diffing (*Nafkah Minah* Explorer & CI Regression Gate) -/

/-- Structural diff between two `PsakReceipt`s (`base` vs. `head`), covering
per-position status/finding swaps, disputes, full `PosekBoundary` metadata,
TCB/scope changes, *Metzius*→*Geder* mapping changes, taint changes, and derivation divergences. -/
structure ReceiptDiff where
  baseTitle : String
  headTitle : String
  statusChanges : List String
  addedDisputes : List String
  removedDisputes : List String
  addedFindings : List String
  removedFindings : List String
  boundaryChanges : List String
  scopeChanges : List String
  taintChanges : List String
  firstDivergingRules : List (String × String)
  deriving DecidableEq, Repr

def ReceiptDiff.hasChanges (d : ReceiptDiff) : Bool :=
  !d.statusChanges.isEmpty || !d.addedDisputes.isEmpty || !d.removedDisputes.isEmpty ||
    !d.addedFindings.isEmpty || !d.removedFindings.isEmpty ||
    !d.boundaryChanges.isEmpty || !d.scopeChanges.isEmpty ||
    !d.taintChanges.isEmpty || !d.firstDivergingRules.isEmpty

private def findFirstDivergingPair : List String → List String → Option (String × String)
  | [], [] => none
  | x :: _, [] => some (x, "<none>")
  | [], y :: _ => some ("<none>", y)
  | x :: xs, y :: ys =>
    if x == y then findFirstDivergingPair xs ys else some (x, y)

private def formatPositionKey (p : CertifiedPosition) : String :=
  if p.assumptions.isEmpty then "L'Kuli Alma"
  else String.intercalate " & " (p.assumptions.map (fun ds => s!"{ds.dispute.id}={ds.setting}"))

private def formatPositionStatus (p : CertifiedPosition) : String :=
  s!"[{formatPositionKey p}] {p.status.pretty}"

private def formatFindingSummary (posKey : String) (f : IssurFinding) : String :=
  s!"[{posKey}] {f.issur.pretty} [{f.severity.pretty}] ({f.anchor.id})"

private def formatBoundarySummary (posKey : String) (b : PosekBoundary) : String :=
  s!"[{posKey}] {b.issur.pretty} ({b.citation.source}): {b.question}"

/-- Compare two `PsakReceipt`s structurally across per-position status tiers,
per-position active *shemos issur*, active *machlokos*, full `PosekBoundary`s,
TCB/scope/mapping lists, taint flags, and derivation rule sequences. -/
def diffReceipts (base head : PsakReceipt) : ReceiptDiff :=
  let baseStatuses := base.positions.map formatPositionStatus
  let headStatuses := head.positions.map formatPositionStatus
  let statusChanges :=
    if baseStatuses == headStatuses then []
    else [s!"base={String.intercalate "; " baseStatuses} -> head={String.intercalate "; " headStatuses}"]
  let baseDisps := base.activeDisputes.map (fun d => d.id)
  let headDisps := head.activeDisputes.map (fun d => d.id)
  let addedDisputes := headDisps.filter (fun id => !baseDisps.contains id)
  let removedDisputes := baseDisps.filter (fun id => !headDisps.contains id)
  let baseFindings := base.positions.flatMap (fun p =>
    let k := formatPositionKey p
    p.activeFindings.map (formatFindingSummary k))
  let headFindings := head.positions.flatMap (fun p =>
    let k := formatPositionKey p
    p.activeFindings.map (formatFindingSummary k))
  let addedFindings := headFindings.filter (fun s => !baseFindings.contains s)
  let removedFindings := baseFindings.filter (fun s => !headFindings.contains s)
  let baseBounds := base.positions.flatMap (fun p =>
    let k := formatPositionKey p
    p.result.posekBoundaries.map (formatBoundarySummary k))
  let headBounds := head.positions.flatMap (fun p =>
    let k := formatPositionKey p
    p.result.posekBoundaries.map (formatBoundarySummary k))
  let boundaryChanges :=
    if baseBounds == headBounds then []
    else [s!"base={String.intercalate "; " baseBounds} -> head={String.intercalate "; " headBounds}"]
  let scopeChanges : List String :=
    (if base.checkedDomains == head.checkedDomains then []
     else [s!"checkedDomains changed"]) ++
    (if base.uncheckedDomains == head.uncheckedDomains then []
     else [s!"uncheckedDomains changed"]) ++
    (if base.assumedMetzius == head.assumedMetzius then []
     else [s!"assumedMetzius changed"]) ++
    (if base.metziusMappings == head.metziusMappings then []
     else [s!"metziusMappings changed"])
  let taintChanges : List String :=
    if base.taintReasons == head.taintReasons then []
    else [s!"base=[{String.intercalate ", " base.taintReasons}] -> head=[{String.intercalate ", " head.taintReasons}]"]
  let baseRules := base.positions.flatMap (fun p => p.derivations.flatMap DerivationNode.collectRuleIds)
  let headRules := head.positions.flatMap (fun p => p.derivations.flatMap DerivationNode.collectRuleIds)
  let firstDivergingRules :=
    match findFirstDivergingPair baseRules headRules with
    | none => []
    | some pair => [pair]
  { baseTitle := base.title
    headTitle := head.title
    statusChanges := statusChanges
    addedDisputes := addedDisputes
    removedDisputes := removedDisputes
    addedFindings := addedFindings
    removedFindings := removedFindings
    boundaryChanges := boundaryChanges
    scopeChanges := scopeChanges
    taintChanges := taintChanges
    firstDivergingRules := firstDivergingRules }

/-- Render a `ReceiptDiff` as a concise Markdown *Nafkah Minah* / Regression report. -/
def ReceiptDiff.renderMarkdown (d : ReceiptDiff) : String :=
  if !d.hasChanges then
    s!"### Receipt Diff: `{d.baseTitle}` vs. `{d.headTitle}`\n- No halachic, TCB, or derivation differences."
  else
    let lines : List String :=
      [ s!"### Receipt Diff (*Nafkah Minah*): `{d.baseTitle}` vs. `{d.headTitle}`" ] ++
      (d.statusChanges.map (fun s => s!"- **Status Change:** {s}")) ++
      (d.addedFindings.map (fun s => s!"- **Added Prohibition:** + {s}")) ++
      (d.removedFindings.map (fun s => s!"- **Removed Prohibition:** - {s}")) ++
      (d.addedDisputes.map (fun s => s!"- **Added Active Machlokes:** + {s}")) ++
      (d.removedDisputes.map (fun s => s!"- **Removed Active Machlokes:** - {s}")) ++
      (d.boundaryChanges.map (fun s => s!"- **Posek Boundary Change:** {s}")) ++
      (d.scopeChanges.map (fun s => s!"- **Scope / TCB Change:** {s}")) ++
      (d.taintChanges.map (fun s => s!"- **Taint Change:** {s}")) ++
      (d.firstDivergingRules.map (fun p => s!"- **First Diverging Proof Step:** `{p.1}` vs. `{p.2}`"))
    String.intercalate "\n" lines

end HalachaLib
