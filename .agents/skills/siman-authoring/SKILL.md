---
name: siman-authoring
description: Step-by-step recipe for authoring or upgrading a Shulchan Aruch Siman in torah-lean using the 3-tier Spec/Text/Proofs TCB layout, verbatim Hebrew primary sources, Ontology vs. Siman-local types, finite SA gadarim vs. MetziusMapping bridge, Rule A exhaustive matching, fine-grained DoraisaRung/IssurFinding, trace-guided DisputeTree, PosekBoundary, and 4-part PsakReceipt verification.
---

# Siman Authoring Skill (`torah-lean`)

Use this skill whenever adding a new *Shulchan Aruch* Siman (e.g., YD 88, 89, 91, 105, OC 318) or upgrading an existing Siman (e.g., adding fine-grained *gadarim* or extracting `Text/`).

---

## Step 1 — Fetch Verbatim Hebrew Primary Sources & Pin Anchors FIRST

**NEVER write halachic rules or Hebrew quotes from memory.** (Historical lesson: formalizing YD 87:5 from memory inverted SA's explicit `"אף על פי שהיא מעורה בגידים — מותר לאכלה בחלב"` vs. Shach s.k. 10 & Taz s.k. 6 until verbatim Hebrew was fetched!)

1. Fetch the **exact verbatim Hebrew** of *Shulchan Aruch*, *Rema*, and key *Shach* / *Taz* *se'ifim ketanim* (e.g., from Wikisource / Sefaria) for every Se'if in scope.
2. Update `docs/sources/<Chelek>_anchors.md` (e.g., `docs/sources/YD_anchors.md`):
   - Assign canonical `SourceAnchor.id` strings (`<CORPUS>.<CHEL>.<SIMAN>.<SEIF>.<slug>`, e.g., `SA.YD.87.5.meorah_bgidin_mechaber`, `SHACH_TAZ.YD.87.5.meorah_bgidin`).
   - Record `SourceCorpus` (`shulchan_aruch`, `rema`, `shach`, `taz`, `rambam`, `nosei_keilim`, `chumash`, `talmud_bavli`) and `division` (`"YD"`, `"OC"`, `"Ma'achalos Asuros"`, etc. — never embed `YD` inside `SourceCorpus`).
   - Record exact `ProhibitionSeverity` / `DoraisaRung` (`derabanan`, `doraisa .issurAseh`, `doraisa .lav`, `doraisa .kares`, …, or `doraisa .unspecified` when only coarse Torah status is known — **never** fabricate `.lav`).
   - Record every active `DisputeMeta.id` and `PosekBoundary` trigger (*Hefsed Merubah*, *Sha'as HaDchak*, open *safek*).

---

## Step 2 — Enforce the 3-Tier `Spec/` + `Text/` + `Proofs/` Layout (+ Optional Tier-4 `Lomdus/`)

Every Siman MUST follow the 3-tier audit layout so each tier has a tiny, dedicated auditor:

```text
HalachaLib/
├── Ontology.lean                    # Tier 1: Shared species-typed Cheftza types ONLY (no .pretty!)
├── Spec/<Chelek>/SimanXX.lean       # Tier 1: Pure Halachic Law (Rule 0 per-se'if; Talmid Chacham audit)
├── Text/Ontology.lean               # Tier 2: Shared .pretty & scenario-fact formatters
├── Text/<Chelek>/SimanXX.lean       # Tier 2: SourceAnchor cards, DisputeMeta labels, .pretty (LLM/engineer audit)
├── Proofs/<Chelek>/SimanXX.lean     # Tier 3: Constructive derivations, receipts & theorems (Lean kernel ONLY)
├── <Chelek>/SimanXX.lean            # Thin re-export barrel (import Spec + Text + Proofs)
└── Lomdus/<Topic>Models.lean        # Tier 4 (optional): Pluggable ta'amei ha'din / chakirah models + nafkah minah diffs
```

*(Escape hatch: if a giant Siman's pure `Spec/` ever exceeds ~600–800 lines, promote it into a `Spec/<Chelek>/SimanXX/` folder re-exported by `SimanXX.lean`.)*

### 2A. Tier 1 — `HalachaLib/Spec/<Chelek>/SimanXX.lean` (Pure Halachic Law — *Talmid Chacham* Audit)
- **Strict One-Way Imports:** Import ONLY `HalachaLib.Core`, `HalachaLib.Ontology` (or topic `Ontology/<Topic>.lean`), and other `HalachaLib.Spec.*` modules. **NEVER** import `HalachaLib.Text.*`, `HalachaLib.Proofs.*`, `Tests.*`, or `Cli.*`!
- **Zero Strings & Zero Proofs:** ZERO string literals in executable code, ZERO `SourceAnchor` definitions, ZERO `DisputeMeta` prose records, ZERO `.pretty` formatters, ZERO `DisputeTree` plumbing, ZERO `theorem`/`lemma` declarations!
- **Rule 0 — One Se'if = One Lean Function inside Isolated `namespace SeifNN` Blocks (~6–25 lines of Lean each):**
  - **NEVER** group multiple se'ifim into a combined `namespace SeifXX_YY` block! Give each modeled se'if its own `namespace SeifNN` and named `seif_<siman>_<seif>_<slug>` function.
  1. Quote the **exact verbatim Hebrew** of *Shulchan Aruch* & *Rema* (and key *Shach*/*Taz* quotes where contested) in a `/-! ... -/` block directly above the function.
  2. Define only the atomic single-field `class *Rule where ... : Bool` typeclasses owned by that Se'if.
  3. Define tiny, pure rule functions returning pure domain enums (e.g., `MeatBasarClass`, `MilkTier`, `Ruling`, `RennetOutcome`, `Siman89Outcome` — NOT string-bearing `Citation`s!).
- **Clean Compose Layer:** Keep `classify*` / `eval*` factored cleanly (match the smaller orthogonal dimension first to avoid copy-paste bloat while staying 100% Rule A exhaustive).
- **Ontology vs. Siman-Local Types:**
  - Put **shared species-typed physical *cheftza* vocabulary** ("what is sitting on the counter", reused across Simanim) in `HalachaLib/Ontology.lean` — e.g., species-typed `MeatPortion` (`MammalPart`, `PoultryPart`, `SimpleAnimalPart`, `HumanPart`), mammal-only `MilkSubstance` (`MammalKind`), orthogonal `ShechitaStatus`, `CookingMethod`, `StirringState`, `PotQueryKind`, `UtensilQuery`, `UtensilCookingVols` — making impossible states (cow eggs, chicken fetuses, fish milk, *neveilah* fish) unrepresentable at compile time.
  - Put **Siman-specific halachic classifications** ("which bucket this Siman puts it in", like `MeatBasarClass`, `MilkTier`, `RennetOutcome`, `PriorMeatItem`) at the top of `Spec/<Chelek>/SimanXX.lean`.

### 2B. Tier 2 — `HalachaLib/Text/<Chelek>/SimanXX.lean` (Text & Citations — LLM/Engineer Audit)
- **Strict One-Way Imports:** Import `Core`, `Ontology`, `Text.Ontology`, and `Spec.<Chelek>.SimanXX`. **NEVER** import `Proofs.*`, `Tests.*`, or `Cli.*`!
- Organize into 4 crisp sections (~150–250 lines total):
  1. **Display Helpers** (Rule A exhaustive `.pretty` formatters for Siman-local enums and `toScenarioFacts`; always delegate species wording to `MeatPortion.pretty` rather than hardcoding `"beef"`).
  2. **`DisputeMeta` Display Cards** (`trueLabel`, `trueAnchors`, `falseLabel`, `falseAnchors`).
  3. **`SourceAnchor` Citation Cards** grouped in matching `namespace SeifNN` blocks (100% synced verbatim with `docs/sources/YD_anchors.md`).
  4. **Scope/TCB Lists & Citation Adapters** (`checkedDomains`, `uncheckedDomains`, `assumedMetzius`, and thin adapters mapping pure `Spec/` outcomes to citation-bearing `ScopedVerdict`s when needed).

### 2C. Tier 3 — `HalachaLib/Proofs/<Chelek>/SimanXX.lean` (Kernel-Checked Proofs & Receipts)
- Imports `Spec.<Chelek>.SimanXX`, `Text.<Chelek>.SimanXX`, and baseline `Proofs.*` when composing.
- Contains:
  1. **Constructive `Type`-valued Inductive Derivations (`*Deriv ... : ScopedVerdict → Type`)**: Every `ASSUR`, `MUTAR` (`.notApplicable`), and `needsPosek` constructor binds directly to its `SourceAnchor`, `List IssurFinding`, and `DerivationNode` renderer — making citation drift structurally impossible. **NEVER** write a separate post-hoc citation lookup function.
  2. **Trace-Guided `DisputeTree CertifiedStep` Evaluator** (`deriveSimanXXStepTree`) + exact trace-equivalence theorem (`*Tree_eval`) proving agreement with the Spec evaluator on **BOTH** `floorRuling` AND `isNeedsPosek` (`PosekBoundary` preservation).
  3. **4-Part `PsakReceipt` Entrypoints** via `composeCompoundReceipt` (or direct `PsakReceipt` builder) with explicit `checkedDomains`, `uncheckedDomains`, `assumedMetzius`, and optional `metziusMappings`.
  4. **All Four Mandatory Invariant Classes (Rule B)** — see Step 4.

### 2D. `HalachaLib/<Chelek>/SimanXX.lean` (Re-Export Barrel) & Optional Tier 4 (`HalachaLib/Lomdus/`)
- Thin barrel importing `Spec`, `Text`, and `Proofs`, exported from `HalachaLib.lean`.
- Optional **Tier-4 `HalachaLib/Lomdus/<Topic>Models.lean`**: encode competing conceptual theories (*ta'amei ha'din* / *chakiros*, e.g., pure Rashi vs. pure Rambam vs. normative SA/Rema synthesis) over a shared physical *metzius* record, with kernel-checked `compare*` *nafkah minah* theorems.

---

## Step 3 — Model *Metzius* vs. *Geder* Honestly

Do **NOT** pollute Lean sum types with unbounded real-world product names (`oatMilk`, `impossibleBurger`, `microwave`, `airFryer`).

1. **Finite SA *Gadarim* in Lean:** Model the exact finite halachic predicates defined in *Shulchan Aruch* (`MeatPortion`, `UnlaidEggState`, `CookingMethod`, `MilkSubstance`, `CheeseRennet`, `FlavorKind`, `StirringState`, `PotQueryKind`, `UtensilQuery`), making illegal states unrepresentable.
2. **Real-World *Metzius* via `MetziusMapping` Bridge (`HalachaLib/Core.lean`):**
   - `.exactGeder`: Direct physical match to an explicit SA *geder* (e.g., `מעורה בגידין` → `UnlaidEggState.attachedToGidin = true`).
   - `.justifiedAbstraction`: Well-established modern abstraction with explicit halachic rationale (e.g., `"oat milk" ↦ pareveSubstitute` under Rema YD 87:3).
   - `.contestedSafek`: Disputed among contemporary *poskim* (e.g., `"microwave" ↦ CookingMethod.smoked`). `PsakReceipt.withMetziusMappings` **automatically** adds a visible entry to `taintReasons` AND appends an explicit `PosekBoundary` upgrading every position's status (proved by `withMetziusMappings_contested_never_mutarScoped`).

---

## Step 4 — Mandatory Structural & Halachic Engineering Rules

### Rule A — Zero Wildcard Catch-Alls (`_ =>`) on Core Domain Sum Types
Never write `| _ => .notApplicable`, `| _ => .mutar`, or `| _ => false` over `MeatPortion`, `MammalKind`, `MammalPart`, `PoultryPart`, `SimpleAnimalPart`, `HumanPart`, `ShechitaStatus`, `MilkSubstance`, `CookingMethod`, `MixtureState`, `MixtureAction`, `DropIssurKind`, `StirringState`, `PotQueryKind`, `UtensilQuery`, `FlavorKind`, `CheeseRennet`, `UnlaidEggState`, `RulingContext`, `KosherLivestock`, `IngredientStatus`, `TransferredFlavor`, or any Siman `*Geder` enum. Update `DOMAIN_SUM_TYPES` & `DOMAIN_CONSTRUCTORS` in `ci/audit_guards.sh` whenever adding new core domain sum types!

### Rule B — Four Mandatory Kernel-Checked Theorem Classes in `Proofs/`
1. **Adversarial Safety Invariants:** Intrinsically forbidden inputs (`behemahTemeah`, `.human` flesh, `Beryah` even at `volume = 0`, `nonKosherIssur`, sole forbidden `Ma'amid`) can NEVER evaluate to `.mutar`.
2. **Monotonicity / No-Downgrade Invariants:** Aggravating factors (`deliberateMixLchatchila`, `isCharif := true`, `hasActualResidueBein := true`, `stirring := .stirredLaterOnly` vs. `.stirredOrCoveredInitially`) can NEVER decrease `floorRuling.severity`.
3. **Tier-Ceiling & Boundary Invariants:** Purely Rabbinic mechanisms can NEVER emit `.assur .doraisa`; prove exact `volume = 0` behavior (`rennet_zero_vol_always_mutar`, `beryah_never_nullified_at_any_volume`).
4. **Metadata, Soundness & Dispute-Resolution Consistency:**
   - Exact equivalence between `*Deriv` and Spec `eval` on BOTH `floorRuling` AND `isNeedsPosek`.
   - Exact trace-equivalence (`*Tree_eval`), zero empty citation receipts (`combineVerdictTrees_nonempty_receipts`), and universal *L'Kuli Alma* theorem.
   - Anti-drift regression theorems asserting exact `anchor.id`, `collectRuleIds`, and fine-grained `DoraisaRung` preservation (e.g., `Dam [Kares]` never downgraded behind `Pork [Lav]`).

### Rule C — Single-Topic `ScopedVerdict` & Fine-Grained `IssurFinding`
- Every topic module returns `ScopedVerdict` (`.notApplicable`, `.applies`, `.needsPosek`).
- Emit exact `IssurFinding`s (`⟨issur, severity, anchor⟩`) preserving every active *shem issur* and `DoraisaRung`.
- Never emit bare `MUTAR` in receipts — `deriveStatusTier` enforces `ASSUR [FLOOR: ...]`, `MUTAR [SCOPED — checked domains only]`, and `POSEK BOUNDARY [Formal Floor: ...]`.

### Trace-Guided `DisputeTree` & *M'Mah Nafshach* Collapse
- Query disputes lazily via `DisputeTree.ask d` ONLY on control-flow paths that consult `d` (never enumerate $2^N$ `allConfigs`).
- Compose multi-module trees with `combineCertifiedTrees` / `composeCompoundReceipt` (using `Core.kuli_alma_convergence` on equal-outcome differing branches).
- Record ALL consulted `DisputeSide`s in `DerivationNode.disputesUsed : List DisputeSide`.
- Register every new `DisputeMeta.id` in `canonicalProfiles` inside `Tests/AxiomAndShitaAudit.lean` so multi-Siman resolutions filter synthetic cross-shita combinations cleanly.

---

## Step 5 — Verification Checklist (Run Before Opening / Merging PR)

```bash
./ci/audit_guards.sh --self-test
./ci/audit_guards.sh
lake build
lake exe AxiomAndShitaAudit
lake exe ExhaustiveHarness
lake exe AskPsak --smoke
```

1. Confirm `0` warnings (`-DwarningAsError=true`) and `0 sorry, 0 trustCompiler, 0 custom axioms` across `HalachaLib`, `Tests`, and `Cli`.
2. Confirm `0` grouped `SeifXX_YY` namespaces under `HalachaLib/Spec/`.
3. Confirm `100%` of `SourceAnchor.id` and `DisputeMeta.id` strings match `docs/sources/YD_anchors.md` verbatim.
4. Add golden *teshuvah* theorems to `Tests/GoldenTeshuvos.lean`, exhaustive combinatorial sweeps to `Tests/ExhaustiveHarness.lean`, canonical profile mappings to `Tests/AxiomAndShitaAudit.lean`, and CLI subcommands/presets to `Cli/AskPsakLib.lean`.
5. Run **Tier-2 `text-drift-audit`** (`.agents/skills/text-drift-audit/SKILL.md`) and **Blind `halacha-boundary-audit`** (`.agents/skills/halacha-boundary-audit/SKILL.md`).
