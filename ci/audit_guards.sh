#!/usr/bin/env bash
# ==============================================================================
# ci/audit_guards.sh — Anneal-Grade Static Integrity & Boundary Guardrails
#
# Zero-external-dependency (bash + python3 stdlib) CI verifier for torah-lean:
#   Check 1: Comment- & string-aware scan for banned trust-bypass constructs
#            (@[implemented_by], @[extern], @[csimp], sorry, admit, axiom,
#             partial, unsafe across HalachaLib/, Tests/, & Cli/,
#             native_decide / ofReduceBool / ofReduceNat / lcProof / trustCompiler)
#   Check 2: One-way HalachaLib/Spec/ -> HalachaLib/Proofs/ & Tests/ import boundary
#   Check 3: Mechanical Rule A wildcard-match lint on core domain sum types
#            (supports explicit `-- audit:allow-wildcard(<reason>)` opt-out)
#   Check 4: Per-SeifNN namespace SHA-256 hash manifest (--manifest / --manifest-json)
#   Check 5: Golden receipt regression hook (--check-golden) & --self-test suite
# ==============================================================================
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DEFAULT_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
SCRIPT_PATH="${SCRIPT_DIR}/$(basename "${BASH_SOURCE[0]}")"

exec python3 - "${DEFAULT_ROOT}" "${SCRIPT_PATH}" "$@" <<'PYEOF'
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

# ------------------------------------------------------------------------------
# Core Domain Sum Types, Wrappers & Constructors (Rule A Enforcement)
# ------------------------------------------------------------------------------

DOMAIN_SUM_TYPES: Set[str] = {
    "AnimalKind",
    "AnimalPart",
    "KosherLivestock",
    "ShechitaStatus",
    "MammalKind",
    "MammalPart",
    "PoultryPart",
    "SimpleAnimalPart",
    "HumanPart",
    "MeatPortion",
    "MilkSubstance",
    "CookingMethod",
    "MixtureState",
    "MixtureAction",
    "DropIssurKind",
    "StirringState",
    "PotQueryKind",
    "UtensilQuery",
    "FlavorKind",
    "FlavorStatus",
    "IngredientStatus",
    "TransferredFlavor",
    "CheeseRennet",
    "UnlaidEggState",
    "RulingContext",
    "TableRole",
    "TableMeatPresence",
    "TableDairyPresence",
    "DinerSetup",
    "TableHeker",
    "PriorMeatItem",
    "PriorDairyItem",
    "NextMeatTarget",
    "NextDairyTarget",
    "KinuachFood",
    "HandCleanState",
    "SurfaceOrKnifeQuery",
}

# Wrapper structs whose fields hold core domain sum types
DOMAIN_WRAPPER_TYPES: Dict[str, Set[str]] = {
    "FoodMixture": {"meat", "liquid", "ctx"},
    "ChananDropScenario": {"dropKind", "stirring"},
    "CookedPot": {"ctx", "queryKind"},
    "Utensil": {"absorbed"},
    "TableScenario": {"role", "meat", "dairy", "diners", "heker"},
    "AfterMeatScenario": {"priorMeat", "nextDairy"},
    "AfterDairyScenario": {"priorDairy", "nextMeat", "hands", "kinuach"},
}

ALL_DOMAIN_TYPE_NAMES: Set[str] = DOMAIN_SUM_TYPES | set(DOMAIN_WRAPPER_TYPES.keys())

# Known constructors of our core domain sum types
DOMAIN_CONSTRUCTORS: Set[str] = {
    # KosherLivestock
    "shor", "seh", "ez",
    # MeatPortion / MammalKind
    "behemahTehorah", "behemahTemeah", "chayahTehorah", "ofTahor",
    "dagTahor", "chagavTahor", "human",
    # ShechitaStatus
    "kosher", "neveilah", "treifah",
    # MammalPart / PoultryPart / SimpleAnimalPart / HumanPart
    "flesh", "shalilFetus", "nonFleshStructural", "blood",
    "eggFinished", "eggUnfinishedYolkOnly", "eggUnlaid",
    # MilkSubstance
    "liveAnimalMilk", "deadAnimalMilk", "maleAnimalMilk",
    "rawWheyNesiuvai", "boiledClearWheyWater",
    "stomachMilkTzalul", "stomachMilkKarush", "pareveSubstitute",
    # CookingMethod
    "fire", "smoked", "hotSprings",
    # MixtureState
    "cold", "cooked",
    # MixtureAction
    "cook", "eat", "benefit",
    # DropIssurKind & StirringState (YD 92)
    "milkOnMeat", "otherTorahIssur",
    "stirredOrCoveredInitially", "stirredLaterOnly", "neverStirredOrCovered",
    # PotQueryKind (YD 99:5)
    "eatAccidentalMixture", "deliberateMixLchatchila", "eatAfterDeliberateBitul",
    # UtensilQuery (YD 103:5)
    "cookLchatchilaInPot", "eatAlreadyCookedFood",
    # FlavorKind / FlavorStatus
    "pareve", "meat", "dairy", "nonKosherIssur",
    # IngredientStatus
    "permitted", "forbidden",
    # TransferredFlavor
    "directResidue", "fullDegreeFromCharif", "secondDegreeNatBarNat", "lifgamStale",
    # CheeseRennet
    "stomachMilkSaltedCurdledKarush", "stomachMilkSaltedLiquidTzalul",
    "kosherStomachSkinOrHaKeivah", "forbiddenStomachSkinNeveilah",
    # RulingContext
    "lchatchila", "bdieved",
    # TableRole (YD 88)
    "eatingTable", "prepOrStagingTable",
    # TableMeatPresence (YD 88)
    "kosherLivestock", "chayahOrOf", "pareveOrFish",
    # DinerSetup (YD 88)
    "singleDiner", "twoStrangers", "twoAcquainted", "twoAcquaintedStrictNonSiblings",
    # TableHeker (YD 88)
    "separateTablecloths", "dedicatedUnusedBread", "breadBeingEaten",
    "unusualDrinkingVesselUsed", "objectNotNormallyThere", "objectNormallyThere",
    # Siman 89
    "solidMeatLivestockOrChayah", "solidMeatPoultry", "chewedMeatForInfant",
    "meatFat", "meatDishOrBroth", "pareveCookedInMeatPot",
    "softCheeseOrMilk", "hardAgedCheese", "dairyDishTavshil",
    "livestockOrChayah", "poultry",
    "actualCheeseOrMilk", "dairyTavshil",
    "breadOrValidSolid", "flourDatesOrLeafyVeg",
    "unwashedUninspected", "inspectedCleanDaytime", "inspectedCleanNighttime",
    "washedWithWater", "washedWithNonWaterLiquid",
    "leftoverDairyBreadOnTableBeforeMeat", "eatOppositeOnUsedTablecloth",
    "cutColdOppositeFoodWithUsedKnife", "cutBreadForDairyWithMeatKnife",
}

ALLOW_WILDCARD_RE = re.compile(r"--\s*audit:allow-wildcard\(\s*[^)\s][^)]*\)")


# ------------------------------------------------------------------------------
# Lean 4 Comment-, String-, Char-, and Name-Literal-Aware Lexer
# ------------------------------------------------------------------------------

def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'", "!", "?") or ord(ch) > 127


def strip_lean_comments_only(src: str) -> str:
    """Strip `-- ...` and nested `/- ... -/` comments while preserving strings & newlines."""
    out: List[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    in_string = False
    in_raw_hashes: Optional[int] = None

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_raw_hashes is not None:
            if ch == '"' and src[i + 1 : i + 1 + in_raw_hashes] == "#" * in_raw_hashes:
                out.append(src[i : i + 1 + in_raw_hashes])
                i += 1 + in_raw_hashes
                in_raw_hashes = None
            else:
                out.append(ch)
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(src[i : i + 2])
                i += 2
            elif ch == '"':
                out.append(ch)
                in_string = False
                i += 1
            else:
                out.append(ch)
                i += 1
            continue

        # Not in comment or string
        if ch == "-" and nxt == "-":
            # Line comment
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        # Raw string r#"..."#
        if ch == "r" and nxt == "#" and (i == 0 or not _is_ident_char(src[i - 1])):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j < n and src[j] == '"':
                in_raw_hashes = j - (i + 1)
                out.append(src[i : j + 1])
                i = j + 1
                continue

        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def strip_lean_lexical(src: str, strip_name_literals: bool = True) -> Tuple[str, Set[int]]:
    """
    Replace comments (`--`, nested `/- ... -/`), string literal text (preserving
    `{...}` interpolation expressions inside `s!"..."`), char literals, and
    optionally backtick `Name` literals (e.g. `` `sorryAx ``) with spaces while
    preserving exact line numbers and column indentation.

    Returns (stripped_source, allow_wildcard_lines) where `allow_wildcard_lines`
    is the 1-indexed set of lines containing `-- audit:allow-wildcard(<reason>)`.
    """
    out: List[str] = []
    allow_lines: Set[int] = set()
    n = len(src)
    i = 0
    line_no = 1
    block_depth = 0

    # Stack of interpolated-string frames: each frame tracks brace nesting inside s!"..."
    # None -> not in interpolated string; int >= 0 -> brace depth inside an active { ... } interpolation
    interp_brace_stack: List[int] = []

    def emit_blank(text: str) -> None:
        nonlocal line_no
        for c in text:
            if c == "\n":
                out.append("\n")
                line_no += 1
            else:
                out.append(" ")

    def scan_string(start: int, is_interp: bool) -> int:
        """Scan a string starting right after the opening `"` until closing `"` or `{`."""
        nonlocal line_no
        j = start
        while j < n:
            c = src[j]
            if c == "\\" and j + 1 < n:
                emit_blank(src[j : j + 2])
                j += 2
                continue
            if c == '"':
                out.append(" ")
                return j + 1
            if is_interp and c == "{":
                # Enter interpolated code expression!
                out.append(" ")
                interp_brace_stack.append(1)
                return j + 1
            if c == "\n":
                out.append("\n")
                line_no += 1
            else:
                out.append(" ")
            j += 1
        return j

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        # Inside nested block comment
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                line_no += 1
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        # Inside an `{...}` interpolation of an `s!"..."` string
        if interp_brace_stack:
            if ch == "{":
                interp_brace_stack[-1] += 1
                out.append(ch)
                i += 1
                continue
            if ch == "}":
                interp_brace_stack[-1] -= 1
                if interp_brace_stack[-1] == 0:
                    interp_brace_stack.pop()
                    out.append(" ")
                    i = scan_string(i + 1, is_interp=True)
                    continue
                out.append(ch)
                i += 1
                continue

        # Line comment `-- ...`
        if ch == "-" and nxt == "-":
            start = i
            while i < n and src[i] != "\n":
                i += 1
            comment_text = src[start:i]
            if ALLOW_WILDCARD_RE.search(comment_text):
                allow_lines.add(line_no)
            out.append(" " * (i - start))
            continue

        # Nested block comment `/- ... -/`
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        # Interpolated string `s!"..."` or `m!"..."`
        if (
            ch in ("s", "m")
            and nxt == "!"
            and i + 2 < n
            and src[i + 2] == '"'
            and (i == 0 or not _is_ident_char(src[i - 1]))
        ):
            out.append("   ")
            i = scan_string(i + 3, is_interp=True)
            continue

        # Raw string literal `r#"..."#`
        if ch == "r" and nxt == "#" and (i == 0 or not _is_ident_char(src[i - 1])):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j < n and src[j] == '"':
                hashes = j - (i + 1)
                emit_blank(src[i : j + 1])
                i = j + 1
                closer = '"' + ("#" * hashes)
                end_idx = src.find(closer, i)
                if end_idx == -1:
                    emit_blank(src[i:])
                    i = n
                else:
                    emit_blank(src[i : end_idx + len(closer)])
                    i = end_idx + len(closer)
                continue

        # Regular string literal `"..."`
        if ch == '"':
            out.append(" ")
            i = scan_string(i + 1, is_interp=False)
            continue

        # Char literal `'a'`, `'\''`, `'\u0020'` (must NOT follow an identifier char like `t'`)
        if ch == "'" and (i == 0 or not _is_ident_char(src[i - 1])):
            if i + 2 < n and src[i + 1] != "\\" and src[i + 1] != "\n" and src[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
            if i + 3 < n and src[i + 1] == "\\":
                # Escaped char literal like '\n', '\\', '\'', '\x20', '\u0020'
                j = i + 3
                while j < n and j - i <= 10 and src[j] != "\n":
                    if src[j] == "'":
                        out.append(" " * (j - i + 1))
                        i = j + 1
                        break
                    j += 1
                else:
                    out.append(ch)
                    i += 1
                continue

        # Backtick Name literal `` `foo.bar `` or `` ``foo.bar `` (NOT syntax quotes `` `( ``)
        if strip_name_literals and ch == "`":
            j = i + 1
            if j < n and src[j] == "`":
                j += 1
            if j < n and (src[j].isalpha() or src[j] == "_" or src[j] == "«"):
                while j < n and (
                    src[j].isalnum() or src[j] in ("_", ".", "'", "«", "»", "?", "!")
                ):
                    j += 1
                out.append(" " * (j - i))
                i = j
                continue

        if ch == "\n":
            out.append("\n")
            line_no += 1
        else:
            out.append(ch)
        i += 1

    return "".join(out), allow_lines


# ------------------------------------------------------------------------------
# File Discovery Helpers
# ------------------------------------------------------------------------------

def collect_lean_files(root: Path, subdirs: Sequence[str], include_root_halachalib: bool = False) -> List[Path]:
    files: List[Path] = []
    if include_root_halachalib:
        top = root / "HalachaLib.lean"
        if top.is_file():
            files.append(top)
    for sub in subdirs:
        base = root / sub
        if base.is_dir():
            files.extend(sorted(base.rglob("*.lean")))
    return sorted(set(files))


def rel_str(path: Path, root: Path) -> str:
    try:
        return str(path.resolve().relative_to(root.resolve()))
    except ValueError:
        return str(path)


# ------------------------------------------------------------------------------
# Check 1: Banned Trust-Bypass Constructs
# ------------------------------------------------------------------------------

@dataclass
class Violation:
    check: str
    file: str
    line: int
    rule: str
    detail: str


BANNED_ATTR_BLOCK_RE = re.compile(r"(?:@|attribute\s+)\[([^\]]*)\]", re.DOTALL)
BANNED_ATTR_NAMES_RE = re.compile(r"\b(implemented_by|extern|csimp)\b")
BANNED_TOKEN_RULES: List[Tuple[str, re.Pattern, str]] = [
    ("implemented_by", re.compile(r"\bimplemented_by\b"), "Trust-bypass attribute `implemented_by` is forbidden"),
    ("extern", re.compile(r"\bextern\b"), "Trust-bypass FFI attribute `extern` is forbidden"),
    ("csimp", re.compile(r"\bcsimp\b"), "Trust-bypass compiler rewrite `@[csimp]` is forbidden"),
    ("sorry", re.compile(r"\bsorry\b"), "Unproved `sorry` is forbidden"),
    ("admit", re.compile(r"\badmit\b"), "Unproved `admit` is forbidden"),
    ("axiom", re.compile(r"\baxiom\b"), "Custom `axiom` declaration is forbidden"),
    ("partial", re.compile(r"\bpartial\b"), "Non-terminating `partial` definition is forbidden"),
    ("unsafe", re.compile(r"\bunsafe\b"), "`unsafe` code is forbidden across HalachaLib/, Tests/, and Cli/"),
    ("native_decide", re.compile(r"\bnative_decide\b"), "`native_decide` (Lean.ofReduceBool) is forbidden"),
    ("lcProof", re.compile(r"\blcProof\b"), "Direct trust-bypass axiom `lcProof` is forbidden"),
    ("ofReduceNat", re.compile(r"\bofReduceNat\b"), "Direct trust-bypass axiom `ofReduceNat` is forbidden"),
    ("trustCompiler", re.compile(r"\b(ofReduceBool|trustCompiler|sorryAx)\b"), "Direct trust-bypass axiom reference is forbidden"),
]


def offset_to_line(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


def check_banned_constructs(root: Path, files: List[Path]) -> List[Violation]:
    violations: List[Violation] = []
    for path in files:
        rpath = rel_str(path, root)
        raw = path.read_text(encoding="utf-8")
        stripped, _ = strip_lean_lexical(raw, strip_name_literals=True)
        lines = raw.splitlines()
        seen: Set[Tuple[int, str]] = set()

        # Explicit attribute blocks (including multi-line `@[...\n implemented_by ...]`)
        for m in BANNED_ATTR_BLOCK_RE.finditer(stripped):
            inner = m.group(1)
            for am in BANNED_ATTR_NAMES_RE.finditer(inner):
                ln = offset_to_line(stripped, m.start(1) + am.start())
                tag = am.group(1)
                if (ln, tag) not in seen:
                    seen.add((ln, tag))
                    snippet = lines[ln - 1].strip() if 0 <= ln - 1 < len(lines) else ""
                    violations.append(
                        Violation(
                            "Check 1",
                            rpath,
                            ln,
                            f"@[{tag}]",
                            f"Banned trust-bypass attribute `{tag}`: {snippet}",
                        )
                    )

        # Standalone banned tokens (checked across HalachaLib/, Tests/, and Cli/)
        for tag, pattern, msg in BANNED_TOKEN_RULES:
            for m in pattern.finditer(stripped):
                ln = offset_to_line(stripped, m.start())
                if (ln, tag) not in seen:
                    seen.add((ln, tag))
                    snippet = lines[ln - 1].strip() if 0 <= ln - 1 < len(lines) else ""
                    violations.append(Violation("Check 1", rpath, ln, tag, f"{msg}: {snippet}"))

    return violations


# ------------------------------------------------------------------------------
# Check 2: One-Way `Spec/` ↛ `Text/` & `Spec/`/`Text/` ↛ `Proofs/`/`Tests/`/`Cli/` Import Boundary
# ------------------------------------------------------------------------------

IMPORT_LINE_RE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)$")


def check_spec_import_boundary(root: Path, files: Optional[List[Path]] = None) -> Tuple[List[Violation], int]:
    spec_dir = root / "HalachaLib" / "Spec"
    text_dir = root / "HalachaLib" / "Text"
    if files is not None:
        checked_files = [
            f for f in files
            if rel_str(f, root).startswith("HalachaLib/Spec/")
            or rel_str(f, root).startswith("HalachaLib/Text/")
        ]
    else:
        checked_files = []
        if spec_dir.is_dir():
            checked_files.extend(sorted(spec_dir.rglob("*.lean")))
        if text_dir.is_dir():
            checked_files.extend(sorted(text_dir.rglob("*.lean")))

    violations: List[Violation] = []
    for path in checked_files:
        rpath = rel_str(path, root)
        tier = "HalachaLib/Spec/" if rpath.startswith("HalachaLib/Spec/") else "HalachaLib/Text/"
        raw = path.read_text(encoding="utf-8")
        stripped, _ = strip_lean_lexical(raw, strip_name_literals=False)
        for idx, line in enumerate(stripped.splitlines(), start=1):
            m = IMPORT_LINE_RE.match(line)
            if not m:
                continue
            for mod in m.group(1).split():
                if (
                    mod == "HalachaLib.Proofs"
                    or mod.startswith("HalachaLib.Proofs.")
                    or mod == "HalachaLib.Pipelines"
                    or mod.startswith("HalachaLib.Pipelines.")
                    or mod == "Tests"
                    or mod.startswith("Tests.")
                    or mod == "Cli"
                    or mod.startswith("Cli.")
                    or (
                        tier == "HalachaLib/Spec/"
                        and (mod == "HalachaLib.Text" or mod.startswith("HalachaLib.Text."))
                    )
                ):
                    violations.append(
                        Violation(
                            "Check 2",
                            rpath,
                            idx,
                            "spec-import-boundary",
                            f"{tier} must not import `{mod}` (one-way Spec -> Text -> Proofs boundary violated)",
                        )
                    )
    return violations, len(checked_files)


# ------------------------------------------------------------------------------
# Check 3: Mechanical Rule A Wildcard-Match Lint (`HalachaLib/`)
# ------------------------------------------------------------------------------

TOP_DECL_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|scoped|local|partial|unsafe)\s+)*"
    r"(def|abbrev|theorem|lemma|example|inductive|structure|class|instance|axiom|opaque|namespace|end|section|open|variable|universe|attribute|set_option)\b(.*)$"
)
BINDER_RE = re.compile(r"\(([^()]+?)\s*:\s*([^()]+?)\)")
DOT_CTOR_RE = re.compile(r"(?:^|[\s(\[⟨,])\.([A-Za-z_][A-Za-z0-9_]*)")
QUAL_CTOR_RE = re.compile(r"\b(?:" + "|".join(sorted(DOMAIN_SUM_TYPES)) + r")\.([A-Za-z_][A-Za-z0-9_]*)")
INLINE_MATCH_RE = re.compile(r"\bmatch\b([^;\n]*?)\bwith\b")
WHERE_DEF_RE = re.compile(r"^\s+([A-Za-z_][A-Za-z0-9_']*)\b([^:]*?):(.*)$")
LET_ANNOT_RE = re.compile(r"\blet\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*([^:=]+?)\s*:=")


def _is_pure_catchall_pattern(pat_lhs: str) -> bool:
    """Return True iff `pat_lhs` (between `|` and `=>`) contains a catch-all arm like `_` or `_, _`."""
    # Split multi-pattern alternatives `| p1 | p2 =>`
    for alt in pat_lhs.split("|"):
        cleaned = alt.strip()
        if not cleaned:
            continue
        # Strip redundant outer parens / angle brackets if purely wildcards
        while cleaned.startswith("(") and cleaned.endswith(")"):
            cleaned = cleaned[1:-1].strip()
        parts = [p.strip() for p in cleaned.split(",")]
        if parts and all(p == "_" for p in parts):
            return True
    return False


def _type_mentions_any(type_str: str, names: Set[str]) -> Set[str]:
    found: Set[str] = set()
    for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", type_str):
        if tok in names:
            found.add(tok)
    return found


def _extract_input_signature(header: str) -> str:
    """For equation-compiler functions (`def f : A → B → C`), drop the final return type after last top-level arrow."""
    # Find header up to `:=` if present
    cut = header.split(":=", 1)[0]
    # Remove bracketed typeclass args `[...]` to focus on binders + arrow chain
    # Actually keep everything; locate top-level `→` or `->` after the `:` of the signature.
    # Find first top-level `:` outside parens/brackets/braces
    depth = 0
    colon_pos = -1
    for i, ch in enumerate(cut):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            colon_pos = i
            break
    if colon_pos == -1:
        return cut

    prefix = cut[:colon_pos]
    ret_chain = cut[colon_pos + 1 :]
    # Split `ret_chain` by top-level `→` or `->`
    parts: List[str] = []
    cur: List[str] = []
    depth = 0
    i = 0
    while i < len(ret_chain):
        ch = ret_chain[i]
        if ch in "([{":
            depth += 1
            cur.append(ch)
            i += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
            cur.append(ch)
            i += 1
        elif depth == 0 and ch == "→":
            parts.append("".join(cur))
            cur = []
            i += 1
        elif depth == 0 and ch == "-" and i + 1 < len(ret_chain) and ret_chain[i + 1] == ">":
            parts.append("".join(cur))
            cur = []
            i += 2
        else:
            cur.append(ch)
            i += 1
    parts.append("".join(cur))

    if len(parts) >= 2:
        # Everything before the final arrow is an input type
        return prefix + " " + " ".join(parts[:-1])
    return prefix


def _parse_param_types(text: str) -> Dict[str, str]:
    params: Dict[str, str] = {}
    for m in BINDER_RE.finditer(text):
        names_part = m.group(1).strip()
        type_part = m.group(2).strip()
        # Strip default value `:= ...`
        type_part = type_part.split(":=", 1)[0].strip()
        for nm in names_part.split():
            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", nm):
                params[nm] = type_part
    return params


def _scrutinee_is_domain(scrutinees_str: str, param_types: Dict[str, str]) -> Optional[str]:
    """Check if any scrutinee in `match <scrutinees_str> with` resolves to a core domain sum type."""
    # Split by top-level commas
    parts: List[str] = []
    cur: List[str] = []
    depth = 0
    for ch in scrutinees_str:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            parts.append("".join(cur).strip())
            cur = []
            continue
        cur.append(ch)
    if cur:
        parts.append("".join(cur).strip())

    for raw_s in parts:
        s = raw_s.strip()
        while s.startswith("(") and s.endswith(")"):
            s = s[1:-1].strip()
        if not s:
            continue
        # Handle optional `h : expr` match-hypothesis syntax
        if ":" in s and not s.startswith(":"):
            maybe_lhs, maybe_rhs = s.split(":", 1)
            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", maybe_lhs.strip()):
                s = maybe_rhs.strip()

        segs = s.split(".")
        root_var = segs[0]
        if root_var not in param_types:
            continue
        root_type = param_types[root_var]
        direct_types = _type_mentions_any(root_type, DOMAIN_SUM_TYPES)
        if len(segs) == 1:
            if direct_types:
                return sorted(direct_types)[0]
            wrapper_types = _type_mentions_any(root_type, set(DOMAIN_WRAPPER_TYPES.keys()))
            if wrapper_types:
                return sorted(wrapper_types)[0]
        else:
            # Field projection like `mix.liquid`, `mix.meat.part`, `m.kind`, `sc.dropKind`
            wrapper_types = _type_mentions_any(root_type, set(DOMAIN_WRAPPER_TYPES.keys()))
            if wrapper_types:
                first_field = segs[1]
                for wt in sorted(wrapper_types):
                    if first_field in DOMAIN_WRAPPER_TYPES[wt]:
                        return f"{wt}.{'.'.join(segs[1:])}"
    return None


def _arm_mentions_domain_ctor(pat_lhs: str) -> Optional[str]:
    for m in DOT_CTOR_RE.finditer(pat_lhs):
        if m.group(1) in DOMAIN_CONSTRUCTORS:
            return f".{m.group(1)}"
    for m in QUAL_CTOR_RE.finditer(pat_lhs):
        if m.group(1) in DOMAIN_CONSTRUCTORS:
            return m.group(0)
    return None


@dataclass
class MatchBlock:
    header_line: int
    match_indent: int
    scrutinees: str
    arm_indent: Optional[int] = None
    arms: List[Tuple[int, str, bool]] = field(default_factory=list)  # (line_no, lhs, is_catchall)


@dataclass
class DeclContext:
    kind: str
    name: str
    start_line: int
    header_lines: List[str] = field(default_factory=list)
    header_done: bool = False
    param_types: Dict[str, str] = field(default_factory=dict)
    input_domain_types: Set[str] = field(default_factory=set)
    # Direct equation-compiler arms (no enclosing match)
    eq_arms: List[Tuple[int, str, bool]] = field(default_factory=list)
    # Nested `match` blocks collected for evaluation at decl end
    finished_matches: List[MatchBlock] = field(default_factory=list)
    match_stack: List[MatchBlock] = field(default_factory=list)
    # Optional active `where` sub-declaration override
    in_where: bool = False
    where_param_types: Dict[str, str] = field(default_factory=dict)
    where_input_domain_types: Set[str] = field(default_factory=set)
    where_eq_arms: List[Tuple[int, str, bool]] = field(default_factory=list)


def _finalize_decl(
    decl: DeclContext,
    rpath: str,
    raw_lines: List[str],
    allow_lines: Set[int],
    violations: List[Violation],
) -> None:
    if decl.kind not in ("def", "abbrev", "inductive"):
        return

    # Flush any still-open matches
    while decl.match_stack:
        decl.finished_matches.append(decl.match_stack.pop())

    def is_allowed(ln: int, extra_header_ln: Optional[int] = None) -> bool:
        if ln in allow_lines or (ln - 1) in allow_lines:
            return True
        if extra_header_ln is not None and (
            extra_header_ln in allow_lines or (extra_header_ln - 1) in allow_lines
        ):
            return True
        return False

    # 1. Check all explicit `match ... with` blocks
    for mb in decl.finished_matches:
        catchalls = [(ln, lhs) for (ln, lhs, is_ca) in mb.arms if is_ca]
        if not catchalls:
            continue
        reason: Optional[str] = None
        scrut_dom = _scrutinee_is_domain(mb.scrutinees, decl.param_types)
        if scrut_dom is not None:
            reason = f"scrutinee `{mb.scrutinees.strip()}` ({scrut_dom})"
        else:
            for _, lhs, is_ca in mb.arms:
                if not is_ca:
                    ctor = _arm_mentions_domain_ctor(lhs)
                    if ctor is not None:
                        reason = f"domain constructor `{ctor}` in sibling arm"
                        break
        if reason is None:
            continue
        for ln, _ in catchalls:
            if is_allowed(ln, mb.header_line):
                continue
            snippet = raw_lines[ln - 1].strip() if 0 <= ln - 1 < len(raw_lines) else ""
            violations.append(
                Violation(
                    "Check 3",
                    rpath,
                    ln,
                    "rule-a-wildcard",
                    f"Catch-all wildcard in `{decl.name}` on core domain sum type ({reason}): {snippet}",
                )
            )

    # 2. Check top-level equation-compiler arms (for `def` / `abbrev`)
    if decl.kind in ("def", "abbrev"):
        for arm_list, dom_types, scope_label in [
            (decl.eq_arms, decl.input_domain_types, decl.name),
            (decl.where_eq_arms, decl.where_input_domain_types, f"{decl.name}.where"),
        ]:
            catchalls = [(ln, lhs) for (ln, lhs, is_ca) in arm_list if is_ca]
            if not catchalls:
                continue
            reason = None
            if dom_types:
                reason = f"parameter type `{', '.join(sorted(dom_types))}`"
            else:
                for _, lhs, is_ca in arm_list:
                    if not is_ca:
                        ctor = _arm_mentions_domain_ctor(lhs)
                        if ctor is not None:
                            reason = f"domain constructor `{ctor}` in sibling arm"
                            break
            if reason is None:
                continue
            for ln, _ in catchalls:
                if is_allowed(ln):
                    continue
                snippet = raw_lines[ln - 1].strip() if 0 <= ln - 1 < len(raw_lines) else ""
                violations.append(
                    Violation(
                        "Check 3",
                        rpath,
                        ln,
                        "rule-a-wildcard",
                        f"Catch-all wildcard in `{scope_label}` on core domain sum type ({reason}): {snippet}",
                    )
                )


def _check_inline_match_on_line(
    decl: DeclContext,
    ln: int,
    line: str,
    rpath: str,
    raw_lines: List[str],
    allow_lines: Set[int],
    violations: List[Violation],
) -> bool:
    """Handle single-line `match <expr> with | ... => ... | _ => ...`. Returns True if inline arms found."""
    found_inline = False
    for m in INLINE_MATCH_RE.finditer(line):
        after_with = line[m.end() :]
        if "|" not in after_with or "=>" not in after_with:
            continue
        found_inline = True
        scrut = m.group(1).strip()
        # Extract inline arms up to closing paren/bracket if wrapped
        arm_region = after_with
        # Split on `|` keeping pattern before `=>`
        segments = arm_region.split("|")
        arms: List[Tuple[str, bool]] = []
        for seg in segments[1:]:
            if "=>" not in seg:
                continue
            lhs = seg.split("=>", 1)[0].strip()
            arms.append((lhs, _is_pure_catchall_pattern(lhs)))

        if not any(is_ca for _, is_ca in arms):
            continue
        if ln in allow_lines or (ln - 1) in allow_lines:
            continue

        reason: Optional[str] = None
        scrut_dom = _scrutinee_is_domain(scrut, decl.param_types)
        if scrut_dom is not None:
            reason = f"inline match scrutinee `{scrut}` ({scrut_dom})"
        else:
            for lhs, is_ca in arms:
                if not is_ca:
                    ctor = _arm_mentions_domain_ctor(lhs)
                    if ctor is not None:
                        reason = f"domain constructor `{ctor}` in inline match"
                        break
        if reason is not None:
            snippet = raw_lines[ln - 1].strip() if 0 <= ln - 1 < len(raw_lines) else ""
            violations.append(
                Violation(
                    "Check 3",
                    rpath,
                    ln,
                    "rule-a-wildcard",
                    f"Catch-all wildcard in `{decl.name}` on core domain sum type ({reason}): {snippet}",
                )
            )
    return found_inline


def check_rule_a_wildcards(root: Path, files: List[Path]) -> List[Violation]:
    violations: List[Violation] = []
    halacha_files = [
        f for f in files
        if rel_str(f, root).startswith("HalachaLib/") or rel_str(f, root) == "HalachaLib.lean"
    ]

    for path in halacha_files:
        rpath = rel_str(path, root)
        raw = path.read_text(encoding="utf-8")
        raw_lines = raw.splitlines()
        stripped, allow_lines = strip_lean_lexical(raw, strip_name_literals=False)
        stripped_lines = stripped.splitlines()

        cur: Optional[DeclContext] = None

        def flush_cur() -> None:
            nonlocal cur
            if cur is not None:
                _finalize_decl(cur, rpath, raw_lines, allow_lines, violations)
                cur = None

        for idx, line in enumerate(stripped_lines, start=1):
            if not line.strip():
                continue

            indent = len(line) - len(line.lstrip(" "))

            # Top-level declaration start (column 0)
            if indent == 0:
                tm = TOP_DECL_RE.match(line)
                if tm:
                    flush_cur()
                    kind = tm.group(1)
                    rest = tm.group(2).strip()
                    name_m = re.match(r"([A-Za-z_][A-Za-z0-9_.']*)", rest)
                    name = name_m.group(1) if name_m else f"<{kind}>"
                    cur = DeclContext(kind=kind, name=name, start_line=idx)
                    cur.header_lines.append(line)
                    if ":=" in line or (kind == "inductive" and "where" in line):
                        cur.header_done = True
                        hdr_text = " ".join(cur.header_lines)
                        cur.param_types = _parse_param_types(hdr_text)
                        cur.input_domain_types = _type_mentions_any(
                            _extract_input_signature(hdr_text), ALL_DOMAIN_TYPE_NAMES
                        )
                    # Also check if an inline `match` appears on the declaration line itself
                    if cur.kind in ("def", "abbrev", "inductive") and "match " in line:
                        _check_inline_match_on_line(cur, idx, line, rpath, raw_lines, allow_lines, violations)
                    continue

            if cur is None or cur.kind not in ("def", "abbrev", "inductive"):
                continue

            # Track local `let x : T := ...` annotations for scrutinee type resolution
            for lm in LET_ANNOT_RE.finditer(line):
                cur.param_types[lm.group(1)] = lm.group(2).strip()

            sline = line.strip()

            # Check `where` clause starting a local helper section inside a `def`
            if sline == "where" and indent <= 2 and cur.kind in ("def", "abbrev"):
                while cur.match_stack:
                    cur.finished_matches.append(cur.match_stack.pop())
                cur.in_where = True
                cur.where_param_types = {}
                cur.where_input_domain_types = set()
                cur.where_eq_arms = []
                continue

            # Header accumulation until `:=` or first `|` arm (for equation-compiler defs)
            if not cur.header_done:
                if sline.startswith("|"):
                    cur.header_done = True
                    hdr_text = " ".join(cur.header_lines)
                    cur.param_types = _parse_param_types(hdr_text)
                    cur.input_domain_types = _type_mentions_any(
                        _extract_input_signature(hdr_text), ALL_DOMAIN_TYPE_NAMES
                    )
                else:
                    cur.header_lines.append(line)
                    if ":=" in line or (cur.kind == "inductive" and re.search(r"\bwhere\b", line)):
                        cur.header_done = True
                        hdr_text = " ".join(cur.header_lines)
                        cur.param_types = _parse_param_types(hdr_text)
                        cur.input_domain_types = _type_mentions_any(
                            _extract_input_signature(hdr_text), ALL_DOMAIN_TYPE_NAMES
                        )
                    # Check inline `match` on same line (e.g. `:= match x with | ...`)
                    if cur.header_done and "match " in line:
                        if not _check_inline_match_on_line(cur, idx, line, rpath, raw_lines, allow_lines, violations):
                            mm = INLINE_MATCH_RE.search(line)
                            if mm:
                                cur.match_stack.append(
                                    MatchBlock(header_line=idx, match_indent=indent, scrutinees=mm.group(1).strip())
                                )
                    continue

            # Inside `where` block: detect a new local helper signature `foo : T1 → T2`
            if cur.in_where and not sline.startswith("|") and not cur.match_stack:
                wm = WHERE_DEF_RE.match(line)
                if wm and indent <= 4:
                    # Flush previous where helper arms before starting a new helper
                    if cur.where_eq_arms:
                        tmp_decl = DeclContext(
                            kind="def",
                            name=f"{cur.name}.where",
                            start_line=idx,
                            input_domain_types=cur.where_input_domain_types,
                            eq_arms=cur.where_eq_arms,
                        )
                        _finalize_decl(tmp_decl, rpath, raw_lines, allow_lines, violations)
                        cur.where_eq_arms = []
                    where_hdr = line
                    cur.where_param_types = _parse_param_types(where_hdr)
                    cur.where_input_domain_types = _type_mentions_any(
                        _extract_input_signature(where_hdr), ALL_DOMAIN_TYPE_NAMES
                    )
                    continue

            # Close any open `match` blocks whose indentation scope has ended
            if sline.startswith("|"):
                while cur.match_stack:
                    top = cur.match_stack[-1]
                    if top.arm_indent is not None and indent < top.arm_indent:
                        cur.finished_matches.append(cur.match_stack.pop())
                    elif top.arm_indent is None and indent < top.match_indent:
                        cur.finished_matches.append(cur.match_stack.pop())
                    else:
                        break
            else:
                while cur.match_stack:
                    top = cur.match_stack[-1]
                    # A non-arm line at indent <= arm_indent (or <= match_indent) exits the match
                    ref_indent = top.arm_indent if top.arm_indent is not None else top.match_indent
                    if indent <= ref_indent:
                        cur.finished_matches.append(cur.match_stack.pop())
                    else:
                        break

            # Detect inline or multi-line `match <expr> with`
            if "match " in line and "with" in line:
                if _check_inline_match_on_line(cur, idx, line, rpath, raw_lines, allow_lines, violations):
                    continue
                mm = INLINE_MATCH_RE.search(line)
                if mm:
                    cur.match_stack.append(
                        MatchBlock(header_line=idx, match_indent=indent, scrutinees=mm.group(1).strip())
                    )
                    continue

            # Process pattern-match arm line `| <lhs> => ...`
            if sline.startswith("|") and "=>" in sline:
                lhs = sline[1:].split("=>", 1)[0].strip()
                is_ca = _is_pure_catchall_pattern(lhs)
                if cur.match_stack:
                    top = cur.match_stack[-1]
                    if top.arm_indent is None:
                        top.arm_indent = indent
                    top.arms.append((idx, lhs, is_ca))
                elif cur.kind in ("def", "abbrev"):
                    if cur.in_where:
                        cur.where_eq_arms.append((idx, lhs, is_ca))
                    else:
                        cur.eq_arms.append((idx, lhs, is_ca))

        flush_cur()

    violations.sort(key=lambda v: (v.file, v.line, v.rule))
    return violations


# ------------------------------------------------------------------------------
# Check 4: Per-SeifNN Namespace SHA-256 Hash Manifest
# ------------------------------------------------------------------------------

NS_OPEN_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*$")
NS_END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.]+))?\s*$")
SEIF_NAME_RE = re.compile(r"(?:^|\.)(Seif[A-Za-z0-9_]*)$")


@dataclass
class SeifManifestEntry:
    siman: str
    seif: str
    file: str
    start_line: int
    end_line: int
    sha256: str

    def to_dict(self) -> Dict[str, object]:
        return {
            "siman": self.siman,
            "seif": self.seif,
            "file": self.file,
            "start_line": self.start_line,
            "end_line": self.end_line,
            "lines": f"{self.start_line}-{self.end_line}",
            "line_count": self.end_line - self.start_line + 1,
            "sha256": self.sha256,
        }


def normalize_seif_source(raw_block: str) -> str:
    """Deterministic code-semantic normalization for SeifNN hashing:
    LF newlines, comments stripped (strings preserved!), trailing/leading spaces trimmed per non-empty line.
    """
    lf = raw_block.replace("\r\n", "\n").replace("\r", "\n")
    no_comments = strip_lean_comments_only(lf)
    norm_lines = [ln.strip() for ln in no_comments.splitlines() if ln.strip()]
    return "\n".join(norm_lines) + "\n"


def _extract_siman_label(rel_path: str) -> str:
    p = Path(rel_path)
    stem = p.stem
    if stem.startswith("Siman"):
        return stem
    parts = list(p.with_suffix("").parts)
    if parts and parts[0] == "HalachaLib":
        parts = parts[1:]
    if parts and parts[0] in ("Spec", "YorehDeah"):
        parts = parts[1:]
    return "/".join(parts) if parts else stem


def _scan_file_for_seif_blocks(path: Path, root: Path) -> List[SeifManifestEntry]:
    rpath = rel_str(path, root)
    raw = path.read_text(encoding="utf-8")
    raw_lines = raw.splitlines()
    stripped, _ = strip_lean_lexical(raw, strip_name_literals=False)
    stripped_lines = stripped.splitlines()

    entries: List[SeifManifestEntry] = []
    # Stack of open namespaces: (full_ns_name, start_line, seif_short_name_or_None)
    ns_stack: List[Tuple[str, int, Optional[str]]] = []

    for idx, line in enumerate(stripped_lines, start=1):
        om = NS_OPEN_RE.match(line)
        if om:
            ns_name = om.group(1)
            sm = SEIF_NAME_RE.search(ns_name)
            seif_short = sm.group(1) if sm else None
            ns_stack.append((ns_name, idx, seif_short))
            continue

        em = NS_END_RE.match(line)
        if em and ns_stack:
            end_name = em.group(1)
            # Match innermost open namespace (exact match if name provided, else top of stack)
            pop_idx: Optional[int] = None
            if end_name is None:
                pop_idx = len(ns_stack) - 1
            else:
                for k in range(len(ns_stack) - 1, -1, -1):
                    open_name = ns_stack[k][0]
                    if open_name == end_name or open_name.endswith("." + end_name):
                        pop_idx = k
                        break
            if pop_idx is not None:
                _, start_ln, seif_short = ns_stack.pop(pop_idx)
                if seif_short is not None:
                    raw_block = "\n".join(raw_lines[start_ln - 1 : idx])
                    norm = normalize_seif_source(raw_block)
                    digest = hashlib.sha256(norm.encode("utf-8")).hexdigest()
                    entries.append(
                        SeifManifestEntry(
                            siman=_extract_siman_label(rpath),
                            seif=seif_short,
                            file=rpath,
                            start_line=start_ln,
                            end_line=idx,
                            sha256=digest,
                        )
                    )

    return entries


def build_seif_manifest(root: Path, explicit_files: Optional[List[Path]] = None) -> List[SeifManifestEntry]:
    if explicit_files is not None:
        candidates = explicit_files
        entries: List[SeifManifestEntry] = []
        for f in candidates:
            entries.extend(_scan_file_for_seif_blocks(f, root))
        return entries

    spec_dir = root / "HalachaLib" / "Spec"
    yd_dir = root / "HalachaLib" / "YorehDeah"
    entries = []
    if spec_dir.is_dir():
        for f in sorted(spec_dir.rglob("*.lean")):
            entries.extend(_scan_file_for_seif_blocks(f, root))
    # Fallback to HalachaLib/YorehDeah/*.lean if no Seif blocks under Spec/ yet
    if not entries and yd_dir.is_dir():
        for f in sorted(yd_dir.rglob("*.lean")):
            entries.extend(_scan_file_for_seif_blocks(f, root))
    return entries


def format_manifest_table(entries: List[SeifManifestEntry]) -> str:
    if not entries:
        return "  [INFO] No `namespace Seif...` blocks found yet (table will populate as Spec/ SeifNN blocks are added)."
    headers = ("Siman", "Seif", "Lines", "SHA-256")
    rows = [(e.siman, e.seif, f"{e.start_line}-{e.end_line}", e.sha256) for e in entries]
    widths = [max(len(h), *(len(r[i]) for r in rows)) for i, h in enumerate(headers)]
    sep = "-+-".join("-" * w for w in widths)
    out = [
        ("  " + " | ".join(h.ljust(widths[i]) for i, h in enumerate(headers))).rstrip(),
        "  " + sep,
    ]
    for r in rows:
        out.append(("  " + " | ".join(r[i].ljust(widths[i]) for i in range(len(headers)))).rstrip())
    return "\n".join(out)


def format_manifest_json(entries: List[SeifManifestEntry]) -> str:
    payload = {
        "schema_version": 1,
        "normalization": "lf-newlines,comments-stripped,trimmed-nonempty-lines",
        "entries": [e.to_dict() for e in entries],
    }
    return json.dumps(payload, indent=2)


# ------------------------------------------------------------------------------
# Check 5: Golden Receipt Regression Hook
# ------------------------------------------------------------------------------

def check_golden_hook(root: Path) -> Tuple[List[Violation], str]:
    golden = root / "Tests" / "GoldenTeshuvos.lean"
    if not golden.is_file():
        return [], "Tests/GoldenTeshuvos.lean not present yet (Wave 2 golden receipt hook ready)."

    violations: List[Violation] = []
    rpath = rel_str(golden, root)

    # 1. Verify Tests/GoldenTeshuvos.lean itself passes banned-construct checks
    violations.extend(check_banned_constructs(root, [golden]))

    # 2. Verify it is non-trivial (contains at least one theorem/example/#guard/def main)
    raw = golden.read_text(encoding="utf-8")
    stripped, _ = strip_lean_lexical(raw, strip_name_literals=False)
    if not re.search(r"\b(theorem|example|def\s+main)\b|#guard\b", stripped):
        violations.append(
            Violation(
                "Check 5",
                rpath,
                1,
                "golden-empty",
                "Tests/GoldenTeshuvos.lean contains no `theorem`, `example`, `#guard`, or `def main` assertion.",
            )
        )

    # 3. Verify it is wired into Tests/ imports OR lakefile.toml targets
    wired = False
    tests_dir = root / "Tests"
    for tf in sorted(tests_dir.rglob("*.lean")):
        if tf.resolve() == golden.resolve():
            continue
        t_stripped, _ = strip_lean_lexical(tf.read_text(encoding="utf-8"), strip_name_literals=False)
        for line in t_stripped.splitlines():
            m = IMPORT_LINE_RE.match(line)
            if m and "Tests.GoldenTeshuvos" in m.group(1).split():
                wired = True
                break
        if wired:
            break

    top_tests = root / "Tests.lean"
    if not wired and top_tests.is_file():
        t_stripped, _ = strip_lean_lexical(top_tests.read_text(encoding="utf-8"), strip_name_literals=False)
        for line in t_stripped.splitlines():
            m = IMPORT_LINE_RE.match(line)
            if m and "Tests.GoldenTeshuvos" in m.group(1).split():
                wired = True
                break

    lakefile = root / "lakefile.toml"
    if not wired and lakefile.is_file():
        lf_text = lakefile.read_text(encoding="utf-8")
        if (
            "Tests.GoldenTeshuvos" in lf_text
            or re.search(r'defaultTargets\s*=\s*\[[^\]]*"Tests"', lf_text)
            or re.search(r'defaultTargets\s*=\s*\[[^\]]*"GoldenTeshuvos"', lf_text)
        ):
            wired = True

    if not wired:
        violations.append(
            Violation(
                "Check 5",
                rpath,
                1,
                "golden-unwired",
                "Tests/GoldenTeshuvos.lean exists but is NOT imported by Tests/ or listed in lakefile.toml defaultTargets/lean_exe!",
            )
        )

    if not violations:
        return [], "Tests/GoldenTeshuvos.lean verified wired and clean."
    return violations, "Tests/GoldenTeshuvos.lean failed golden hook verification."


# ------------------------------------------------------------------------------
# Self-Test Suite (`--self-test`)
# ------------------------------------------------------------------------------

def run_self_test(script_path: str) -> int:
    print("=== Running ci/audit_guards.sh --self-test ===")
    passed = 0
    failed = 0

    def invoke(tmpdir: Path, extra_args: Optional[List[str]] = None) -> subprocess.CompletedProcess:
        cmd = [script_path, "--root", str(tmpdir)] + (extra_args or [])
        return subprocess.run(cmd, capture_output=True, text=True)

    def write(tmpdir: Path, rel: str, content: str) -> None:
        p = tmpdir / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")

    def expect_fail(label: str, files: Dict[str, str], expected_substr: str) -> None:
        nonlocal passed, failed
        with tempfile.TemporaryDirectory(prefix="torah_lean_audit_selftest_") as td:
            root = Path(td)
            for rel, body in files.items():
                write(root, rel, body)
            res = invoke(root)
            combined = res.stdout + "\n" + res.stderr
            if res.returncode != 0 and expected_substr in combined:
                print(f"  [PASS] Negative test caught: {label}")
                passed += 1
            else:
                print(f"  [FAIL] Negative test MISSED: {label} (rc={res.returncode})")
                print(combined)
                failed += 1

    def expect_pass(label: str, files: Dict[str, str]) -> None:
        nonlocal passed, failed
        with tempfile.TemporaryDirectory(prefix="torah_lean_audit_selftest_") as td:
            root = Path(td)
            for rel, body in files.items():
                write(root, rel, body)
            res = invoke(root)
            if res.returncode == 0:
                print(f"  [PASS] Positive control passed: {label}")
                passed += 1
            else:
                print(f"  [FAIL] Positive control FAILED unexpectedly: {label} (rc={res.returncode})")
                print(res.stdout)
                print(res.stderr)
                failed += 1

    # Negative Test 1: @[implemented_by ...]
    expect_fail(
        "Check 1: @[implemented_by]",
        {"HalachaLib/Spec/Evil.lean": "@[implemented_by evilFn]\ndef ok : Nat := 1\n"},
        "implemented_by",
    )

    # Negative Test 2: @[extern ...]
    expect_fail(
        "Check 1: @[extern]",
        {"HalachaLib/Spec/Evil.lean": '@[extern "c_bypass"]\nopaque ok : Nat\n'},
        "extern",
    )

    # Negative Test 3: @[csimp]
    expect_fail(
        "Check 1: @[csimp]",
        {"HalachaLib/Spec/Evil.lean": "@[csimp]\ntheorem swap : True := trivial\n"},
        "csimp",
    )

    # Negative Test 4: sorry and admit
    expect_fail(
        "Check 1: sorry",
        {"HalachaLib/Spec/Evil.lean": "theorem t : True := by sorry\n"},
        "sorry",
    )
    expect_fail(
        "Check 1: admit",
        {"HalachaLib/Spec/Evil.lean": "theorem t : True := by admit\n"},
        "admit",
    )

    # Negative Test 5: custom axiom
    expect_fail(
        "Check 1: top-level axiom",
        {"HalachaLib/Spec/Evil.lean": "axiom fakePsak : True\n"},
        "axiom",
    )

    # Negative Test 6: unsafe in HalachaLib/
    expect_fail(
        "Check 1: unsafe in HalachaLib/",
        {"HalachaLib/Spec/Evil.lean": "unsafe def bad : Nat := 0\n"},
        "unsafe",
    )

    # Negative Test 7: native_decide
    expect_fail(
        "Check 1: native_decide",
        {"Tests/BadProof.lean": "theorem t : 1 = 1 := by native_decide\n"},
        "native_decide",
    )

    # Negative Test 8: interpolated string `{sorry}`
    expect_fail(
        "Check 1: sorry inside s!\"...{sorry}...\" interpolation",
        {"HalachaLib/Spec/Evil.lean": 'def msg : String := s!"val={sorry}"\n'},
        "sorry",
    )

    # Negative Test 9: Spec/ importing Proofs/
    expect_fail(
        "Check 2: Spec/ importing HalachaLib.Proofs.*",
        {"HalachaLib/Spec/Leak.lean": "import HalachaLib.Proofs.Siman87\ndef x : Nat := 1\n"},
        "spec-import-boundary",
    )

    # Negative Test 10: Spec/ importing Tests.*
    expect_fail(
        "Check 2: Spec/ importing Tests.*",
        {"HalachaLib/Spec/LeakTest.lean": "import Tests.AxiomAndShitaAudit\ndef x : Nat := 1\n"},
        "spec-import-boundary",
    )

    # Negative Test 10b: Spec/ importing HalachaLib.Text.*
    expect_fail(
        "Check 2: Spec/ importing HalachaLib.Text.Ontology",
        {"HalachaLib/Spec/LeakText.lean": "import HalachaLib.Text.Ontology\ndef x : Nat := 1\n"},
        "spec-import-boundary",
    )

    # Negative Test 11: Rule A wildcard `| _ => .mutar` on AnimalKind (match expr)
    expect_fail(
        "Check 3: wildcard `| _ => .mutar` on AnimalKind (match)",
        {
            "HalachaLib/Spec/Wild.lean": (
                "def badEval (k : AnimalKind) : Ruling :=\n"
                "  match k with\n"
                "  | .behemahTehorah _ => .assur .doraisa\n"
                "  | _ => .mutar\n"
            )
        },
        "rule-a-wildcard",
    )

    # Negative Test 12: Rule A wildcard on AnimalKind (equation compiler)
    expect_fail(
        "Check 3: wildcard `| _ => .mutar` on AnimalKind (equation compiler)",
        {
            "HalachaLib/Spec/WildEq.lean": (
                "def badEvalEq : AnimalKind → Ruling\n"
                "  | .behemahTehorah _ => .assur .doraisa\n"
                "  | _ => .mutar\n"
            )
        },
        "rule-a-wildcard",
    )

    # Negative Test 13: Rule A multi-scrutinee wildcard `| _, _ =>` on FoodMixture/MixtureAction
    expect_fail(
        "Check 3: wildcard `| _, _ =>` on (mix.liquid, act)",
        {
            "HalachaLib/Spec/WildPair.lean": (
                "def badPair (mix : FoodMixture) (act : MixtureAction) : Ruling :=\n"
                "  match mix.liquid, act with\n"
                "  | .pareveSubstitute, .cook _ => .assur .derabanan\n"
                "  | _, _ => .mutar\n"
            )
        },
        "rule-a-wildcard",
    )

    # Negative Test 14: Unwired Tests/GoldenTeshuvos.lean
    expect_fail(
        "Check 5: unwired Tests/GoldenTeshuvos.lean",
        {
            "lakefile.toml": 'defaultTargets = ["HalachaLib", "AxiomAndShitaAudit"]\n',
            "Tests/AxiomAndShitaAudit.lean": "import HalachaLib\ndef main : IO Unit := pure ()\n",
            "Tests/GoldenTeshuvos.lean": "theorem golden1 : True := trivial\n",
        },
        "golden-unwired",
    )

    # Negative Test 15 (H5): sorry inside Cli/BadCli.lean
    expect_fail(
        "Check 1 (H5): sorry inside Cli/BadCli.lean",
        {"Cli/BadCli.lean": "def main : IO Unit := by sorry\n"},
        "sorry",
    )

    # Negative Test 16 (H5 + M4): unsafe inside Cli/BadCli.lean
    expect_fail(
        "Check 1 (H5/M4): unsafe inside Cli/BadCli.lean",
        {"Cli/BadCli.lean": "unsafe def leak : Nat := 0\n"},
        "unsafe",
    )

    # Negative Test 17 (H5 + M4): partial inside Cli/BadCli.lean
    expect_fail(
        "Check 1 (H5/M4): partial inside Cli/BadCli.lean",
        {"Cli/BadCli.lean": "partial def loop (n : Nat) : Nat := loop n\n"},
        "partial",
    )

    # Negative Test 18 (M4): unsafe inside Tests/
    expect_fail(
        "Check 1 (M4): unsafe inside Tests/",
        {"Tests/BadTest.lean": "unsafe def badTest : IO Unit := pure ()\n"},
        "unsafe",
    )

    # Negative Test 19 (M4): lcProof
    expect_fail(
        "Check 1 (M4): lcProof trust-bypass axiom",
        {"HalachaLib/Spec/Evil.lean": "theorem fake : False := lcProof\n"},
        "lcProof",
    )

    # Negative Test 20 (M4): ofReduceNat
    expect_fail(
        "Check 1 (M4): ofReduceNat trust-bypass axiom",
        {"Tests/BadProof.lean": "def bypass := Lean.ofReduceNat\n"},
        "ofReduceNat",
    )

    # Negative Test 21 (M4): Rule A wildcard `| _ =>` on FlavorKind
    expect_fail(
        "Check 3 (M4): wildcard `| _ =>` on FlavorKind",
        {
            "HalachaLib/Spec/WildFlavor.lean": (
                "def badFlavor (f : FlavorKind) : Bool :=\n"
                "  match f with\n"
                "  | .pareve => true\n"
                "  | _ => false\n"
            )
        },
        "rule-a-wildcard",
    )

    # Negative Test 22 (M4): Rule A wildcard `| _ =>` on u.absorbed (Utensil wrapper)
    expect_fail(
        "Check 3 (M4): wildcard `| _ =>` on u.absorbed (Utensil wrapper)",
        {
            "HalachaLib/Spec/WildUtensil.lean": (
                "def badUtensil (u : Utensil) : Bool :=\n"
                "  match u.absorbed with\n"
                "  | .pareve => true\n"
                "  | _ => false\n"
            )
        },
        "rule-a-wildcard",
    )

    # Positive Control 23: Clean repo with nested comments, strings, Name literals,
    # legitimate non-domain wildcards, explicit allow-wildcard annotation, SeifNN blocks,
    # clean Cli/ file, and properly wired GoldenTeshuvos.lean.
    clean_files = {
        "lakefile.toml": 'defaultTargets = ["HalachaLib", "AxiomAndShitaAudit"]\n',
        "HalachaLib/Core.lean": (
            "/-! Docstring mentioning sorry, @[implemented_by], native_decide, axiom, partial, lcProof, ofReduceNat,\n"
            "    /- nested comment with unsafe admit HalachaLib.Proofs -/ still comment! -/\n"
            "def hexDigit (n : Nat) : Char :=\n"
            "  match n % 16 with\n"
            "  | 0 => '0'\n"
            "  | _ => 'f'\n"
            "def treeEq : DisputeTree PsakResult → DisputeTree PsakResult → Bool\n"
            "  | .leaf r1, .leaf r2 => r1 == r2\n"
            "  | _, _ => false\n"
        ),
        "HalachaLib/Spec/Siman87.lean": (
            "-- Proved in HalachaLib.Proofs.Siman87 (comment must not fail Check 2!)\n"
            "import HalachaLib.Core\n"
            "namespace HalachaLib.Spec.Siman87\n"
            "namespace Seif01\n"
            "def goodEval (k : AnimalKind) (ctx : RulingContext) (xs : List Nat) : Nat :=\n"
            "  let flavor := some k\n"
            "  let n := match xs with\n"
            "    | [] => 0\n"
            "    | _ => 1\n"
            "  let _ := match flavor with | some _ => true | _ => false\n"
            "  match k with\n"
            "  | .behemahTehorah _ => n\n"
            "  | _ => n -- audit:allow-wildcard(synthetic opt-out test)\n"
            "end Seif01\n"
            "namespace Seif02\n"
            "def seifTwo : Nat := 2\n"
            "end Seif02\n"
            "end HalachaLib.Spec.Siman87\n"
        ),
        "Cli/AskPsak.lean": (
            "-- Clean CLI entrypoint (mentions partial/unsafe/lcProof/ofReduceNat only in comments)\n"
            "def main : IO Unit := pure ()\n"
        ),
        "Tests/AxiomAndShitaAudit.lean": (
            "import Tests.GoldenTeshuvos\n"
            'def allowedAxioms : List Name := [`propext, `sorryAx]\n'
            'def banner : String := s!"AUDIT PASSED (0 sorry, 0 axiom, 0 native_decide)"\n'
        ),
        "Tests/GoldenTeshuvos.lean": "theorem golden_ok : True := trivial\n",
    }
    expect_pass("Clean repo (nested comments, strings, Name quotes, non-domain wildcards, clean Cli/, wired golden)", clean_files)

    # Positive Control 24: Verify Check 4 --manifest-json determinism (comment edit keeps hash, code edit changes hash)
    with tempfile.TemporaryDirectory(prefix="torah_lean_audit_selftest_") as td:
        root = Path(td)
        for rel, body in clean_files.items():
            write(root, rel, body)
        r1 = invoke(root, ["--manifest-json"])
        try:
            j1 = json.loads(r1.stdout)
            h1 = {e["seif"]: e["sha256"] for e in j1["entries"]}
            assert r1.returncode == 0 and set(h1.keys()) == {"Seif01", "Seif02"}, f"unexpected manifest: {j1}"

            # Edit only a comment inside Seif02 -> hash MUST remain identical
            p = root / "HalachaLib/Spec/Siman87.lean"
            p.write_text(
                p.read_text(encoding="utf-8").replace("def seifTwo : Nat := 2", "-- comment\ndef seifTwo : Nat := 2"),
                encoding="utf-8",
            )
            r2 = invoke(root, ["--manifest-json"])
            h2 = {e["seif"]: e["sha256"] for e in json.loads(r2.stdout)["entries"]}
            assert h2["Seif02"] == h1["Seif02"], "comment-only edit unexpectedly changed Seif02 hash!"

            # Edit code inside Seif02 -> hash MUST change
            p.write_text(
                p.read_text(encoding="utf-8").replace("def seifTwo : Nat := 2", "def seifTwo : Nat := 3"),
                encoding="utf-8",
            )
            r3 = invoke(root, ["--manifest-json"])
            h3 = {e["seif"]: e["sha256"] for e in json.loads(r3.stdout)["entries"]}
            assert h3["Seif02"] != h1["Seif02"], "code edit did not change Seif02 hash!"
            assert h3["Seif01"] == h1["Seif01"], "Seif02 edit unexpectedly changed Seif01 hash!"

            print("  [PASS] Check 4 manifest JSON determinism & isolation verified")
            passed += 1
        except Exception as exc:
            print(f"  [FAIL] Check 4 manifest JSON verification failed: {exc}")
            print(r1.stdout)
            print(r1.stderr)
            failed += 1

    print(f"\nSelf-test summary: {passed} passed, {failed} failed.")
    return 0 if failed == 0 else 1


# ------------------------------------------------------------------------------
# Main CLI Entrypoint
# ------------------------------------------------------------------------------

def main(argv: Sequence[str]) -> int:
    default_root = Path(argv[0])
    script_path = argv[1]

    parser = argparse.ArgumentParser(
        prog="ci/audit_guards.sh",
        description="Anneal-grade static integrity & boundary guardrails for torah-lean.",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=default_root,
        help="Repository root directory (defaults to script's parent repo).",
    )
    parser.add_argument(
        "--manifest",
        action="store_true",
        help="Print the per-SeifNN SHA-256 hash manifest table and exit 0.",
    )
    parser.add_argument(
        "--manifest-json",
        action="store_true",
        help="Emit machine-readable JSON per-SeifNN hash manifest to stdout and exit 0.",
    )
    parser.add_argument(
        "--check-golden",
        action="store_true",
        help="Run only Check 5 (Golden Receipt Regression Hook).",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run synthetic negative & positive self-tests in /tmp and exit.",
    )
    parser.add_argument(
        "files",
        nargs="*",
        help="Optional specific .lean files (relative to --root or absolute) to scan.",
    )

    args = parser.parse_args(argv[2:])
    root = args.root.resolve()

    if args.self_test:
        return run_self_test(script_path)

    explicit_files: Optional[List[Path]] = None
    if args.files:
        explicit_files = []
        for f in args.files:
            p = Path(f)
            if not p.is_absolute():
                p = root / p
            if not p.is_file():
                print(f"[FAIL] Target file not found: {f}", file=sys.stderr)
                return 2
            explicit_files.append(p.resolve())

    if args.manifest_json:
        entries = build_seif_manifest(root, explicit_files)
        print(format_manifest_json(entries))
        return 0

    if args.manifest:
        entries = build_seif_manifest(root, explicit_files)
        print("=== Check 4: Per-SeifNN Namespace Hash Manifest ===")
        print(format_manifest_table(entries))
        return 0

    if args.check_golden:
        g_viols, g_msg = check_golden_hook(root)
        if g_viols:
            print(f"[FAIL] Check 5 (Golden Receipt Hook): {g_msg}")
            for v in g_viols:
                print(f"  - {v.file}:{v.line} [{v.rule}] {v.detail}")
            return 1
        print(f"[PASS] Check 5 (Golden Receipt Hook): {g_msg}")
        return 0

    # Full default audit (Checks 1–5)
    scan_files = (
        explicit_files
        if explicit_files is not None
        else collect_lean_files(root, ["HalachaLib", "Tests", "Cli"], include_root_halachalib=True)
    )

    all_violations: List[Violation] = []

    print(f"=== torah-lean Static Audit & Boundary Guardrails ({root}) ===")
    print(f"Scanning {len(scan_files)} Lean file(s)...\n")

    # Check 1
    v1 = check_banned_constructs(root, scan_files)
    if v1:
        print(f"[FAIL] Check 1 — Banned Trust-Bypass Constructs ({len(v1)} violation(s)):")
        for v in v1:
            print(f"  - {v.file}:{v.line} [{v.rule}] {v.detail}")
        all_violations.extend(v1)
    else:
        print(f"[PASS] Check 1 — Banned Trust-Bypass Constructs ({len(scan_files)} files clean)")

    # Check 2
    v2, spec_count = check_spec_import_boundary(root, explicit_files)
    if v2:
        print(f"[FAIL] Check 2 — Spec/ -> Proofs/ Import Boundary ({len(v2)} violation(s)):")
        for v in v2:
            print(f"  - {v.file}:{v.line} [{v.rule}] {v.detail}")
        all_violations.extend(v2)
    elif spec_count == 0:
        print("[PASS] Check 2 — Spec/ -> Proofs/ Import Boundary (0 Spec/ files present yet)")
    else:
        print(f"[PASS] Check 2 — Spec/ -> Proofs/ Import Boundary ({spec_count} Spec/ file(s) clean)")

    # Check 3
    v3 = check_rule_a_wildcards(root, scan_files)
    if v3:
        print(f"[FAIL] Check 3 — Rule A Wildcard-Match Lint ({len(v3)} violation(s)):")
        for v in v3:
            print(f"  - {v.file}:{v.line} [{v.rule}] {v.detail}")
        all_violations.extend(v3)
    else:
        print("[PASS] Check 3 — Rule A Wildcard-Match Lint (0 core domain catch-all wildcards)")

    # Check 4
    entries = build_seif_manifest(root, explicit_files)
    print(f"[PASS] Check 4 — Per-SeifNN Namespace Hash Manifest ({len(entries)} Seif block(s)):")
    print(format_manifest_table(entries))

    # Check 5
    v5, g_msg = check_golden_hook(root)
    if v5:
        print(f"[FAIL] Check 5 — Golden Receipt Regression Hook: {g_msg}")
        for v in v5:
            print(f"  - {v.file}:{v.line} [{v.rule}] {v.detail}")
        all_violations.extend(v5)
    else:
        print(f"[PASS] Check 5 — Golden Receipt Regression Hook ({g_msg})")

    print("")
    if all_violations:
        print(f"AUDIT GUARDS FAILED: {len(all_violations)} total violation(s) detected.")
        return 1
    print("ALL AUDIT GUARDS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
PYEOF
