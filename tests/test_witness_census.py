"""
Witness census — every numerical witness of the manuscript is backed by a test
================================================================================
The manuscript tags its claims with the verification tags of the family
convention:

    \\witness[KEY]{N}           numerical witness, inline or block
                                  (the position of the call picks the render)
    \\NumericalWitness{...}     legacy form, still parsed

KEY is either a document ``\\label`` (the legacy form) or, since the testref
migration of the N marks, the anchor of the test that checks the number,
folded into the tag as ``\\witness[\\testref{test_x}]{N}`` (contract §6.1 —
"P and N, with ``\\testref`` as the test anchor" — and §6.5 rule 4).

A numerical tag is only honest if (a) each part of KEY resolves to what it
claims to name: a ``\\testref{...}`` part to a node of THIS suite, a bare part
to a real ``\\label`` of the document, (b) at least one test in this suite
carries that name, and (c) no single witness call repeats a key.  This test
turns that contract into a rule the suite keeps, so a retag or a new claim
cannot drift away from its backing.

Proof witnesses (\\witness[ids]{P}) are backed by lean/, not by
pytest; their resolution is checked against lean/CW6_complete_v2.lean by the
Lean build, not here.
"""
import ast
import re
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
CHAPTERS = sorted((REPO_ROOT / "src" / "chapters").glob("*.tex"))
TEST_FILES = sorted((REPO_ROOT / "tests").glob("test_*.py"))

_TESTREF = re.compile(r"^\\testref\{(.*)\}$", re.DOTALL)


def _unescape(key: str) -> str:
    return key.replace(r"\_", "_").strip()


def _split_ids(arg: str) -> list[str]:
    """Top-level commas only: a comma inside ``\\testref{...}`` does not split."""
    parts: list[str] = []
    depth, current = 0, ""
    for char in arg:
        if char == "{":
            depth += 1
        elif char == "}":
            depth -= 1
        if char == "," and depth == 0:
            parts.append(current)
            current = ""
        else:
            current += char
    parts.append(current)
    return [key for key in (_unescape(part) for part in parts) if key.strip()]


def _anchor(key: str):
    """The test node id a ``\\testref{...}`` part names; ``None`` for a bare
    (document-label) part."""
    matched = _TESTREF.match(key)
    return matched.group(1).strip() if matched else None


def _test_node_ids() -> set[str]:
    """Every node id the suite answers to: ``test_x`` and ``Class::test_x``."""
    ids: set[str] = set()

    def walk(node, classes):
        for child in ast.iter_child_nodes(node):
            if isinstance(child, ast.ClassDef):
                walk(child, [*classes, child.name])
            elif isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef)):
                if child.name.startswith("test_"):
                    ids.add(child.name)
                    if classes:
                        ids.add("::".join([*classes, child.name]))
                walk(child, classes)
            else:
                walk(child, classes)

    for path in TEST_FILES:
        tree = ast.parse(path.read_text(encoding="utf-8", errors="replace"))
        walk(tree, [])
    return ids


def _numeric_keys(text: str):
    """All numerical-witness keys of one chapter, one list per witness call."""
    calls = []
    for m in re.finditer(r"\\witness\s*\[([^\]]+)\]\{N\}", text):
        calls.append(_split_ids(m.group(1)))
    for m in re.finditer(r"\\NumericalWitness(?:Block)?\{([^}]*)\}", text):
        calls.append([_unescape(k) for k in m.group(1).split(",") if k.strip()])
    return calls


@pytest.fixture(scope="module")
def witness_calls():
    assert CHAPTERS, "no src/chapters/*.tex found"
    calls = []
    for chapter in CHAPTERS:
        for keys in _numeric_keys(chapter.read_text(encoding="utf-8", errors="replace")):
            calls.append((chapter.name, [k for k in keys if k != "..."]))
    return [c for c in calls if c[1]]          # drop the {...} legend placeholders


@pytest.fixture(scope="module")
def labels():
    found = set()
    for chapter in CHAPTERS:
        found.update(re.findall(r"\\label\{([^}]*)\}",
                                chapter.read_text(encoding="utf-8", errors="replace")))
    return found


@pytest.fixture(scope="module")
def node_ids():
    assert TEST_FILES, "no tests/test_*.py found"
    return _test_node_ids()


def test_every_numerical_key_resolves(witness_calls, labels, node_ids):
    """(a) a numerical tag names what it claims to name: a ``\\testref{...}``
    part is a node of this suite (contract §6.5 rule 4), a bare part is a
    ``\\label`` that exists in the manuscript."""
    broken = []
    for chapter, keys in witness_calls:
        for key in keys:
            anchor = _anchor(key)
            if anchor is None:
                if key not in labels:
                    broken.append(f"{chapter}:{key} (no \\label)")
            elif anchor not in node_ids:
                broken.append(f"{chapter}:{anchor} (no such test node)")
    assert not broken, (
        "numerical witness keys that resolve to nothing — a test anchor must "
        "be a node of this suite, a legacy key a real label: "
        + "; ".join(broken)
    )


def test_every_numerical_key_is_backed_by_a_test(witness_calls):
    """(b) each numerical tag is named by at least one test module: the
    function name behind a ``\\testref`` anchor, the key itself otherwise."""
    assert TEST_FILES, "no tests/test_*.py found"
    corpus = "\n".join(f.read_text(encoding="utf-8", errors="replace") for f in TEST_FILES)
    unbacked = set()
    for _, keys in witness_calls:
        for key in keys:
            anchor = _anchor(key)
            named = anchor.rsplit("::", 1)[-1] if anchor is not None else key
            if named not in corpus:
                unbacked.add(f"{named}")
    assert not sorted(unbacked), f"numerical witness keys no test refers to: {sorted(unbacked)}"


def test_no_key_repeated_inside_one_call(witness_calls):
    """(c) a witness call names each key once (duplication inside a call is a
    copy/paste, not two witnesses)."""
    repeated = []
    for chapter, keys in witness_calls:
        seen = set()
        for key in keys:
            if key in seen:
                repeated.append(f"{chapter}:{key}")
            seen.add(key)
    assert not repeated, f"keys repeated inside one witness call: {repeated}"


def test_the_census_sees_a_real_set_of_tags(witness_calls):
    """Sanity: the census is looking at a non-trivial set of numerical tags,
    not at an empty parse."""
    assert len(witness_calls) >= 10
