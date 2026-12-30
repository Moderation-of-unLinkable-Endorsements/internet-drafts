#!/usr/bin/env python3
"""Check cross-references between the MOLE Internet-Drafts and the Lean specification.

Verifies deterministically that:
1. Every ``{#anchor}`` cited in ``lean/README.md``, ``lean/MoleSpec.lean``, or
   ``lean/MoleSpec/**/*.lean`` exists as an explicit ``{#anchor}`` in the five core
   MOLE drafts (excluding literal ``{#anchor}`` syntax examples in
   ``lean/MoleSpec/Architecture.lean`` and ``lean/README.md``), and every
   ``SectionRef`` literal (anonymous constructor, ``SectionRef.mk``, or struct
   literal, including multiline and ``Draft.``-qualified forms) resolves to an
   explicit anchor or auto-generated heading slug in the named core draft. Draft
   scanning skips YAML frontmatter, HTML comments, and column-0 fenced code blocks,
   and emits an auto-slug only when a heading has no explicit ``{#...}``.
2. Each of the five core MOLE drafts has exactly one ``{#formal-verification-summary}``
   subsection with no uppercase BCP 14 requirement keywords (including in its
   heading). Every ``<dl>`` entry (or pipe-table row) cites only ``MoleSpec.*``
   theorems registered in ``headlineTheorems`` in ``lean/scripts/CheckAxioms.lean``,
   every prose ``MoleSpec.*`` identifier is a registered headline or a non-private
   ``theorem``/``lemma`` declared under ``lean/MoleSpec/``, and every backticked
   token is checked against prefix typos, unqualified theorem names, ``..``
   traversal, bad extensions, missing ``lean/`` paths, and missing ``.html`` pages
   or ``#fragment`` IDs.
3. Each entry's ``(theorem, module, book page)`` pairing holds: each theorem is
   declared in one of the entry's cited ``.lean`` files (with no unused module),
   and each theorem's anchor exists in one of the entry's cited book pages (and
   every extra cited book page mentions at least one of the entry's theorems).
   When ``--site`` is supplied, pages and IDs are checked against the rendered HTML;
   otherwise they are derived from ``lean/MoleSpec/Book/Contents.lean`` and its
   included ``#doc (Manual)`` chapters.
"""

from __future__ import annotations

import argparse
import re
import sys
from dataclasses import dataclass
from pathlib import Path

CORE_DRAFTS: tuple[str, ...] = (
    "draft-jms-mole-architecture.md",
    "draft-authors-mole-anchor-protocol.md",
    "draft-authors-mole-moderator-protocol.md",
    "draft-authors-mole-vole-ihat.md",
    "draft-authors-mole-vole-act.md",
)

DRAFT_CONSTRUCTORS: dict[str, str] = {
    "architecture": "draft-jms-mole-architecture.md",
    "anchorProtocol": "draft-authors-mole-anchor-protocol.md",
    "moderatorProtocol": "draft-authors-mole-moderator-protocol.md",
    "voleIhat": "draft-authors-mole-vole-ihat.md",
    "voleAct": "draft-authors-mole-vole-act.md",
}

# Literal metavariables documenting kramdown-rfc anchor syntax in prose.
PLACEHOLDER_ANCHORS: frozenset[tuple[str, str]] = frozenset(
    {
        ("lean/MoleSpec/Architecture.lean", "anchor"),
        ("lean/README.md", "anchor"),
    }
)

BUILTIN_BOOK_PAGES: frozenset[str] = frozenset(
    {"index.html", "find/index.html", "search/index.html"}
)

REVIEWER_GUIDE_FILES: tuple[str, ...] = (
    "lean/MoleSpec/Book/ReviewEndorsement.lean",
    "lean/MoleSpec/Book/ReviewCredential.lean",
    "lean/MoleSpec/Book/ReviewModeration.lean",
    "lean/MoleSpec/Book/ReviewRequestBinding.lean",
)

REVIEW_FILE_LINE_RE = re.compile(r"`((?:lean/)?MoleSpec/[A-Za-z0-9_./-]+\.lean):(\d+)`")
VERSO_NAME_RE = re.compile(r"\{name\s+([A-Za-z0-9_.'?]+)\}")
DECL_LINE_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:protected\s+|noncomputable\s+|public\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+([A-Za-z0-9_.'?]+)"
)

SUMMARY_ANCHOR = "formal-verification-summary"

ANCHOR_RE = re.compile(r"\{#([A-Za-z0-9_.:-]+)\}")
IAL_LINE_RE = re.compile(r"^\{:[^}]*\}\s*$")
HEADING_RE = re.compile(r"^(#{1,6})[ \t]+(.*?)\s*$")
SECTION_BREAK_RE = re.compile(r"^---[ \t]+(?:middle|back)\b")
FENCE_RE = re.compile(r"^(`{3,}|~{3,})(.*)$")
CODE_SPAN_RE = re.compile(r"`([^`]+)`")
HTML_ID_RE = re.compile(r'\bid="([^"]+)"')

_DRAFT_CTORS = "|".join(DRAFT_CONSTRUCTORS)
_DRAFT_EXPR = rf"(?:(?:MoleSpec\.)?Draft)?\.({_DRAFT_CTORS})\b"
SECTION_REF_PATTERNS: tuple[tuple[re.Pattern[str], bool], ...] = (
    (
        re.compile(rf'⟨\s*{_DRAFT_EXPR}\s*,\s*"([^"]*)"\s*⟩', re.DOTALL),
        False,
    ),
    (
        re.compile(
            rf'\b(?:MoleSpec\.)?SectionRef\.mk\s+\(?\s*{_DRAFT_EXPR}\s*\)?'
            r'\s+"([^"]*)"',
            re.DOTALL,
        ),
        False,
    ),
    (
        re.compile(
            rf'\{{[^{{}}]*?\bdraft\s*:=\s*{_DRAFT_EXPR}\s*(?:,\s*|\s+)'
            r'anchor\s*:=\s*"([^"]*)"[^{}]*?\}',
            re.DOTALL,
        ),
        False,
    ),
    (
        re.compile(
            r'\{[^{}]*?\banchor\s*:=\s*"([^"]*)"\s*(?:,\s*|\s+)'
            rf"draft\s*:=\s*{_DRAFT_EXPR}[^{{}}]*?\}}",
            re.DOTALL,
        ),
        True,
    ),
)

HEADLINE_DECL_RE = re.compile(r"\bdef\s+headlineTheorems\b.*?:=\s*#?\[", re.DOTALL)
HEADLINE_NAME_RE = re.compile(r"`(MoleSpec(?:\.[A-Za-z0-9_'?]+)+)")
MOLESPEC_FULL_RE = re.compile(r"^MoleSpec(?:\.[A-Za-z0-9_'?]+)+$")
MOLE_PREFIX_TYPO_RE = re.compile(r"^Mole[A-Za-z0-9_']*\.", re.IGNORECASE)
CAP_DOTTED_RE = re.compile(r"^[A-Z][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)+$")
STRICT_MODULE_RE = re.compile(r"^lean/MoleSpec(?:/[A-Za-z0-9_-]+)*\.lean$")
STRICT_PAGE_RE = re.compile(
    r"^(?:[A-Za-z0-9_-]+/)*[A-Za-z0-9_-]+\.html(?:#[A-Za-z0-9_.:-]+)?$"
)
RAW_LEAN_PATH_RE = re.compile(r"(?<![A-Za-z0-9_./-])lean/[A-Za-z0-9_./-]+")
RAW_HTML_RE = re.compile(
    r"(?<![A-Za-z0-9_./-])[A-Za-z0-9_./-]+\.html?(?:#[A-Za-z0-9_.:-]*)?\b",
    re.IGNORECASE,
)
BCP14_RE = re.compile(
    r"\b(?:MUST|REQUIRED|SHALL|SHOULD|RECOMMENDED|MAY|OPTIONAL)\b"
)
SLOT_LABEL_RE = re.compile(r"\b(Theorems?|Modules?|Book|Scope):")
TABLE_SEP_RE = re.compile(r"^\|?(?:\s*:?-{3,}:?\s*\|)+\s*:?-{3,}:?\s*\|?$")

NS_RE = re.compile(r"^(?:public\s+)?namespace\s+([A-Za-z0-9_.']+)")
SEC_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:public\s+|noncomputable\s+|private\s+)*"
    r"section(?:\s+[A-Za-z0-9_.']+)?$"
)
MUTUAL_RE = re.compile(r"^mutual\s*$")
END_RE = re.compile(r"^end(?:\s+[A-Za-z0-9_.']+)?$")
THM_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:protected\s+|noncomputable\s+|public\s+)*"
    r"(?:theorem|lemma)\s+([A-Za-z0-9_.'?]+)"
)
NON_THM_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:protected\s+|noncomputable\s+|public\s+)*"
    r"(structure|inductive|class|def|abbrev)\s+([A-Za-z0-9_.'?]+)"
)
CTOR_RE = re.compile(r"^\|\s*([A-Za-z_][A-Za-z0-9_']*)")
DOC_TITLE_RE = re.compile(r'^#doc\s*\(\s*Manual\s*\)\s*"([^"]+)"', re.MULTILINE)
INCLUDE_RE = re.compile(r"\{include\s+0\s+(MoleSpec\.Book\.[A-Za-z0-9_.]+)\}")
META_FILE_RE = re.compile(r'^\s*file\s*:=\s*"([^"]+)"', re.MULTILINE)
META_TAG_RE = re.compile(r'^\s*tag\s*:=\s*"([^"]+)"', re.MULTILINE)
DOCSTRING_RE = re.compile(r"\{docstring\s+([A-Za-z0-9_.'?]+)")
OPEN_MOLESPEC_RE = re.compile(
    r"^open\s+(?!scoped\b)(?:[A-Za-z0-9_.']+\s+)*MoleSpec(?:\s|$)", re.MULTILINE
)


@dataclass(frozen=True)
class LeanIndex:
    """Declarations indexed from non-book ``lean/MoleSpec`` sources."""

    theorems: dict[str, set[str]]
    non_theorem_suffixes: set[str]


@dataclass(frozen=True)
class BookIndex:
    """Available Verso book pages, their anchor IDs, and searchable text."""

    pages: dict[str, set[str]]
    texts: dict[str, str]
    source_label: str


@dataclass(frozen=True)
class SummaryEntry:
    """One ``<dl>`` entry or pipe-table row inside a summary subsection."""

    lineno: int
    kind: str  # "dl" or "table"
    lines: list[tuple[int, str]]


def heading_slug(text: str) -> str:
    """Compute kramdown's auto-generated ID for a heading without ``{#...}``."""
    cleaned = text.replace("`", "").strip().lower()
    cleaned = re.sub(r"[^a-z0-9\s-]", "", cleaned)
    return re.sub(r"\s+", "-", cleaned).strip("-")


def verso_slug(title: str) -> str:
    """Compute Verso Manual's default directory slug for a chapter title."""
    cleaned = re.sub(r"[^A-Za-z0-9\s-]", "", title).strip()
    return re.sub(r"\s+", "-", cleaned)


def strip_lean_comments(text: str) -> str:
    """Strip nested ``/- ... -/`` and ``--`` comments while preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        if depth == 0 and in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
        elif depth == 0 and ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0 and text[i : i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            i = nl
        else:
            if depth == 0 or ch == "\n":
                out.append(ch)
            i += 1
    return "".join(out)


def scan_markdown_lines(
    lines: list[str], *, label: str, skip_frontmatter: bool = True
) -> tuple[list[tuple[int, str, bool]], list[str]]:
    """Return ``(lineno, comment_stripped_line, in_fence)`` outside frontmatter.

    Fenced code blocks are recognized strictly at column 0 and closed only by a
    column-0 fence of the same character, length >= opener, and empty remainder.
    """
    errors: list[str] = []
    start = 0
    if skip_frontmatter and lines and lines[0].strip() == "---":
        start = 1
        while start < len(lines) and lines[start].strip() not in ("---", "..."):
            start += 1
        if start >= len(lines):
            errors.append(f"{label}: unclosed YAML frontmatter")
            return [], errors
        start += 1

    result: list[tuple[int, str, bool]] = []
    fence_char: str | None = None
    fence_len = 0
    in_comment = False
    for idx in range(start, len(lines)):
        raw = lines[idx]
        lineno = idx + 1
        if fence_char is not None:
            match = FENCE_RE.match(raw)
            result.append((lineno, raw, True))
            if (
                match
                and match.group(1)[0] == fence_char
                and len(match.group(1)) >= fence_len
                and match.group(2).strip() == ""
            ):
                fence_char = None
                fence_len = 0
            continue
        if not in_comment:
            match = FENCE_RE.match(raw)
            if match:
                fence_char = match.group(1)[0]
                fence_len = len(match.group(1))
                result.append((lineno, raw, True))
                continue
        parts: list[str] = []
        pos = 0
        while pos < len(raw):
            if in_comment:
                end = raw.find("-->", pos)
                if end == -1:
                    pos = len(raw)
                else:
                    in_comment = False
                    pos = end + 3
            else:
                beg = raw.find("<!--", pos)
                if beg == -1:
                    parts.append(raw[pos:])
                    pos = len(raw)
                else:
                    parts.append(raw[pos:beg])
                    in_comment = True
                    pos = beg + 4
        result.append((lineno, "".join(parts), False))

    if fence_char is not None:
        errors.append(f"{label}: unclosed fenced code block ({fence_char * fence_len})")
    if in_comment:
        errors.append(f"{label}: unclosed HTML comment")
    return result, errors


def collect_draft_anchors(
    repo_root: Path,
) -> tuple[set[str], dict[str, set[str]], list[str]]:
    """Return core-draft explicit anchors, per-draft valid anchors, and errors."""
    errors: list[str] = []
    all_explicit: set[str] = set()
    by_file: dict[str, set[str]] = {}
    for name in CORE_DRAFTS:
        path = repo_root / name
        if not path.is_file():
            errors.append(f"missing core draft: {name}")
            continue
        scanned, scan_errs = scan_markdown_lines(
            path.read_text(encoding="utf-8").splitlines(), label=name
        )
        errors.extend(scan_errs)
        explicit: set[str] = set()
        slugs: set[str] = set()
        for lineno, line, in_fence in scanned:
            if in_fence:
                continue
            no_code = CODE_SPAN_RE.sub("", line)
            found = ANCHOR_RE.findall(no_code)
            for anchor in found:
                if anchor in explicit:
                    errors.append(f"{name}:{lineno}: duplicate anchor {{#{anchor}}}")
                explicit.add(anchor)
            heading = HEADING_RE.match(line)
            if heading and not found:
                slug = heading_slug(heading.group(2))
                if slug:
                    slugs.add(slug)
        all_explicit.update(explicit)
        by_file[name] = explicit | slugs
    return all_explicit, by_file, errors


def check_lean_anchors(
    repo_root: Path,
    all_explicit: set[str],
    by_file: dict[str, set[str]],
) -> tuple[int, int, list[str]]:
    """Check ``{#anchor}`` citations and ``SectionRef`` literals in Lean and README."""
    errors: list[str] = []
    lean_root = repo_root / "lean" / "MoleSpec"
    lean_files = sorted(lean_root.rglob("*.lean")) if lean_root.is_dir() else []
    entry = repo_root / "lean" / "MoleSpec.lean"
    if entry.is_file():
        lean_files.insert(0, entry)
    if not lean_files:
        errors.append(f"no Lean files found under {lean_root}")
        return 0, 0, errors

    anchor_files = list(lean_files)
    readme = repo_root / "lean" / "README.md"
    if readme.is_file():
        anchor_files.insert(0, readme)

    anchor_count = 0
    for path in anchor_files:
        rel = path.relative_to(repo_root).as_posix()
        for lineno, line in enumerate(
            path.read_text(encoding="utf-8").splitlines(), start=1
        ):
            for match in ANCHOR_RE.finditer(line):
                anchor = match.group(1)
                if (rel, anchor) in PLACEHOLDER_ANCHORS:
                    continue
                anchor_count += 1
                if anchor not in all_explicit:
                    errors.append(
                        f"{rel}:{lineno}: unknown core-draft anchor {{#{anchor}}}"
                    )

    section_ref_count = 0
    for path in lean_files:
        rel = path.relative_to(repo_root).as_posix()
        code = strip_lean_comments(path.read_text(encoding="utf-8"))
        seen_spans: set[tuple[int, int]] = set()
        for pattern, swapped in SECTION_REF_PATTERNS:
            for match in pattern.finditer(code):
                if match.span() in seen_spans:
                    continue
                seen_spans.add(match.span())
                if swapped:
                    anchor, ctor = match.group(1), match.group(2)
                else:
                    ctor, anchor = match.group(1), match.group(2)
                lineno = code.count("\n", 0, match.start()) + 1
                draft_name = DRAFT_CONSTRUCTORS[ctor]
                section_ref_count += 1
                if anchor not in by_file.get(draft_name, set()):
                    errors.append(
                        f"{rel}:{lineno}: SectionRef .{ctor} {anchor!r} "
                        f"not found in {draft_name}"
                    )
    return anchor_count, section_ref_count, errors


def parse_headline_theorems(check_axioms: Path) -> tuple[set[str], list[str]]:
    """Extract ``headlineTheorems`` names from ``CheckAxioms.lean``."""
    if not check_axioms.is_file():
        return set(), [f"missing {check_axioms}"]
    code = strip_lean_comments(check_axioms.read_text(encoding="utf-8"))
    decl = HEADLINE_DECL_RE.search(code)
    if decl is None:
        return set(), [f"could not locate headlineTheorems in {check_axioms}"]
    depth = 1
    pos = decl.end()
    while pos < len(code) and depth > 0:
        if code[pos] == "[":
            depth += 1
        elif code[pos] == "]":
            depth -= 1
        pos += 1
    if depth != 0:
        return set(), [f"unclosed headlineTheorems list in {check_axioms}"]
    block = code[decl.end() : pos - 1]
    names = set(HEADLINE_NAME_RE.findall(block))
    if not names:
        return set(), [f"headlineTheorems is empty in {check_axioms}"]
    return names, []


def _add_dotted_suffixes(target: set[str], full_name: str) -> None:
    parts = full_name.split(".")
    for i in range(len(parts) - 1):
        suffix = ".".join(parts[i:])
        if not suffix.startswith("MoleSpec."):
            target.add(suffix)


def index_lean_declarations(repo_root: Path) -> LeanIndex:
    """Index non-private theorems and non-theorem symbols in ``lean/MoleSpec``."""
    theorems: dict[str, set[str]] = {}
    non_thm_suffixes: set[str] = set()
    spec_dir = repo_root / "lean" / "MoleSpec"
    files = sorted(spec_dir.rglob("*.lean")) if spec_dir.is_dir() else []
    entry = repo_root / "lean" / "MoleSpec.lean"
    if entry.is_file():
        files.insert(0, entry)

    for path in files:
        rel = path.relative_to(repo_root).as_posix()
        if rel.startswith("lean/MoleSpec/Book/"):
            continue
        code = strip_lean_comments(path.read_text(encoding="utf-8"))
        stack: list[tuple[str, str]] = []
        active_inductive: str | None = None
        for raw in code.splitlines():
            stripped = raw.strip()
            if not stripped:
                continue
            indent = len(raw) - len(raw.lstrip(" "))
            if active_inductive is not None:
                ctor = CTOR_RE.match(stripped)
                if ctor:
                    _add_dotted_suffixes(
                        non_thm_suffixes, f"{active_inductive}.{ctor.group(1)}"
                    )
                    continue
                if indent == 0:
                    active_inductive = None

            if (m := NS_RE.match(stripped)) is not None:
                stack.append(("ns", m.group(1)))
                continue
            if SEC_RE.match(stripped):
                stack.append(("sec", ""))
                continue
            if MUTUAL_RE.match(stripped):
                stack.append(("mut", ""))
                continue
            if END_RE.match(stripped):
                if stack:
                    stack.pop()
                continue

            prefix = ".".join(val for kind, val in stack if kind == "ns")
            if (m := THM_RE.match(stripped)) is not None:
                full = f"{prefix}.{m.group(1)}" if prefix else m.group(1)
                theorems.setdefault(full, set()).add(rel)
            elif (m := NON_THM_RE.match(stripped)) is not None:
                kind, name = m.group(1), m.group(2)
                full = f"{prefix}.{name}" if prefix else name
                _add_dotted_suffixes(non_thm_suffixes, full)
                if kind == "inductive":
                    active_inductive = full
    return LeanIndex(theorems=theorems, non_theorem_suffixes=non_thm_suffixes)


def _leading_meta_file(text: str, pos: int) -> str | None:
    rest = text[pos:].lstrip()
    if not rest.startswith("%%%"):
        return None
    end = rest.find("%%%", 3)
    if end == -1:
        return None
    match = META_FILE_RE.search(rest[3:end])
    return match.group(1) if match else None


def _verso_anchor_id(name: str) -> str:
    """Map a Lean declaration name to Verso's rendered HTML ``id`` attribute."""
    return name.replace(".", "___").replace("?", "___")


def _book_source_ids(text: str, lean_idx: LeanIndex | None = None) -> set[str]:
    ids: set[str] = set()
    opens_molespec = bool(OPEN_MOLESPEC_RE.search(text))
    for name in DOCSTRING_RE.findall(text):
        qualified = f"MoleSpec.{name}"
        if (
            opens_molespec
            and not name.startswith("MoleSpec.")
            and (lean_idx is None or qualified in lean_idx.theorems)
        ):
            ids.add(_verso_anchor_id(qualified))
        else:
            ids.add(_verso_anchor_id(name))
    ids.update(META_TAG_RE.findall(text))
    return ids


def build_book_index(
    repo_root: Path,
    site_dir: Path | None,
    site_arg: Path | None,
    lean_idx: LeanIndex | None = None,
) -> tuple[BookIndex | None, list[str]]:
    """Build a ``BookIndex`` from ``--site`` HTML or from ``Book/Contents.lean``."""
    if site_dir is not None:
        if not site_dir.is_dir():
            return None, [f"--site directory does not exist: {site_dir}"]
        pages: dict[str, set[str]] = {}
        texts: dict[str, str] = {}
        for html in sorted(site_dir.rglob("*.html")):
            rel = html.relative_to(site_dir).as_posix()
            content = html.read_text(encoding="utf-8")
            pages[rel] = set(HTML_ID_RE.findall(content))
            texts[rel] = content
        return BookIndex(pages, texts, str(site_arg or site_dir)), []

    contents_path = repo_root / "lean" / "MoleSpec" / "Book" / "Contents.lean"
    if not contents_path.is_file():
        return None, [f"missing {contents_path} (needed when --site is omitted)"]
    raw_contents = contents_path.read_text(encoding="utf-8")
    errors: list[str] = []
    pages = {p: set() for p in BUILTIN_BOOK_PAGES}
    texts = {p: "" for p in BUILTIN_BOOK_PAGES}
    if lean_idx is None:
        lean_idx = index_lean_declarations(repo_root)
    pages["index.html"] = _book_source_ids(raw_contents, lean_idx)
    texts["index.html"] = raw_contents

    scanned, scan_errs = scan_markdown_lines(
        raw_contents.splitlines(),
        label="lean/MoleSpec/Book/Contents.lean",
        skip_frontmatter=False,
    )
    errors.extend(scan_errs)
    lines = raw_contents.splitlines()
    for lineno, line, in_fence in scanned:
        if in_fence:
            continue
        heading = HEADING_RE.match(line)
        if heading and len(heading.group(1)) == 1:
            tail = "\n".join(lines[lineno:])
            slug = _leading_meta_file(tail, 0) or verso_slug(heading.group(2))
            page = f"{slug}/index.html"
            pages[page] = _book_source_ids(raw_contents, lean_idx)
            texts[page] = raw_contents
        for mod in INCLUDE_RE.findall(line):
            mod_path = repo_root / "lean" / (mod.replace(".", "/") + ".lean")
            if not mod_path.is_file():
                errors.append(f"Contents.lean:{lineno}: missing module {mod_path}")
                continue
            mod_text = mod_path.read_text(encoding="utf-8")
            doc = DOC_TITLE_RE.search(mod_text)
            if doc is None:
                errors.append(
                    f"{mod_path.relative_to(repo_root).as_posix()}: "
                    "missing #doc (Manual) title"
                )
                continue
            after_arrow = mod_text.find("\n", doc.end())
            meta_pos = after_arrow + 1 if after_arrow != -1 else len(mod_text)
            slug = _leading_meta_file(mod_text, meta_pos) or verso_slug(doc.group(1))
            page = f"{slug}/index.html"
            pages[page] = _book_source_ids(mod_text, lean_idx)
            texts[page] = mod_text
    return BookIndex(pages, texts, "Book/Contents.lean"), errors


def extract_summary_section(
    path: Path,
) -> tuple[tuple[int, str] | None, list[tuple[int, str, bool]], list[str]]:
    """Return ``(heading, body_lines, errors)`` for ``{#formal-verification-summary}``."""
    scanned, errors = scan_markdown_lines(
        path.read_text(encoding="utf-8").splitlines(), label=path.name
    )
    starts: list[tuple[int, int, int, str]] = []
    for pos, (lineno, line, in_fence) in enumerate(scanned):
        if in_fence:
            continue
        heading = HEADING_RE.match(line)
        if heading and SUMMARY_ANCHOR in ANCHOR_RE.findall(
            CODE_SPAN_RE.sub("", heading.group(2))
        ):
            starts.append((pos, len(heading.group(1)), lineno, line))
    if len(starts) != 1:
        errors.append(
            f"{path.name}: expected 1 {{#{SUMMARY_ANCHOR}}} heading, "
            f"found {len(starts)}"
        )
        return None, [], errors

    start_pos, level, head_lineno, head_line = starts[0]
    body: list[tuple[int, str, bool]] = []
    for lineno, line, in_fence in scanned[start_pos + 1 :]:
        if not in_fence:
            if SECTION_BREAK_RE.match(line):
                break
            heading = HEADING_RE.match(line)
            if heading and len(heading.group(1)) <= level:
                break
        body.append((lineno, line, in_fence))
    return (head_lineno, head_line), body, errors


def _has_unescaped_pipe(line: str) -> bool:
    no_code = CODE_SPAN_RE.sub("", line)
    return bool(re.search(r"(?<!\\)\|", no_code))


def split_summary_blocks(
    body: list[tuple[int, str, bool]],
) -> tuple[list[tuple[int, str]], list[SummaryEntry]]:
    """Partition summary body into prose lines and ``<dl>``/table entries."""
    prose: list[tuple[int, str]] = []
    entries: list[SummaryEntry] = []
    i = 0
    n = len(body)
    while i < n:
        lineno, line, in_fence = body[i]
        if in_fence:
            prose.append((lineno, line))
            i += 1
            continue
        stripped = line.strip()
        if not stripped or IAL_LINE_RE.match(stripped):
            i += 1
            continue
        # kramdown-rfc definition list entry: term line followed by `: ...`
        if (
            i + 1 < n
            and not body[i + 1][2]
            and re.match(r"^:[ \t]+", body[i + 1][1])
        ):
            entry_lines = [(lineno, line), (body[i + 1][0], body[i + 1][1])]
            i += 2
            while i < n and not body[i][2]:
                nxt_no, nxt_line, _ = body[i]
                nxt_stripped = nxt_line.strip()
                if not nxt_stripped or IAL_LINE_RE.match(nxt_stripped):
                    break
                if re.match(r"^:[ \t]+", nxt_line):
                    break
                entry_lines.append((nxt_no, nxt_line))
                i += 1
            entries.append(SummaryEntry(lineno, "dl", entry_lines))
            continue
        # Standalone `: ...` continuation definition
        if re.match(r"^:[ \t]+", line):
            entry_lines = [(lineno, line)]
            i += 1
            while i < n and not body[i][2] and body[i][1].strip():
                if IAL_LINE_RE.match(body[i][1].strip()):
                    break
                entry_lines.append((body[i][0], body[i][1]))
                i += 1
            entries.append(SummaryEntry(lineno, "dl", entry_lines))
            continue
        # Markdown pipe table (with or without leading/trailing `|`)
        if _has_unescaped_pipe(line):
            if TABLE_SEP_RE.match(stripped):
                i += 1
                continue
            if (
                i + 1 < n
                and not body[i + 1][2]
                and TABLE_SEP_RE.match(body[i + 1][1].strip())
            ):
                i += 2  # skip header + separator
                continue
            entries.append(SummaryEntry(lineno, "table", [(lineno, line)]))
            i += 1
            continue
        prose.append((lineno, line))
        i += 1
    return prose, entries


def _has_traversal(tok: str) -> bool:
    norm = tok.replace("\\", "/")
    return "\\" in tok or norm.startswith("/") or ".." in norm.split("/")


def _check_page_ref(
    ref: str,
    loc: str,
    book: BookIndex | None,
    errors: list[str],
) -> str | None:
    if _has_traversal(ref) or not STRICT_PAGE_RE.match(ref):
        errors.append(f"{loc}: invalid book page reference {ref!r}")
        return None
    page, _, frag = ref.partition("#")
    if book is None:
        return page
    if page not in book.pages:
        errors.append(f"{loc}: missing book page {page} (checked {book.source_label})")
        return None
    if frag and frag not in book.pages[page]:
        errors.append(
            f"{loc}: missing fragment #{frag} in {page} (checked {book.source_label})"
        )
    return page


def _check_lean_path(
    ref: str,
    loc: str,
    repo_root: Path,
    site_dir: Path | None,
    errors: list[str],
    *,
    strict_module: bool,
) -> bool:
    if _has_traversal(ref):
        errors.append(f"{loc}: disallowed path {ref!r}")
        return False
    if strict_module:
        if not STRICT_MODULE_RE.match(ref):
            errors.append(f"{loc}: invalid Lean module path {ref!r}")
            return False
        if not (repo_root / ref).is_file():
            errors.append(f"{loc}: missing Lean module path {ref}")
            return False
        return True
    if ref == "lean/":
        if not (repo_root / "lean").is_dir():
            errors.append(f"{loc}: missing directory lean/")
            return False
        return True
    if ref == "lean/_site/":
        if site_dir is not None and not site_dir.is_dir():
            errors.append(f"{loc}: missing site directory {site_dir}")
            return False
        return True
    target = repo_root / ref
    if ref.endswith("/"):
        if not target.is_dir():
            errors.append(f"{loc}: missing directory {ref}")
            return False
        return True
    if ref.startswith("lean/MoleSpec/") and not ref.endswith(".lean"):
        errors.append(f"{loc}: expected .lean extension on {ref!r}")
        return False
    if not target.is_file():
        errors.append(f"{loc}: missing file path {ref}")
        return False
    return True


def _check_token(
    tok: str,
    loc: str,
    *,
    in_entry: bool,
    repo_root: Path,
    site_dir: Path | None,
    headlines: set[str],
    lean_idx: LeanIndex,
    book: BookIndex | None,
    errors: list[str],
) -> tuple[int, int, int]:
    """Validate one backticked token anywhere in ``{#formal-verification-summary}``."""
    thm_n = mod_n = page_n = 0
    if " " in tok or "\t" in tok:
        # Also inspect identifiers and paths embedded in multi-word code spans.
        for sub in re.findall(
            r"(?<![A-Za-z0-9_./])(?:[Mm][Oo][Ll][Ee][A-Za-z0-9_']*|[A-Z][A-Za-z0-9_']*)"
            r"(?:\.[A-Za-z0-9_']+)+",
            tok,
        ):
            t, m, p = _check_token(
                sub, loc, in_entry=in_entry, repo_root=repo_root,
                site_dir=site_dir, headlines=headlines, lean_idx=lean_idx,
                book=book, errors=errors,
            )
            thm_n += t
            mod_n += m
            page_n += p
        for match in RAW_LEAN_PATH_RE.finditer(tok):
            ref = match.group(0).rstrip(".,;:)")
            if _check_lean_path(
                ref, loc, repo_root, site_dir, errors, strict_module=False
            ) and ref.endswith(".lean"):
                mod_n += 1
        for match in RAW_HTML_RE.finditer(tok):
            ref = match.group(0).rstrip(".,;:)")
            if _check_page_ref(ref, loc, book, errors) is not None:
                page_n += 1
        return thm_n, mod_n, page_n

    if tok.startswith("MoleSpec."):
        if not MOLESPEC_FULL_RE.match(tok):
            errors.append(f"{loc}: malformed MoleSpec identifier {tok!r}")
        elif in_entry:
            if tok not in headlines:
                errors.append(
                    f"{loc}: {tok} is not in CheckAxioms.lean headlineTheorems"
                )
            else:
                thm_n += 1
        elif tok in headlines or tok in lean_idx.theorems:
            thm_n += 1
        else:
            errors.append(
                f"{loc}: {tok} is not a registered headline or declared "
                "non-private theorem in lean/MoleSpec/"
            )
        return thm_n, mod_n, page_n

    if MOLE_PREFIX_TYPO_RE.match(tok):
        errors.append(f"{loc}: suspected MoleSpec prefix typo {tok!r}")
        return thm_n, mod_n, page_n

    if tok.startswith("lean/") or tok.startswith("lean\\"):
        if _check_lean_path(
            tok, loc, repo_root, site_dir, errors, strict_module=False
        ) and tok.endswith(".lean"):
            mod_n += 1
        return thm_n, mod_n, page_n

    if _has_traversal(tok) and ("/" in tok or "\\" in tok):
        errors.append(f"{loc}: disallowed path traversal in {tok!r}")
        return thm_n, mod_n, page_n

    if re.search(r"\.(?:html?|htmx)(?:#.*)?$", tok, re.IGNORECASE) or "/index." in tok:
        if _check_page_ref(tok, loc, book, errors) is not None:
            page_n += 1
        return thm_n, mod_n, page_n

    if re.search(r"\.(?:lean|len)$", tok, re.IGNORECASE):
        errors.append(f"{loc}: invalid or unqualified Lean path {tok!r}")
        return thm_n, mod_n, page_n

    if CAP_DOTTED_RE.match(tok):
        if f"MoleSpec.{tok}" in lean_idx.theorems or any(
            full.endswith(f".{tok}") for full in lean_idx.theorems
        ):
            errors.append(f"{loc}: theorem {tok!r} must be qualified with MoleSpec.")
        elif tok not in lean_idx.non_theorem_suffixes:
            errors.append(
                f"{loc}: unknown or unqualified dotted identifier {tok!r}"
            )
    return thm_n, mod_n, page_n


def _check_unbackticked(
    line: str,
    loc: str,
    *,
    in_entry: bool,
    repo_root: Path,
    site_dir: Path | None,
    headlines: set[str],
    lean_idx: LeanIndex,
    book: BookIndex | None,
    errors: list[str],
) -> tuple[int, int, int]:
    """Catch raw ``MoleSpec.*``, ``lean/...``, and ``*.html`` outside backticks."""
    plain = CODE_SPAN_RE.sub(" ", line)
    thm_n = mod_n = page_n = 0
    for ident in re.findall(
        r"(?<![A-Za-z0-9_./])Mole[A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)+",
        plain,
        flags=re.IGNORECASE,
    ):
        t, m, p = _check_token(
            ident, loc, in_entry=in_entry, repo_root=repo_root,
            site_dir=site_dir, headlines=headlines, lean_idx=lean_idx,
            book=book, errors=errors,
        )
        thm_n += t
        mod_n += m
        page_n += p
    for match in RAW_LEAN_PATH_RE.finditer(plain):
        ref = match.group(0).rstrip(".,;:)")
        if _check_lean_path(
            ref, loc, repo_root, site_dir, errors, strict_module=False
        ) and ref.endswith(".lean"):
            mod_n += 1
    for match in RAW_HTML_RE.finditer(plain):
        ref = match.group(0).rstrip(".,;:)")
        if _check_page_ref(ref, loc, book, errors) is not None:
            page_n += 1
    return thm_n, mod_n, page_n


def _parse_dl_slots(entry: SummaryEntry) -> dict[str, str]:
    """Split a ``<dl>`` definition body into ``theorem``/``module``/``book``/``scope``."""
    dd_lines = [
        re.sub(r"^:[ \t]+", "", ln) if idx == 1 or ln.startswith(":") else ln.strip()
        for idx, (_, ln) in enumerate(entry.lines)
        if idx >= 1 or ln.startswith(":")
    ]
    joined = " ".join(dd_lines)
    matches = list(SLOT_LABEL_RE.finditer(joined))
    slots: dict[str, str] = {}
    for idx, match in enumerate(matches):
        key = match.group(1).lower().rstrip("s")
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(joined)
        slots[key] = joined[match.end() : end]
    return slots


def _check_entry_pairing(
    name: str,
    entry: SummaryEntry,
    repo_root: Path,
    site_dir: Path | None,
    headlines: set[str],
    lean_idx: LeanIndex,
    book: BookIndex | None,
    errors: list[str],
) -> None:
    loc = f"{name}:{entry.lineno}"
    entry_thms: list[str] = []
    entry_mods: list[str] = []
    entry_pages: list[str] = []

    if entry.kind == "dl":
        slots = _parse_dl_slots(entry)
        for req in ("theorem", "module", "book"):
            if req not in slots:
                errors.append(f"{loc}: definition entry missing '{req.title()}:' slot")
        for tok in CODE_SPAN_RE.findall(slots.get("theorem", "")):
            if not MOLESPEC_FULL_RE.match(tok) or tok not in headlines:
                errors.append(
                    f"{loc}: Theorem(s) slot token {tok!r} is not a registered "
                    "MoleSpec.* headline theorem"
                )
            else:
                entry_thms.append(tok)
        for tok in CODE_SPAN_RE.findall(slots.get("module", "")):
            if _check_lean_path(
                tok, loc, repo_root, site_dir, errors, strict_module=True
            ):
                entry_mods.append(tok)
        for tok in CODE_SPAN_RE.findall(slots.get("book", "")):
            page = _check_page_ref(tok, loc, book, errors)
            if page is not None:
                entry_pages.append(page)
    else:
        text = " ".join(ln for _, ln in entry.lines)
        for tok in CODE_SPAN_RE.findall(text):
            if MOLESPEC_FULL_RE.match(tok) and tok in headlines:
                entry_thms.append(tok)
            elif STRICT_MODULE_RE.match(tok) and (repo_root / tok).is_file():
                entry_mods.append(tok)
            elif STRICT_PAGE_RE.match(tok):
                entry_pages.append(tok.partition("#")[0])

    if not entry_thms:
        errors.append(f"{loc}: entry cites no registered headline theorem")
    if not entry_mods:
        errors.append(f"{loc}: entry cites no valid lean/MoleSpec/*.lean module")
    if not entry_pages:
        errors.append(f"{loc}: entry cites no valid Verso book page")
    if not (entry_thms and entry_mods and entry_pages):
        return

    mod_set = set(entry_mods)
    used_mods: set[str] = set()
    for thm in entry_thms:
        decl_files = lean_idx.theorems.get(thm, set())
        matched = decl_files & mod_set
        if not matched:
            errors.append(
                f"{loc}: {thm} is not declared in entry module(s) "
                f"{sorted(mod_set)} (found in {sorted(decl_files)})"
            )
        else:
            used_mods.update(matched)
    for unused in sorted(mod_set - used_mods):
        errors.append(f"{loc}: cited module {unused} declares none of entry's theorems")

    if book is not None:
        used_pages: set[str] = set()
        for thm in entry_thms:
            anchor_id = _verso_anchor_id(thm)
            matched_pages = [
                p for p in entry_pages if anchor_id in book.pages.get(p, set())
            ]
            if not matched_pages:
                errors.append(
                    f"{loc}: {thm} (id={anchor_id}) not found in entry book page(s) "
                    f"{entry_pages}"
                )
            else:
                used_pages.update(matched_pages)
        for page in dict.fromkeys(entry_pages):
            if page in used_pages or page not in book.texts:
                continue
            page_text = book.texts[page]
            if not any(
                _verso_anchor_id(thm) in page_text
                or thm in page_text
                or re.search(rf"\b{re.escape(thm.rsplit('.', 1)[-1])}\b", page_text)
                for thm in entry_thms
            ):
                errors.append(
                    f"{loc}: cited book page {page} mentions none of entry's theorems"
                )


def check_draft_summaries(
    repo_root: Path,
    site_dir: Path | None,
    headlines: set[str],
    lean_idx: LeanIndex,
    book: BookIndex | None,
) -> tuple[int, int, int, int, list[str]]:
    """Validate all five core drafts' ``{#formal-verification-summary}`` sections."""
    errors: list[str] = []
    total_entries = total_thms = total_mods = total_pages = 0

    for name in CORE_DRAFTS:
        path = repo_root / name
        if not path.is_file():
            continue  # already reported by collect_draft_anchors
        heading, body, sec_errs = extract_summary_section(path)
        errors.extend(sec_errs)
        if heading is None:
            continue

        for lineno, line in [heading] + [(ln, txt) for ln, txt, _ in body]:
            for match in BCP14_RE.finditer(line):
                errors.append(
                    f"{name}:{lineno}: BCP 14 keyword {match.group(0)!r} "
                    f"in non-normative {{#{SUMMARY_ANCHOR}}}"
                )

        prose, entries = split_summary_blocks(body)
        draft_thms = draft_mods = draft_pages = 0
        for lineno, line in prose:
            loc = f"{name}:{lineno}"
            for tok in CODE_SPAN_RE.findall(line):
                t, m, p = _check_token(
                    tok, loc, in_entry=False, repo_root=repo_root,
                    site_dir=site_dir, headlines=headlines, lean_idx=lean_idx,
                    book=book, errors=errors,
                )
                draft_thms += t
                draft_mods += m
                draft_pages += p
            t, m, p = _check_unbackticked(
                line, loc, in_entry=False, repo_root=repo_root,
                site_dir=site_dir, headlines=headlines, lean_idx=lean_idx,
                book=book, errors=errors,
            )
            draft_thms += t
            draft_mods += m
            draft_pages += p

        for entry in entries:
            for lineno, line in entry.lines:
                loc = f"{name}:{lineno}"
                for tok in CODE_SPAN_RE.findall(line):
                    t, m, p = _check_token(
                        tok, loc, in_entry=True, repo_root=repo_root,
                        site_dir=site_dir, headlines=headlines,
                        lean_idx=lean_idx, book=book, errors=errors,
                    )
                    draft_thms += t
                    draft_mods += m
                    draft_pages += p
                t, m, p = _check_unbackticked(
                    line, loc, in_entry=True, repo_root=repo_root,
                    site_dir=site_dir, headlines=headlines, lean_idx=lean_idx,
                    book=book, errors=errors,
                )
                draft_thms += t
                draft_mods += m
                draft_pages += p
            _check_entry_pairing(
                name, entry, repo_root, site_dir, headlines, lean_idx, book, errors
            )

        if not entries:
            errors.append(f"{name}: no summary entries in {{#{SUMMARY_ANCHOR}}}")
        if draft_thms == 0:
            errors.append(f"{name}: no MoleSpec.* citations in {{#{SUMMARY_ANCHOR}}}")
        if draft_mods == 0:
            errors.append(
                f"{name}: no lean/MoleSpec/*.lean paths in {{#{SUMMARY_ANCHOR}}}"
            )
        if draft_pages == 0:
            errors.append(
                f"{name}: no Verso book page paths in {{#{SUMMARY_ANCHOR}}}"
            )
        total_entries += len(entries)
        total_thms += draft_thms
        total_mods += draft_mods
        total_pages += draft_pages

    # Deduplicate identical diagnostics (e.g. token + slot check on the same error).
    deduped = list(dict.fromkeys(errors))
    return total_entries, total_thms, total_mods, total_pages, deduped


def check_reviewer_guide_refs(repo_root: Path) -> tuple[int, list[str]]:
    """Verify every ``file:line`` reference in the four Verso Reviewer Guide pages.

    Checks that each guide page exists, each ``MoleSpec/...:<line>`` target file exists
    under ``lean/``, the 1-based line number is in range, and the declaration named in the
    immediately preceding ``{name ...}`` cell actually starts on that exact line.
    """
    errors: list[str] = []
    ref_count = 0
    file_cache: dict[Path, list[str]] = {}

    for rel_guide in REVIEWER_GUIDE_FILES:
        guide_path = repo_root / rel_guide
        if not guide_path.is_file():
            errors.append(f"missing Reviewer Guide page: {rel_guide}")
            continue
        lines = guide_path.read_text(encoding="utf-8").splitlines()
        guide_refs = 0
        for idx, line in enumerate(lines):
            lineno = idx + 1
            for match in REVIEW_FILE_LINE_RE.finditer(line):
                raw_target, line_str = match.group(1), match.group(2)
                guide_refs += 1
                ref_count += 1
                rel_under_lean = (
                    raw_target[len("lean/") :]
                    if raw_target.startswith("lean/")
                    else raw_target
                )
                if _has_traversal(rel_under_lean):
                    errors.append(
                        f"{rel_guide}:{lineno}: disallowed path {raw_target!r}"
                    )
                    continue
                target_path = repo_root / "lean" / rel_under_lean
                if not target_path.is_file():
                    errors.append(
                        f"{rel_guide}:{lineno}: target file does not exist: "
                        f"lean/{rel_under_lean}"
                    )
                    continue
                if target_path not in file_cache:
                    file_cache[target_path] = target_path.read_text(
                        encoding="utf-8"
                    ).splitlines()
                target_lines = file_cache[target_path]
                target_lineno = int(line_str)
                if target_lineno < 1 or target_lineno > len(target_lines):
                    errors.append(
                        f"{rel_guide}:{lineno}: line {target_lineno} out of range "
                        f"for lean/{rel_under_lean} (1..{len(target_lines)})"
                    )
                    continue
                # Find associated {name ...} on the same line or immediately preceding row cell.
                named: str | None = None
                for lookback in range(0, min(4, idx + 1)):
                    m_name = VERSO_NAME_RE.search(lines[idx - lookback])
                    if m_name is not None:
                        named = m_name.group(1)
                        break
                    if lookback > 0 and lines[idx - lookback].strip() == "*":
                        break
                if named is None:
                    errors.append(
                        f"{rel_guide}:{lineno}: file:line ref {raw_target}:{target_lineno} "
                        "has no associated {name ...} declaration"
                    )
                    continue
                target_line = target_lines[target_lineno - 1].strip()
                decl_match = DECL_LINE_RE.match(target_line)
                if decl_match is None:
                    errors.append(
                        f"{rel_guide}:{lineno}: lean/{rel_under_lean}:{target_lineno} "
                        f"does not start a Lean declaration for {named!r} "
                        f"(got {target_line!r})"
                    )
                    continue
                declared = decl_match.group(1)
                named_short = named.rsplit(".", 1)[-1]
                declared_short = declared.rsplit(".", 1)[-1]
                if not (
                    declared == named
                    or named.endswith("." + declared)
                    or declared_short == named_short
                ):
                    errors.append(
                        f"{rel_guide}:{lineno}: lean/{rel_under_lean}:{target_lineno} "
                        f"declares {declared!r}, expected {named!r}"
                    )
        if guide_refs == 0:
            errors.append(f"{rel_guide}: found no MoleSpec/...:<line> references")
    return ref_count, errors


def main(argv: list[str] | None = None) -> int:
    default_root = Path(__file__).resolve().parents[2]
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=default_root,
        help="Repository root directory (default: inferred from script path).",
    )
    parser.add_argument(
        "--site",
        type=Path,
        default=None,
        help="Rendered Verso book directory (e.g. lean/_site) to check page paths.",
    )
    args = parser.parse_args(argv)
    repo_root = args.repo_root.resolve()
    site_dir = args.site.resolve() if args.site is not None else None

    errors: list[str] = []
    all_explicit, by_file, anchor_errs = collect_draft_anchors(repo_root)
    errors.extend(anchor_errs)

    anchor_count, ref_count, lean_errs = check_lean_anchors(
        repo_root, all_explicit, by_file
    )
    errors.extend(lean_errs)

    headlines, hl_errs = parse_headline_theorems(
        repo_root / "lean" / "scripts" / "CheckAxioms.lean"
    )
    errors.extend(hl_errs)
    lean_idx = index_lean_declarations(repo_root)

    book, book_errs = build_book_index(repo_root, site_dir, args.site, lean_idx)
    errors.extend(book_errs)

    entry_count, thm_count, mod_count, page_count, draft_errs = check_draft_summaries(
        repo_root, site_dir, headlines, lean_idx, book
    )
    errors.extend(draft_errs)

    review_ref_count, review_errs = check_reviewer_guide_refs(repo_root)
    errors.extend(review_errs)

    if errors:
        print(
            f"draft reference check failed ({len(errors)} error(s)):",
            file=sys.stderr,
        )
        for err in errors:
            print(f"  {err}", file=sys.stderr)
        return 1

    assert book is not None
    print(
        f"draft reference check passed: {anchor_count} anchor citations "
        f"({len(all_explicit)} explicit core-draft anchors), {ref_count} "
        f"SectionRef literals, {len(CORE_DRAFTS)} core drafts ({entry_count} "
        f"entries, {thm_count} MoleSpec theorem refs against {len(headlines)} "
        f"headlines and {len(lean_idx.theorems)} declared theorems, "
        f"{mod_count} module-path refs, {page_count} book-page refs, "
        f"{review_ref_count} Reviewer Guide file:line refs across "
        f"{len(REVIEWER_GUIDE_FILES)} layer guides verified against {book.source_label})."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
