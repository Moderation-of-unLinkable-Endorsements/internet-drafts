#!/usr/bin/env python3
"""Check cross-references between the MOLE Internet-Drafts and the Lean specification.

Verifies deterministically that:
1. Every ``{#anchor}`` cited in ``lean/MoleSpec.lean`` or ``lean/MoleSpec/**/*.lean``
   exists as an explicit ``{#anchor}`` in some ``draft-*.md`` file (apart from the
   literal syntax example ``{#anchor}`` in ``lean/MoleSpec/Architecture.lean``), and
   every ``SectionRef`` literal ``⟨.<draft>, "<anchor>"⟩`` resolves to an explicit or
   heading-derived anchor in the named draft.
2. Each of the five core MOLE drafts has exactly one ``{#formal-verification-summary}``
   subsection with no uppercase BCP 14 requirement keywords; every ``MoleSpec.*``
   identifier cited in its table rows appears verbatim in ``headlineTheorems`` in
   ``lean/scripts/CheckAxioms.lean`` (and prose ``MoleSpec.*`` identifiers appear in
   ``headlineTheorems`` or match a ``lean/MoleSpec/`` module); and every cited
   ``lean/MoleSpec/...`` module path exists on disk.
3. When ``--site`` is supplied, every ``.../index.html`` (or ``index.html``) Verso book
   page cited in those five subsections exists under the rendered site directory.
"""

from __future__ import annotations

import argparse
import re
import sys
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

# Literal metavariable documenting kramdown-rfc anchor syntax in prose.
PLACEHOLDER_ANCHORS: frozenset[tuple[str, str]] = frozenset(
    {("lean/MoleSpec/Architecture.lean", "anchor")}
)

SUMMARY_ANCHOR = "formal-verification-summary"

ANCHOR_RE = re.compile(r"\{#([A-Za-z0-9_.:-]+)\}")
HEADING_RE = re.compile(r"^(#{1,6})\s+(.*?)\s*$")
SECTION_BREAK_RE = re.compile(r"^---\s+(?:middle|back)\b")
SECTION_REF_RE = re.compile(
    r"⟨\.(architecture|anchorProtocol|moderatorProtocol|voleIhat|voleAct)"
    r',\s*"([^"]+)"⟩'
)
HEADLINE_BLOCK_RE = re.compile(
    r"\bdef\s+headlineTheorems\b.*?:=\s*#?\[(.*?)\n\]", re.DOTALL
)
HEADLINE_NAME_RE = re.compile(r"`(MoleSpec(?:\.[A-Za-z0-9_']+)+)")
MOLESPEC_IDENT_RE = re.compile(
    r"(?<![A-Za-z0-9_./])MoleSpec(?:\.[A-Za-z0-9_']+)+"
)
MODULE_PATH_RE = re.compile(r"\blean/MoleSpec(?:/[A-Za-z0-9_.-]+)*\.lean\b")
BOOK_PAGE_RE = re.compile(r"(?<![A-Za-z0-9_./-])(?:[A-Za-z0-9_-]+/)*index\.html\b")
BCP14_RE = re.compile(
    r"\b(?:MUST|REQUIRED|SHALL|SHOULD|RECOMMENDED|MAY|OPTIONAL)\b"
)


def heading_slug(text: str) -> str:
    """Approximate kramdown's auto-generated ID for a Markdown heading."""
    cleaned = ANCHOR_RE.sub("", text).replace("`", "").strip().lower()
    cleaned = re.sub(r"[^a-z0-9\s-]", "", cleaned)
    return re.sub(r"\s+", "-", cleaned).strip("-")


def collect_draft_anchors(
    repo_root: Path,
) -> tuple[set[str], dict[str, set[str]], list[str]]:
    """Return all explicit anchors, per-draft explicit+slug anchors, and errors."""
    errors: list[str] = []
    draft_files = sorted(repo_root.glob("draft-*.md"))
    if not draft_files:
        errors.append(f"no draft-*.md files found under {repo_root}")
        return set(), {}, errors

    all_explicit: set[str] = set()
    by_file: dict[str, set[str]] = {}
    for path in draft_files:
        explicit: set[str] = set()
        slugs: set[str] = set()
        for line in path.read_text(encoding="utf-8").splitlines():
            for match in ANCHOR_RE.finditer(line):
                explicit.add(match.group(1))
            heading = HEADING_RE.match(line)
            if heading:
                slug = heading_slug(heading.group(2))
                if slug:
                    slugs.add(slug)
        all_explicit.update(explicit)
        by_file[path.name] = explicit | slugs
    return all_explicit, by_file, errors


def check_lean_anchors(
    repo_root: Path,
    all_explicit: set[str],
    by_file: dict[str, set[str]],
) -> tuple[int, int, list[str]]:
    """Check ``{#anchor}`` citations and ``SectionRef`` literals in Lean sources."""
    errors: list[str] = []
    lean_root = repo_root / "lean" / "MoleSpec"
    lean_files = sorted(lean_root.rglob("*.lean")) if lean_root.is_dir() else []
    entry = repo_root / "lean" / "MoleSpec.lean"
    if entry.is_file():
        lean_files.insert(0, entry)
    if not lean_files:
        errors.append(f"no Lean files found under {lean_root}")
        return 0, 0, errors

    anchor_count = 0
    section_ref_count = 0
    for path in lean_files:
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
                        f"{rel}:{lineno}: unknown draft anchor {{#{anchor}}}"
                    )
            for match in SECTION_REF_RE.finditer(line):
                ctor, anchor = match.group(1), match.group(2)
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
    text = check_axioms.read_text(encoding="utf-8")
    block = HEADLINE_BLOCK_RE.search(text)
    if block is None:
        return set(), [f"could not locate headlineTheorems in {check_axioms}"]
    names: set[str] = set()
    for raw_line in block.group(1).splitlines():
        code = raw_line.split("--", 1)[0]
        for match in HEADLINE_NAME_RE.finditer(code):
            names.add(match.group(1))
    if not names:
        return set(), [f"headlineTheorems is empty in {check_axioms}"]
    return names, []


def collect_lean_modules(repo_root: Path) -> set[str]:
    """Return dotted module names for all non-book ``lean/MoleSpec`` modules."""
    modules: set[str] = set()
    lean_dir = repo_root / "lean"
    if (lean_dir / "MoleSpec.lean").is_file():
        modules.add("MoleSpec")
    spec_dir = lean_dir / "MoleSpec"
    if spec_dir.is_dir():
        for path in sorted(spec_dir.rglob("*.lean")):
            rel = path.relative_to(lean_dir)
            if rel.parts[:2] == ("MoleSpec", "Book"):
                continue
            modules.add(".".join(rel.with_suffix("").parts))
    return modules


def extract_summary_section(
    path: Path,
) -> tuple[list[tuple[int, str]], list[str]]:
    """Return ``(lineno, line)`` pairs inside ``{#formal-verification-summary}``."""
    lines = path.read_text(encoding="utf-8").splitlines()
    starts: list[tuple[int, int]] = []
    for idx, line in enumerate(lines):
        heading = HEADING_RE.match(line)
        if heading and SUMMARY_ANCHOR in ANCHOR_RE.findall(heading.group(2)):
            starts.append((idx, len(heading.group(1))))
    if len(starts) != 1:
        return [], [
            f"{path.name}: expected 1 {{#{SUMMARY_ANCHOR}}} heading, "
            f"found {len(starts)}"
        ]
    start_idx, level = starts[0]
    body: list[tuple[int, str]] = []
    for idx in range(start_idx + 1, len(lines)):
        line = lines[idx]
        if SECTION_BREAK_RE.match(line):
            break
        heading = HEADING_RE.match(line)
        if heading and len(heading.group(1)) <= level:
            break
        body.append((idx + 1, line))
    return body, []


def check_draft_summaries(
    repo_root: Path,
    headlines: set[str],
    modules: set[str],
    site_dir: Path | None,
) -> tuple[int, int, int, list[str]]:
    """Validate theorem, module-path, and book-page citations in core drafts."""
    errors: list[str] = []
    if site_dir is not None and not site_dir.is_dir():
        errors.append(f"--site directory does not exist: {site_dir}")
        site_dir = None

    total_theorems = 0
    total_modules = 0
    total_pages = 0
    for name in CORE_DRAFTS:
        path = repo_root / name
        if not path.is_file():
            errors.append(f"missing core draft: {name}")
            continue
        body, sec_errors = extract_summary_section(path)
        if sec_errors:
            errors.extend(sec_errors)
            continue

        draft_theorems = 0
        draft_modules = 0
        draft_pages = 0
        for lineno, line in body:
            for match in BCP14_RE.finditer(line):
                errors.append(
                    f"{name}:{lineno}: BCP 14 keyword {match.group(0)!r} "
                    f"in non-normative {{#{SUMMARY_ANCHOR}}}"
                )
            is_table_row = line.lstrip().startswith("|")
            for match in MOLESPEC_IDENT_RE.finditer(line):
                ident = match.group(0)
                if is_table_row:
                    draft_theorems += 1
                    if ident not in headlines:
                        errors.append(
                            f"{name}:{lineno}: {ident} is not in "
                            "CheckAxioms.lean headlineTheorems"
                        )
                elif ident not in headlines and ident not in modules:
                    errors.append(
                        f"{name}:{lineno}: {ident} is neither a registered "
                        "headline theorem nor a MoleSpec module"
                    )
                else:
                    draft_theorems += 1
            for match in MODULE_PATH_RE.finditer(line):
                mod_rel = match.group(0)
                draft_modules += 1
                if not (repo_root / mod_rel).is_file():
                    errors.append(
                        f"{name}:{lineno}: missing Lean module path {mod_rel}"
                    )
            for match in BOOK_PAGE_RE.finditer(line):
                page = match.group(0)
                draft_pages += 1
                if site_dir is not None and not (site_dir / page).is_file():
                    errors.append(
                        f"{name}:{lineno}: missing book page {page} in {site_dir}"
                    )

        if draft_theorems == 0:
            errors.append(f"{name}: no MoleSpec.* citations in {{#{SUMMARY_ANCHOR}}}")
        if draft_modules == 0:
            errors.append(
                f"{name}: no lean/MoleSpec/*.lean paths in {{#{SUMMARY_ANCHOR}}}"
            )
        if draft_pages == 0:
            errors.append(
                f"{name}: no Verso book page paths in {{#{SUMMARY_ANCHOR}}}"
            )
        total_theorems += draft_theorems
        total_modules += draft_modules
        total_pages += draft_pages
    return total_theorems, total_modules, total_pages, errors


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
    modules = collect_lean_modules(repo_root)

    thm_count, mod_count, page_count, draft_errs = check_draft_summaries(
        repo_root, headlines, modules, site_dir
    )
    errors.extend(draft_errs)

    if errors:
        print(
            f"draft reference check failed ({len(errors)} error(s)):",
            file=sys.stderr,
        )
        for err in errors:
            print(f"  {err}", file=sys.stderr)
        return 1

    site_note = (
        f", {page_count} book-page refs verified in {args.site}"
        if site_dir is not None
        else f", {page_count} book-page refs found (--site not passed)"
    )
    print(
        f"draft reference check passed: {anchor_count} Lean anchor citations "
        f"({len(all_explicit)} explicit draft anchors), {ref_count} SectionRef "
        f"literals, {len(CORE_DRAFTS)} core drafts ({thm_count} MoleSpec refs "
        f"against {len(headlines)} headlines, {mod_count} module-path refs"
        f"{site_note})."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
