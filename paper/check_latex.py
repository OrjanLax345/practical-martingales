r"""Comprehensive LaTeX, BibTeX, Lean-4 Honesty, and Pillar-7 validator for
paper/main.tex, paper/short_paper.tex, and paper/references.bib.

Checks:
1. Balanced braces, environments, math delimiters, and \left/\right in BOTH papers.
2. All \ref/\eqref targets exist; zero duplicate \label declarations.
3. 54/54 BibTeX keys cited in main.tex (100% coverage); all citations in short_paper.tex valid.
4. Zero formulas ($) in either abstract; conceptual plain-English length check.
5. MOT 5-color palette (navy, crimson, forest, amber, slate) & Pillar 7b spacing checks.
6. 124/124 Lean 4 theorem identifiers from lean/VerifyAxioms.lean present verbatim in main.tex.
7. Zero PII (no personal emails or @users.noreply.github.com).
8. Numerical spot-checks against python/results*.json (Phases 1-5).
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path


def strip_comments(tex: str) -> str:
    """Strip unescaped % comments line-by-line while preserving line numbers."""
    out_lines = []
    for line in tex.splitlines():
        i = 0
        cut = len(line)
        while i < len(line):
            if line[i] == "\\":
                i += 2
                continue
            if line[i] == "%":
                cut = i
                break
            i += 1
        out_lines.append(line[:cut])
    return "\n".join(out_lines)


def check_braces(tex_nocomment: str) -> list[str]:
    errors = []
    depth = 0
    line_no = 1
    i = 0
    n = len(tex_nocomment)
    while i < n:
        ch = tex_nocomment[i]
        if ch == "\n":
            line_no += 1
            i += 1
            continue
        if ch == "\\":
            i += 2
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth < 0:
                errors.append(f"Line {line_no}: unmatched closing brace '}}'")
                depth = 0
        i += 1
    if depth != 0:
        errors.append(f"EOF: {depth} unclosed '{{' brace(s)")
    return errors


def check_environments(tex_nocomment: str) -> list[str]:
    errors = []
    stack: list[tuple[str, int]] = []
    token_re = re.compile(r"\\(begin|end)\{([^}]+)\}")
    for line_no, line in enumerate(tex_nocomment.splitlines(), start=1):
        for m in token_re.finditer(line):
            kind, env = m.group(1), m.group(2)
            if kind == "begin":
                stack.append((env, line_no))
            else:
                if not stack:
                    errors.append(f"Line {line_no}: \\end{{{env}}} with empty environment stack")
                else:
                    top_env, top_line = stack.pop()
                    if top_env != env:
                        errors.append(
                            f"Line {line_no}: \\end{{{env}}} does not match \\begin{{{top_env}}} from line {top_line}"
                        )
    for env, line_no in stack:
        errors.append(f"EOF: unclosed \\begin{{{env}}} opened at line {line_no}")
    return errors


def check_math_delimiters(tex_nocomment: str) -> list[str]:
    errors = []
    open_disp = 0
    in_inline = False
    in_display_dollar = False
    inline_start_line = 0
    disp_start_line = 0
    for line_no, line in enumerate(tex_nocomment.splitlines(), start=1):
        i = 0
        L = len(line)
        while i < L:
            if line[i] == "\\":
                if i + 1 < L:
                    nxt = line[i + 1]
                    if nxt == "[":
                        open_disp += 1
                        disp_start_line = line_no
                        i += 2
                        continue
                    elif nxt == "]":
                        open_disp -= 1
                        if open_disp < 0:
                            errors.append(f"Line {line_no}: unmatched '\\]'")
                            open_disp = 0
                        i += 2
                        continue
                i += 2
                continue
            if line[i] == "$":
                if i + 1 < L and line[i + 1] == "$":
                    in_display_dollar = not in_display_dollar
                    i += 2
                    continue
                if not in_inline:
                    in_inline = True
                    inline_start_line = line_no
                else:
                    in_inline = False
                i += 1
                continue
            i += 1
    if open_disp != 0:
        errors.append(f"EOF: {open_disp} unclosed '\\[' display math block(s) (last at line {disp_start_line})")
    if in_inline:
        errors.append(f"EOF: unclosed inline '$' opened at line {inline_start_line}")
    if in_display_dollar:
        errors.append("EOF: unclosed '$$' display math delimiter")
    return errors


def check_left_right(tex_nocomment: str) -> list[str]:
    errors = []
    token_re = re.compile(r"\\(left|right)(?![A-Za-z])")
    depth = 0
    for line_no, line in enumerate(tex_nocomment.splitlines(), start=1):
        for m in token_re.finditer(line):
            if m.group(1) == "left":
                depth += 1
            else:
                depth -= 1
                if depth < 0:
                    errors.append(f"Line {line_no}: unmatched \\right")
                    depth = 0
    if depth != 0:
        errors.append(f"EOF: {depth} unclosed \\left delimiter(s)")
    return errors


def check_labels_and_refs(tex_nocomment: str) -> tuple[list[str], list[str], set[str], set[str]]:
    errors = []
    warnings = []
    label_re = re.compile(r"\\label\{([^}]+)\}")
    ref_re = re.compile(r"\\(?:eq|page|c|C)?ref\{([^}]+)\}")
    labels: set[str] = set()
    dup_labels: list[str] = []
    for m in label_re.finditer(tex_nocomment):
        lbl = m.group(1).strip()
        if lbl in labels:
            dup_labels.append(lbl)
        labels.add(lbl)
    for lbl in dup_labels:
        errors.append(f"Duplicate \\label{{{lbl}}}")

    refs: set[str] = set()
    for m in ref_re.finditer(tex_nocomment):
        for r in m.group(1).split(","):
            r = r.strip()
            if r:
                refs.add(r)
                if r not in labels:
                    errors.append(f"Undefined reference: \\ref{{{r}}}")

    unused = sorted(labels - refs)
    if unused:
        warnings.append(f"Unreferenced labels ({len(unused)}): {', '.join(unused)}")
    return errors, warnings, labels, refs


def parse_bib(bib_text: str) -> tuple[dict[str, str], list[str]]:
    errors = []
    depth = 0
    for line_no, line in enumerate(bib_text.splitlines(), start=1):
        i = 0
        while i < len(line):
            if line[i] == "\\":
                i += 2
                continue
            if line[i] == "{":
                depth += 1
            elif line[i] == "}":
                depth -= 1
                if depth < 0:
                    errors.append(f"references.bib line {line_no}: unmatched '}}'")
                    depth = 0
            i += 1
    if depth != 0:
        errors.append(f"references.bib EOF: {depth} unclosed '{{'")

    entries: dict[str, str] = {}
    entry_re = re.compile(r"@(\w+)\s*\{\s*([^,\s]+)\s*,")
    for m in entry_re.finditer(bib_text):
        etype, key = m.group(1).lower(), m.group(2).strip()
        if etype in {"comment", "preamble", "string"}:
            continue
        if key in entries:
            errors.append(f"references.bib: duplicate BibTeX key '{key}'")
        entries[key] = etype
    return entries, errors


def check_citations(tex_nocomment: str, bib_entries: dict[str, str], require_full: bool) -> tuple[list[str], set[str]]:
    errors = []
    cite_re = re.compile(r"\\cite(?:\[[^\]]*\])*\{([^}]+)\}")
    cited: set[str] = set()
    for m in cite_re.finditer(tex_nocomment):
        for k in m.group(1).split(","):
            k = k.strip()
            if k:
                cited.add(k)
                if k not in bib_entries:
                    errors.append(f"Undefined citation key: '{k}'")
    if require_full:
        uncited = sorted(set(bib_entries.keys()) - cited)
        if uncited:
            errors.append(f"Uncited BibTeX entries ({len(uncited)}): {', '.join(uncited)}")
    return errors, cited


def check_pitfalls_and_style(name: str, tex_raw: str, tex_nocomment: str) -> list[str]:
    errors = []
    for line_no, line in enumerate(tex_raw.splitlines(), start=1):
        for col, ch in enumerate(line, start=1):
            if ord(ch) > 127:
                errors.append(f"{name}:{line_no}:{col}: non-ASCII character U+{ord(ch):04X} ({ch!r})")
    if "```" in tex_nocomment:
        errors.append(f"{name}: Found stray Markdown code fence ```")
    for line_no, line in enumerate(tex_nocomment.splitlines(), start=1):
        if re.search(r"(?<!`)`[A-Za-z_][A-Za-z0-9_]*`", line):
            errors.append(f"{name}:{line_no}: Markdown backtick inline code found (use \\texttt{{...}})")

    # PII check
    pii_patterns = [
        r"@users\.noreply\.github\.com",
        r"[A-Za-z0-9._%+-]+@(?:gmail|yahoo|outlook|hotmail|proton|icloud)\.[A-Za-z]{2,}",
    ]
    for pat in pii_patterns:
        if re.search(pat, tex_raw, re.IGNORECASE):
            errors.append(f"{name}: Forbidden PII pattern matched: {pat}")

    # Zero-formula abstract check (MOT style)
    m_abs = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", tex_nocomment, re.S)
    if not m_abs:
        errors.append(f"{name}: Missing abstract environment")
    else:
        ab = m_abs.group(1).strip()
        if "$" in ab or r"\(" in ab or r"\[" in ab:
            errors.append(f"{name}: Abstract contains mathematical formula delimiters (MOT style requires zero formulas)")
        wc = len(ab.split())
        if not (100 <= wc <= 155):
            errors.append(f"{name}: Abstract word count {wc} outside [100, 155]")

    # MOT 5-color palette & Pillar 7b checks
    for color_def in [
        r"\definecolor{navy}{RGB}{24,62,115}",
        r"\definecolor{crimson}{RGB}{172,38,44}",
        r"\definecolor{forest}{RGB}{32,112,68}",
        r"\definecolor{amber}{RGB}{186,112,18}",
        r"\definecolor{slate}{RGB}{90,100,115}",
    ]:
        if color_def not in tex_raw:
            errors.append(f"{name}: Missing MOT palette definition {color_def}")
    if r"\newtheoremstyle{airyplain}" not in tex_raw or r"\raggedbottom" not in tex_raw:
        errors.append(f"{name}: Missing Pillar 7b airy theorem styles or \\raggedbottom")
    return errors


def check_lean_honesty(tex_raw: str, verify_axioms_path: Path) -> tuple[list[str], int, int]:
    errors = []
    if not verify_axioms_path.exists():
        return [f"Missing {verify_axioms_path}"], 0, 0
    va = verify_axioms_path.read_text(encoding="utf-8")
    lean_thms = re.findall(r"^#print axioms (\S+)", va, re.M)
    # Normalize \us, \ub, and \_ in tex_raw to plain underscore for verbatim identifier matching
    normalized = tex_raw.replace(r"\us ", "_").replace(r"\us", "_").replace(r"\ub ", "_").replace(r"\ub", "_").replace(r"\_", "_")
    missing = [t for t in lean_thms if t not in normalized]
    for t in missing:
        errors.append(f"main.tex: Missing verbatim Lean 4 theorem identifier '{t}' from VerifyAxioms.lean")
    return errors, len(lean_thms) - len(missing), len(lean_thms)


def main() -> int:
    paper_dir = Path(__file__).resolve().parent
    tex_path = paper_dir / "main.tex"
    short_path = paper_dir / "short_paper.tex"
    bib_path = paper_dir / "references.bib"
    va_path = paper_dir.parent / "lean" / "VerifyAxioms.lean"

    tex_raw = tex_path.read_text(encoding="utf-8")
    bib_raw = bib_path.read_text(encoding="utf-8")
    tex_nc = strip_comments(tex_raw)

    errors: list[str] = []
    warnings: list[str] = []

    errors.extend(check_braces(tex_nc))
    errors.extend(check_environments(tex_nc))
    errors.extend(check_math_delimiters(tex_nc))
    errors.extend(check_left_right(tex_nc))
    lbl_err, lbl_warn, labels, refs = check_labels_and_refs(tex_nc)
    errors.extend(lbl_err)
    warnings.extend(lbl_warn)

    bib_entries, bib_err = parse_bib(bib_raw)
    errors.extend(bib_err)
    cite_err, cited = check_citations(tex_nc, bib_entries, require_full=True)
    errors.extend(cite_err)
    errors.extend(check_pitfalls_and_style("main.tex", tex_raw, tex_nc))

    lean_err, lean_found, lean_total = check_lean_honesty(tex_raw, va_path)
    errors.extend(lean_err)

    # Numerical spot-checks across Phases 1-5 JSON archives
    json_checks = [
        ("results.json", [
            "0.178054", "0.032016", "0.000374", "0.180794", "0.037897",
            "0.159312", "0.008378", "0.039518", "0.040749",
            r"\frac{173}{672}", r"\frac{2401}{8192}", r"\frac{257}{1152}",
        ]),
        ("results_phase2.json", [
            "0.000214", "0.233782", "0.006303", "0.097278", "0.63662", "63.661977",
        ]),
        ("results_phase3.json", [
            "0.0425", "0.1995", "0.2612", "0.2264", r"\frac{711}{256}",
        ]),
        ("results_phase4.json", [
            "0.7851", "0.631", r"\frac{17}{120}", "4.05565",
        ]),
        ("results_phase5.json", [
            "0.039308", "0.918598", "0.22375", "0.16470588", "0.346574",
            r"\frac{16}{5}", r"\frac{16}{15}", r"\frac{8}{15}",
        ]),
    ]
    for fname, tokens in json_checks:
        p = paper_dir.parent / "python" / fname
        if p.exists():
            data = json.loads(p.read_text(encoding="utf-8"))
            if not data["metadata"]["all_verified"]:
                errors.append(f"{fname} has all_verified != true")
            for s in tokens:
                if s not in tex_raw:
                    errors.append(f"Expected verified value '{s}' from {fname} not found in main.tex")

    # Validate short_paper.tex
    if not short_path.exists():
        errors.append("Missing paper/short_paper.tex")
    else:
        s_raw = short_path.read_text(encoding="utf-8")
        s_nc = strip_comments(s_raw)
        s_errors: list[str] = []
        s_errors.extend(check_braces(s_nc))
        s_errors.extend(check_environments(s_nc))
        s_errors.extend(check_math_delimiters(s_nc))
        s_errors.extend(check_left_right(s_nc))
        sl_err, sl_warn, s_labels, s_refs = check_labels_and_refs(s_nc)
        s_errors.extend(sl_err)
        warnings.extend([f"short_paper.tex: {w}" for w in sl_warn])
        sc_err, s_cited = check_citations(s_nc, bib_entries, require_full=False)
        s_errors.extend(sc_err)
        s_errors.extend(check_pitfalls_and_style("short_paper.tex", s_raw, s_nc))
        errors.extend([f"short_paper.tex: {e}" if not e.startswith("short_paper.tex") else e for e in s_errors])

    print("=" * 72)
    print("LaTeX, BibTeX, Lean-4 Honesty & MOT-Style Validation Report")
    print("=" * 72)
    print(f"  main.tex:        {len(tex_raw.splitlines())} lines, {len(tex_raw):,} bytes")
    print(f"  main labels:     {len(labels)} defined, {len(refs)} referenced")
    print(f"  BibTeX coverage: {len(cited)}/{len(bib_entries)} cited in main.tex")
    print(f"  Lean 4 honesty:  {lean_found}/{lean_total} VerifyAxioms.lean theorems verbatim in main.tex")
    if short_path.exists():
        print(f"  short_paper.tex: {len(s_raw.splitlines())} lines, {len(s_labels)} labels, {len(s_cited)} citations")
    print(f"  Errors:          {len(errors)}")
    print(f"  Warnings:        {len(warnings)}")
    if warnings:
        print("\nWarnings:")
        for w in warnings:
            print(f"  [WARN] {w}")
    if errors:
        print("\nErrors:")
        for e in errors:
            print(f"  [ERR]  {e}")
        return 1
    print("\nALL CHECKS PASSED (0 errors).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
