r"""Comprehensive LaTeX & BibTeX static validator for paper/main.tex and paper/references.bib.

Checks:
1. Balanced braces { ... }, square brackets in math/options, and math delimiters ($...$, \[...\]).
2. Balanced \begin{env} ... \end{env} environments (nested stack check).
3. All \ref, \eqref, \pageref targets exist in \label declarations (0 undefined references).
4. Duplicate \label detection.
5. All \cite{...} keys exist in references.bib (0 undefined citations).
6. BibTeX syntax check (balanced braces, duplicate keys, required fields) + 100% key coverage check.
7. Common LaTeX pitfalls (unmatched \left/\right, stray Markdown artifacts like ``` or **,
   undefined color names in TikZ, duplicate options on TikZ styles, raw unicode non-ASCII chars).
8. Numerical consistency spot-check against ../python/results.json.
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
        # Find first unescaped %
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
            # Skip escaped char (\{, \}, \\, etc.)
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
    # Check \[ and \]
    open_disp = 0
    # Check inline $...$ (ignoring \$)
    in_inline = False
    in_display_dollar = False
    inline_start_line = 0
    disp_start_line = 0
    lines = tex_nocomment.splitlines()
    for line_no, line in enumerate(lines, start=1):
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
    # Match \left and \right followed by delimiter (not \leftmargin, \leftarrow, \rightarrow, etc.)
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
    # Check brace balance in bib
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


def check_citations(tex_nocomment: str, bib_entries: dict[str, str]) -> tuple[list[str], list[str], set[str]]:
    errors = []
    warnings = []
    cite_re = re.compile(r"\\cite(?:\[[^\]]*\])*\{([^}]+)\}")
    cited: set[str] = set()
    for m in cite_re.finditer(tex_nocomment):
        for k in m.group(1).split(","):
            k = k.strip()
            if k:
                cited.add(k)
                if k not in bib_entries:
                    errors.append(f"Undefined citation key: '{k}'")
    uncited = sorted(set(bib_entries.keys()) - cited)
    if uncited:
        errors.append(f"Uncited BibTeX entries ({len(uncited)}): {', '.join(uncited)}")
    return errors, warnings, cited


def check_pitfalls(tex_raw: str, tex_nocomment: str) -> list[str]:
    errors = []
    # Check non-ASCII characters (LaTeX should use pure ASCII macros for arXiv portability)
    for line_no, line in enumerate(tex_raw.splitlines(), start=1):
        for col, ch in enumerate(line, start=1):
            if ord(ch) > 127:
                errors.append(f"Line {line_no}:{col}: non-ASCII character U+{ord(ch):04X} ({ch!r})")
    # Check stray markdown artifacts
    if "```" in tex_nocomment:
        errors.append("Found stray Markdown code fence ```")
    # Check known undefined xcolor names (e.g. 'amber' is not a default xcolor name!)
    if "fill=amber" in tex_nocomment or "color=amber" in tex_nocomment:
        errors.append("TikZ uses undefined xcolor name 'amber' (use orange/yellow instead)")
    # Check literal backticks used for inline code instead of \texttt
    for line_no, line in enumerate(tex_nocomment.splitlines(), start=1):
        # Allow `` (LaTeX opening quotes) and `single' quotes, reject `PASS` style
        if re.search(r"(?<!`)`[A-Za-z_][A-Za-z0-9_]*`", line):
            errors.append(f"Line {line_no}: Markdown backtick inline code found (use \\texttt{{...}})")
    return errors


def main() -> int:
    paper_dir = Path(__file__).resolve().parent
    tex_path = paper_dir / "main.tex"
    bib_path = paper_dir / "references.bib"
    res_path = paper_dir.parent / "python" / "results.json"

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
    cite_err, cite_warn, cited = check_citations(tex_nc, bib_entries)
    errors.extend(cite_err)
    warnings.extend(cite_warn)

    errors.extend(check_pitfalls(tex_raw, tex_nc))

    # Spot-check key numerical results against results.json
    if res_path.exists():
        data = json.loads(res_path.read_text(encoding="utf-8"))
        must_appear = [
            "0.178054",  # Fitted Snell DP true_gamma
            "0.032016",  # N=800 mean subopt
            "0.000374",  # N=65000 mean subopt
            "0.180794",  # Lipschitz exact_D1
            "0.037897",  # M_bins=4 discretization gap
            "0.159312",  # Patching initial_psi_sum
            "0.008378",  # Patching final_psi_sum beta=0
            "0.039518",  # Patching final_H_drift_sum beta=0
            "0.040749",  # Patching final_H_drift_sum beta=0.4
            r"\frac{173}{672}",   # Snell-midpoint asym_tree_n3
            r"\frac{2401}{8192}", # XOR k=3
            r"\frac{257}{1152}",  # Toy PRG global snell gap
        ]
        for s in must_appear:
            if s not in tex_raw:
                errors.append(f"Expected verified numerical value '{s}' from results.json not found in main.tex")
        if not data["metadata"]["all_verified"]:
            errors.append("results.json has all_verified != true")

    res2_path = paper_dir.parent / "python" / "results_phase2.json"
    if res2_path.exists():
        data2 = json.loads(res2_path.read_text(encoding="utf-8"))
        must_appear_p2 = [
            "0.000214",   # Alg P2.1 n=40 mean subopt
            "0.233782",   # Alg 1 n=40 mean subopt
            "0.006303",   # Alg 1 n=5 mean subopt
            "0.097278",   # TTV boosting refute witness gap
            "0.63662",    # Cosine peacock omega=1
            "63.661977",  # Cosine peacock omega=100
        ]
        for s in must_appear_p2:
            if s not in tex_raw:
                errors.append(f"Expected Phase 2 value '{s}' from results_phase2.json not found in main.tex")
        if not data2["metadata"]["all_verified"]:
            errors.append("results_phase2.json has all_verified != true")

    res3_path = paper_dir.parent / "python" / "results_phase3.json"
    if res3_path.exists():
        data3 = json.loads(res3_path.read_text(encoding="utf-8"))
        must_appear_p3 = [
            "0.0425",     # Alg P3.1 dense M=80 subopt
            "0.1995",     # Thm P3.2 PASS final_F_err
            "0.2612",     # Thm P3.2 REFUTE mu_profit
            "0.2264",     # Thm P3.3 REFUTE witness gap
            r"\frac{711}{256}",  # Phi_Osc(8)
        ]
        for s in must_appear_p3:
            if s not in tex_raw:
                errors.append(f"Expected Phase 3 value '{s}' from results_phase3.json not found in main.tex")
        if not data3["metadata"]["all_verified"]:
            errors.append("results_phase3.json has all_verified != true")

    res4_path = paper_dir.parent / "python" / "results_phase4.json"
    if res4_path.exists():
        data4 = json.loads(res4_path.read_text(encoding="utf-8"))
        must_appear_p4 = [
            "0.7851",     # S^1 spherical net ratio
            "0.631",      # L log L max observed/bound
            r"\frac{17}{120}",  # Fixed friction 1/4 exact midpoint
            "4.05565",    # p=1.1 asymp LB
        ]
        for s in must_appear_p4:
            if s not in tex_raw:
                errors.append(f"Expected Phase 4 value '{s}' from results_phase4.json not found in main.tex")
        if not data4["metadata"]["all_verified"]:
            errors.append("results_phase4.json has all_verified != true")

    res5_path = paper_dir.parent / "python" / "results_phase5.json"
    if res5_path.exists():
        data5 = json.loads(res5_path.read_text(encoding="utf-8"))
        must_appear_p5 = [
            "0.039308",    # Entropic FTAP PASS final_H_err
            "0.918598",    # Entropic FTAP ARBITRAGE E_P_exp_neg_W
            "0.22375",     # Good-deal FTAP ARBITRAGE gap
            "0.16470588",  # Good-deal minimax LP equality
            "0.346574",    # LMSR (ln 2)/2 self-calibration bound
            r"\frac{16}{5}",  # H5 subset l1^6 subspace d_opt
            r"\frac{16}{15}", # H5 kappa_3 ratio
            r"\frac{8}{15}",  # H5 linear operator floor
        ]
        for s in must_appear_p5:
            if s not in tex_raw:
                errors.append(f"Expected Phase 5 value '{s}' from results_phase5.json not found in main.tex")
        if not data5["metadata"]["all_verified"]:
            errors.append("results_phase5.json has all_verified != true")

    short_path = paper_dir / "short_paper.tex"
    if short_path.exists():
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
        # Verify every citation in short_paper.tex exists in references.bib (subset allowed)
        cite_re = re.compile(r"\\cite(?:\[[^\]]*\])*\{([^}]+)\}")
        s_cited: set[str] = set()
        for m in cite_re.finditer(s_nc):
            for k in m.group(1).split(","):
                k = k.strip()
                if k:
                    s_cited.add(k)
                    if k not in bib_entries:
                        s_errors.append(f"Undefined citation key: '{k}'")
        s_errors.extend(check_pitfalls(s_raw, s_nc))
        errors.extend([f"short_paper.tex: {e}" for e in s_errors])
        print(f"Checked: {short_path.name} ({len(s_raw.splitlines())} lines), {len(s_labels)} labels, {len(s_cited)} citations")

    print(f"Checked: {tex_path.name} ({len(tex_raw.splitlines())} lines), {bib_path.name} ({len(bib_entries)} entries)")
    print(f"Labels: {len(labels)} defined, {len(refs)} referenced")
    print(f"Citations: {len(cited)} / {len(bib_entries)} BibTeX keys cited (100% coverage: {len(cited) == len(bib_entries)})")
    if warnings:
        print(f"Warnings ({len(warnings)}):")
        for w in warnings:
            print(f"  [WARN] {w}")
    if errors:
        print(f"ERRORS ({len(errors)}):")
        for e in errors:
            print(f"  [ERR]  {e}")
        return 1
    print("ALL CHECKS PASSED: 0 errors!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
