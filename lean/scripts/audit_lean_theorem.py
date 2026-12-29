#!/usr/bin/env python3
"""
Portable Automated Lean 4 Theorem Auditor
Checks for one or all modules in this Lean 4 workspace:
  1. Source hygiene (no sorry / admit / axiom / unsafe / implemented_by / native_decide / sorryAx)
  2. Clean `lake build <Module>` with exit code 0 and no `uses 'sorry'` warnings
  3. Kernel axiom check via `#print axioms` for every public theorem and lemma
     (only standard Lean 4 foundations propext, Classical.choice, Quot.sound allowed)

Usage:
  python scripts/audit_lean_theorem.py --all
  python scripts/audit_lean_theorem.py TheoremataNoctis.T01_AlgebraCore
"""
import argparse
import re
import shutil
import subprocess
import sys
from pathlib import Path

WORKSPACE = Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

ALL_MODULES = [
    "TheoremataNoctis.T01_AlgebraCore",
    "TheoremataNoctis.T01_TwoThresholdSSB",
    "TheoremataNoctis.T01_CompleteExt",
    "TheoremataNoctis.T01_Closure",
    "TheoremataNoctis.T01_GlobalLowWeight",
    "TheoremataNoctis.T02_MetricCollapse",
    "TheoremataNoctis.T02_ChebyshevCascade",
    "TheoremataNoctis.T02_CoexistenceAndEven",
    "TheoremataNoctis.T02_CircleBorelRigidity",
    "TheoremataNoctis.T02_SphereGreatCircle",
    "TheoremataNoctis.T02_EvenCircleUnification",
]


def strip_lean_comments(src: str) -> str:
    """Remove nested /- ... -/ block comments and -- line comments."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def static_hygiene_check(lean_file: Path):
    raw = lean_file.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)
    banned = {
        "sorry": r"\bsorry\b",
        "admit": r"\badmit\b",
        "axiom": r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b",
        "unsafe": r"\bunsafe\b",
        "implemented_by": r"\bimplemented_by\b",
        "native_decide": r"\bnative_decide\b",
        "sorryAx": r"\bsorryAx\b",
    }
    violations = [name for name, pat in banned.items() if re.search(pat, code)]

    decls = []
    ns_stack = []
    for line in code.splitlines():
        m_ns = re.match(r"^\s*namespace\s+([^\s]+)", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^\s*end\s+([^\s]+)", line)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        m_thm = re.match(
            r"^\s*(?:@\[.*?\]\s*)*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([^\s:(\[{]+)",
            line,
        )
        if m_thm and not re.match(r"^\s*(?:@\[.*?\]\s*)*private\s+", line):
            name = m_thm.group(1)
            full = ".".join(ns_stack + [name]) if ns_stack else name
            decls.append(full)
    return violations, decls


def audit_module(module: str, lake_exe: str, explicit_theorems=None) -> int:
    rel_path = Path(*module.split(".")).with_suffix(".lean")
    lean_file = WORKSPACE / rel_path

    print(f"\n=== Auditing {module} ===")
    print(f"File: {lean_file}")
    if not lean_file.exists():
        print(f"[FAIL] File not found: {lean_file}")
        sys.exit(1)

    violations, discovered = static_hygiene_check(lean_file)
    if violations:
        print(f"[FAIL] Static hygiene violations: {violations}")
        sys.exit(1)
    print("[PASS] Static hygiene: 0 sorry, 0 admit, 0 axiom, 0 unsafe, 0 native_decide.")

    targets = explicit_theorems if explicit_theorems else discovered
    if not targets:
        print("[FAIL] No public theorem/lemma declarations found.")
        sys.exit(1)
    print(f"Public theorems/lemmas ({len(targets)}): {targets}")

    build_proc = subprocess.run(
        [lake_exe, "build", module],
        cwd=str(WORKSPACE),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if build_proc.stdout.strip():
        print(build_proc.stdout.strip())
    if build_proc.stderr.strip():
        print(build_proc.stderr.strip())
    if build_proc.returncode != 0:
        print(f"[FAIL] lake build failed with exit code {build_proc.returncode}")
        sys.exit(1)
    if "uses 'sorry'" in (build_proc.stdout + "\n" + build_proc.stderr):
        print("[FAIL] lake build emitted a 'sorry' warning!")
        sys.exit(1)
    print("[PASS] lake build succeeded cleanly (exit 0).")

    stdin_code = f"import {module}\n" + "\n".join(f"#print axioms {t}" for t in targets) + "\n"
    ax_proc = subprocess.run(
        [lake_exe, "env", "lean", "--stdin"],
        input=stdin_code,
        cwd=str(WORKSPACE),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if ax_proc.returncode != 0:
        print("[FAIL] #print axioms check failed:")
        print(ax_proc.stdout)
        print(ax_proc.stderr)
        sys.exit(1)

    out = ax_proc.stdout.strip()
    all_ok = True
    for t in targets:
        m_none = re.search(rf"'{re.escape(t)}' does not depend on any axioms", out)
        m_some = re.search(rf"'{re.escape(t)}' depends on axioms:\s*\[([^\]]*)\]", out)
        if m_none:
            print(f"  [OK] {t}: 0 axioms (pure constructive)")
        elif m_some:
            axs = {x.strip() for x in m_some.group(1).split(",") if x.strip()}
            bad = axs - ALLOWED_AXIOMS
            if bad:
                print(f"  [FAIL] {t}: disallowed axioms: {sorted(bad)}")
                all_ok = False
            else:
                print(f"  [OK] {t}: {sorted(axs)}")
        else:
            print(f"  [FAIL] {t}: missing from #print axioms output!")
            all_ok = False

    if not all_ok:
        sys.exit(1)

    print(f"[PASS] {module}: {len(targets)}/{len(targets)} kernel-clean.")
    return len(targets)


def main():
    ap = argparse.ArgumentParser(description="Audit Lean 4 theorem modules for zero-sorry kernel soundness.")
    ap.add_argument("module", nargs="?", help="Single Lean module name, e.g. TheoremataNoctis.T01_AlgebraCore")
    ap.add_argument("--all", action="store_true", help="Audit all 11 T01 + T02 modules")
    ap.add_argument("--theorems", nargs="*", help="Explicit theorem names (single-module mode only)")
    args = ap.parse_args()

    lake_exe = shutil.which("lake")
    if not lake_exe:
        print("[FAIL] `lake` executable not found on PATH. Ensure elan/Lean 4 is installed and on PATH.")
        sys.exit(1)

    modules = ALL_MODULES if args.all else ([args.module] if args.module else None)
    if not modules:
        ap.error("Specify a module name or pass --all.")

    total = 0
    for mod in modules:
        total += audit_module(mod, lake_exe, args.theorems if not args.all else None)

    print("\n============================================================")
    print(f"[ALL AUDITS 100% PASS] {len(modules)} module(s), {total} public theorems/lemmas (0 sorry, standard axioms only)")
    print("============================================================")


if __name__ == "__main__":
    main()
