#!/usr/bin/env python3
"""
Sealed Archive Master Audit Runner for Folder 06:
  `06_Integer_Binary_Goldbach_Post_ERH_Three_Directions`

Audits all 63 sequential modules (`06` through `06ZZK`):
  1. Verifies exact 1-to-1 structural completeness: 63 monographs, 63 Python verification suites,
     and 63 pure-Init Lean 4 mechanical formalizations.
  2. Audits all 63 Lean 4 files (comment-stripped) for ZERO `Mathlib`, ZERO `sorry`, ZERO `admit`,
     and ZERO custom `axiom`, and optionally compiles every `.lean` file under `lean -DwarningAsError=true`.
  3. Executes all 63 pure-stdlib Python verification scripts and verifies `exit_code == 0` on 63/63 suites.
  4. Removes any transient `__pycache__` directory upon completion so the sealed archive stays clean.
"""

import glob
import os
import re
import shutil
import subprocess
import sys
import time


def mod_key(filename):
    m = re.search(r"(?:MON|p|Project)(06[A-Za-z]*)", filename)
    s = m.group(1).upper() if m else filename
    suffix = s[2:]
    return (len(suffix), suffix)


def strip_lean_comments(src):
    no_block = re.sub(r"/-[\s\S]*?-/", "", src)
    no_line = re.sub(r"--.*$", "", no_block, flags=re.MULTILINE)
    return no_line


def find_lean_exe():
    lean_in_path = shutil.which("lean")
    if lean_in_path:
        return lean_in_path
    home_lean = os.path.join(os.path.expanduser("~"), ".elan", "bin", "lean.exe")
    if os.path.isfile(home_lean):
        return home_lean
    return None


def main():
    t0 = time.time()
    base_dir = os.path.dirname(os.path.abspath(__file__))
    mon_dir = os.path.join(base_dir, "theory_monographs")
    py_dir = os.path.join(base_dir, "verification")
    lean_dir = os.path.join(base_dir, "lean_proofs")

    mons = sorted(glob.glob(os.path.join(mon_dir, "*.md")), key=lambda p: mod_key(os.path.basename(p)))
    pys = sorted(glob.glob(os.path.join(py_dir, "*.py")), key=lambda p: mod_key(os.path.basename(p)))
    leans = sorted(glob.glob(os.path.join(lean_dir, "*.lean")), key=lambda p: mod_key(os.path.basename(p)))

    print("=" * 104)
    print("FOLDER 06 SEALED ARCHIVE AUDIT: 63-MODULE PYTHON + PURE-INIT LEAN 4 VERIFICATION")
    print("=" * 104)
    print(f"[1/4] Module inventory: monographs={len(mons)}, python_suites={len(pys)}, lean_proofs={len(leans)}")
    if not (len(mons) == 63 and len(pys) == 63 and len(leans) == 63):
        print("ERROR: Expected exactly 63 modules in each subdirectory!")
        raise SystemExit(1)

    # [2/4] Comment-stripped Lean hygiene check:
    bad_lean = []
    for lf in leans:
        with open(lf, "r", encoding="utf-8") as f:
            cleaned = strip_lean_comments(f.read())
        if re.search(r"\b(Mathlib|sorry|admit|axiom)\b", cleaned):
            bad_lean.append(os.path.basename(lf))
    print(f"[2/4] Pure-Init Lean hygiene check: bad_lean_files={len(bad_lean)}/63")
    if bad_lean:
        print("ERROR: Forbidden tokens found in:", bad_lean)
        raise SystemExit(1)

    # [3/4] Execute all 63 Python verification scripts:
    py_failures = []
    t_py0 = time.time()
    for idx, pf in enumerate(pys, 1):
        res = subprocess.run(
            [sys.executable, pf],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        if res.returncode != 0:
            py_failures.append((idx, os.path.basename(pf), res.returncode))
    print(
        f"[3/4] Executed 63/63 Python verification suites in {time.time() - t_py0:.2f}s: "
        f"passed={63 - len(py_failures)}/63, failed={len(py_failures)}"
    )
    if py_failures:
        for item in py_failures:
            print("  PYTHON_FAIL:", item)
        raise SystemExit(1)

    # [4/4] Compile all 63 Lean 4 files under `lean -DwarningAsError=true`:
    lean_exe = find_lean_exe()
    if not lean_exe:
        print("ERROR: Lean 4 executable not found!")
        raise SystemExit(1)

    lean_failures = []
    t_l0 = time.time()
    for idx, lf in enumerate(leans, 1):
        res = subprocess.run(
            [lean_exe, "-DwarningAsError=true", lf],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        if res.returncode != 0:
            lean_failures.append((idx, os.path.basename(lf), res.stdout.strip()))
    print(
        f"[4/4] Compiled 63/63 Pure-Init Lean 4 proofs (`-DwarningAsError=true`) in {time.time() - t_l0:.2f}s: "
        f"passed={63 - len(lean_failures)}/63, failed={len(lean_failures)}"
    )
    if lean_failures:
        for item in lean_failures:
            print("  LEAN_FAIL:", item)
        raise SystemExit(1)

    pycache_dir = os.path.join(py_dir, "__pycache__")
    if os.path.isdir(pycache_dir):
        shutil.rmtree(pycache_dir)

    print("=" * 104)
    print(f"FOLDER 06 ARCHIVE SEAL CERTIFIED: 63/63 PYTHON + 63/63 LEAN 4 PASSED (total={time.time() - t0:.2f}s)")
    print("=" * 104)


if __name__ == "__main__":
    main()
