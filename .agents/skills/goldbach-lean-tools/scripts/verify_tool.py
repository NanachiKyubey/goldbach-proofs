#!/usr/bin/env python3
"""Verify a Goldbach tool module before it is committed or pushed.

    python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py \
        Conjectures.Goldbach.MinorBilinearSupport --smoke

Steps
  1. static guard (same rules as tools/goldbach.py) and community dependency closure
  2. `lake build <module>` under the pinned toolchain
  3. `#print axioms <module>` must only mention propext, Classical.choice, Quot.sound
  4. optional `--smoke`: a file whose only content is `import <module>` plus `#check` must compile

Exit code is non-zero when any step fails.
"""

from __future__ import annotations

import argparse
import contextlib
import os
import pathlib
import re
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
LEAN = ROOT / "lean"
MAX_COMMUNITY_DEPS = 16
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_RE = re.compile(r"depends on axioms: \[(.*?)\]")


@contextlib.contextmanager
def probe_dir():
    """A scratch directory inside the workspace (system temp may be read-only in sandboxes).

    The directory is unique per process so that several agents can verify concurrently.
    """
    path = ROOT / "scratch" / f"verify-tool-{os.getpid()}"
    path.mkdir(parents=True, exist_ok=True)
    try:
        yield path
    finally:
        shutil.rmtree(path, ignore_errors=True)


def child_env() -> dict:
    """Environment for lake/git: drop the broken GIT_CONFIG_* injection."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_CONFIG_")}
    return env


def run(cmd, cwd, timeout=3600):
    """Run a command, capturing output when the platform allows it."""
    try:
        proc = subprocess.run(
            cmd, cwd=str(cwd), env=child_env(), timeout=timeout,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            encoding="utf-8", errors="replace",
        )
        return proc.returncode, proc.stdout or ""
    except (OSError, PermissionError):
        # Sandboxes without named pipes cannot capture a child's output.
        proc = subprocess.run(cmd, cwd=str(cwd), env=child_env(), timeout=timeout)
        return proc.returncode, ""


def module_path(mod: str) -> pathlib.Path:
    return LEAN / pathlib.Path(*mod.split(".")).with_suffix(".lean")


def imports_of(path: pathlib.Path) -> list[str]:
    sys.path.insert(0, str(ROOT / "tools"))
    import goldbach  # noqa: E402

    mods = []
    for line in path.read_text(encoding="utf-8").split("\n"):
        line = line.rstrip("\r")
        if line.strip() == "":
            continue
        match = goldbach._GUARD_IMPORT_LINE.match(line)
        if not match:
            break
        mods.append(match.group(1))
    return mods


def closure(mod: str, seen: set) -> None:
    if mod in seen:
        return
    seen.add(mod)
    path = module_path(mod)
    if not path.is_file():
        return
    for dep in imports_of(path):
        if dep.startswith("Conjectures."):
            closure(dep, seen)


def check_guard(mod: str) -> bool:
    sys.path.insert(0, str(ROOT / "tools"))
    import goldbach  # noqa: E402

    path = module_path(mod)
    if not path.is_file():
        print(f"FAIL guard: {path} does not exist")
        return False
    try:
        goldbach.local_check_proof(path.read_bytes(), {"imports": [], "module": mod}, ROOT)
    except SystemExit as exc:
        print(f"FAIL guard: {exc}")
        return False
    seen: set = set()
    for dep in imports_of(path):
        if dep.startswith("Conjectures."):
            closure(dep, seen)
    ok = len(seen) <= MAX_COMMUNITY_DEPS
    print(f"{'PASS' if ok else 'FAIL'} guard: {len(path.read_bytes())} bytes, "
          f"community deps {len(seen)} (limit {MAX_COMMUNITY_DEPS})")
    for dep in sorted(seen):
        print(f"       {dep}")
    return ok


def check_build(mod: str) -> bool:
    code, out = run(["lake", "build", mod], LEAN)
    if code != 0:
        print("FAIL build")
        print(out[-4000:])
        return False
    print("PASS build")
    return True


def check_axioms(mod: str) -> bool:
    with probe_dir() as tmp:
        probe = tmp / "Axioms.lean"
        probe.write_text(f"import {mod}\n#print axioms {mod}\n", encoding="utf-8")
        code, out = run(["lake", "env", "lean", str(probe)], LEAN)
    if code != 0:
        print("FAIL axioms: probe did not compile")
        print(out[-4000:])
        return False
    match = AXIOM_RE.search(out)
    if not match:
        print("FAIL axioms: no `#print axioms` output found")
        return False
    used = {a.strip() for a in match.group(1).split(",") if a.strip()}
    extra = used - ALLOWED_AXIOMS
    if extra:
        print(f"FAIL axioms: unexpected {sorted(extra)}")
        return False
    print(f"PASS axioms: {sorted(used)}")
    return True


def check_smoke(mod: str) -> bool:
    with probe_dir() as tmp:
        probe = tmp / "Smoke.lean"
        probe.write_text(f"import {mod}\n#check @{mod}\n", encoding="utf-8")
        code, out = run(["lake", "env", "lean", str(probe)], LEAN)
    if code != 0:
        print("FAIL smoke: a file importing the module does not compile")
        print(out[-4000:])
        return False
    print("PASS smoke: import + #check compile")
    return True


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("module", help="e.g. Conjectures.Goldbach.MinorBilinearSupport")
    parser.add_argument("--smoke", action="store_true", help="also compile a file that imports the module")
    parser.add_argument("--skip-build", action="store_true", help="skip `lake build` (module already built)")
    args = parser.parse_args()

    steps = [lambda: check_guard(args.module)]
    if not args.skip_build:
        steps.append(lambda: check_build(args.module))
    steps.append(lambda: check_axioms(args.module))
    if args.smoke:
        steps.append(lambda: check_smoke(args.module))

    results = [step() for step in steps]
    print("ALL CHECKS PASSED" if all(results) else "SOME CHECKS FAILED")
    return 0 if all(results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
