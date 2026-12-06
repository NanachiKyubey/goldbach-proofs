#!/usr/bin/env bash
# Dependency-order Lean 4 module builder for goldbach-frontier.
#
# Features:
#   - Compiles modules in topological dependency order without invoking `lake build`.
#   - Resumable: skips modules whose `.olean` is up to date wrt source and dependencies.
#   - Configurable parallel job limit (`-j/--jobs`, default 3); leaves LEAN_NUM_THREADS unchanged.
#   - Emits one log line per module with status, wall time, and peak RSS.
#   - Uses the in-repository GRHCompact, analysis library, and prebuilt Lake packages. Set
#     LEAN_PATH to override the default search in `.lake/packages/*/.lake/build/lib/lean`.
#   - Optional file-lock slots (`--wait-slot-lock PATH` / `--slot-lock-prefix PATH --slots N`) via flock.
#   - Optional memory guard (`--min-avail-gb N`): waits for N GiB of available memory before each launch.
#   - Optional memory budget (`--mem-budget-gb B`): limits concurrency by the modules' expected peak memory.
#   - Emits a final summary line with modules built, failures, wall time, and peak memory.
#
# Usage:
#   scripts/build.sh [options] [Module1 Module2 ...]
#
# Examples:
#   scripts/build.sh Goldbach.Challenge
#   scripts/build.sh -j 2 --out /path/to/out --exclude-data --all
#   LEAN_PATH="$PREBUILT_MATHLIB" scripts/build.sh -j 3 Goldbach.DoubleSieve6Compact225

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

exec python3 - "$REPO_ROOT" "$@" <<'PY'
import argparse
import collections
import fcntl
import json
import os
import pathlib
import re
import subprocess
import sys
import threading
import time

REPO_ROOT = pathlib.Path(sys.argv[1]).resolve()
ARGV = sys.argv[2:]
GRH_BUILD = REPO_ROOT / "../../.lake/build/lib/lean"
RIEMANN_BUILD = REPO_ROOT / "../leanprover-community/riemann-hypothesis-481/.lake/build/lib/lean"

IMPORT_RE = re.compile(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(\S+)")

# Source roots in priority order: (bucket, relative_src_dir, lean_args)
STD_OPTS = ["-DautoImplicit=false"]
# The two upstream packages under lean/vendor/pnt are written for Lean's default options.
DEFAULT_OPTS = []

SOURCE_BUCKETS = [
    ("goldbach", "lean", STD_OPTS),
    ("bridge", "lean/vendor/bridge", STD_OPTS),
    ("pnt", "lean/vendor/pnt", DEFAULT_OPTS),
    # Two earlier milestones with very large certificates; pass `--skip-buckets heavy` to leave them out.
    ("heavy", "lean/heavy", STD_OPTS),
]


def parse_imports(path: pathlib.Path):
    out = []
    with path.open("r", encoding="utf-8", errors="ignore") as fh:
        in_comment = 0
        for line in fh:
            s = line.strip()
            if in_comment:
                in_comment += s.count("/-") - s.count("-/")
                if in_comment < 0:
                    in_comment = 0
                continue
            if s.startswith("/-"):
                delta = s.count("/-") - s.count("-/")
                if delta > 0:
                    in_comment = delta
                    continue
                rest = s[s.rfind("-/") + 2 :].strip()
                if not rest:
                    continue
                line = rest
                s = rest
            if not s or s.startswith("--") or s == "module" or s.startswith("prelude"):
                continue
            m = IMPORT_RE.match(line)
            if m:
                out.append(m.group(1))
            else:
                break
    return out


def scan_repo():
    """Return {mod: (bucket, src_root_path, lean_file_path, lean_args)}."""
    mods = {}
    for bucket, rel_dir, opts in SOURCE_BUCKETS:
        root = REPO_ROOT / rel_dir
        if not root.exists():
            continue
        for d, ds, fs in os.walk(root):
            dp = pathlib.Path(d)
            if bucket == "goldbach":
                ds[:] = sorted(x for x in ds if x not in ("vendor", "heavy", ".lake", ".git"))
            else:
                ds[:] = sorted(x for x in ds if x not in (".lake", ".git"))
            for f in sorted(fs):
                if f.endswith(".lean"):
                    p = dp / f
                    mod = str(p.relative_to(root))[:-5].replace(os.sep, ".")
                    if mod not in mods:
                        mods[mod] = (bucket, root, p, opts)
    return mods


def discover_default_lean_path(lean_bin: str):
    parts = []
    lake_pkgs = REPO_ROOT / ".lake" / "packages"
    if lake_pkgs.is_dir():
        for pkg in sorted(lake_pkgs.iterdir()):
            lib = pkg / ".lake" / "build" / "lib" / "lean"
            if lib.is_dir():
                parts.append(str(lib))
    try:
        r = subprocess.run([lean_bin, "--print-libdir"], capture_output=True, text=True, check=True)
        libdir = r.stdout.strip()
        if libdir:
            parts.append(libdir)
    except Exception:
        pass
    return ":".join(parts)


def acquire_slot(prefix: str, nslots: int, stop_event: threading.Event):
    if not prefix or nslots <= 0:
        return None
    while not stop_event.is_set():
        for i in range(1, nslots + 1):
            path = f"{prefix}{i}"
            fh = open(path, "w")
            try:
                fcntl.flock(fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
                return fh
            except OSError:
                fh.close()
        time.sleep(1.5)
    return None


def mem_available_gib():
    """Available memory in GiB from /proc/meminfo, or None where that file does not exist."""
    try:
        with open("/proc/meminfo", "r", encoding="ascii") as fh:
            for line in fh:
                if line.startswith("MemAvailable:"):
                    return int(line.split()[1]) / (1024.0 * 1024.0)
    except (OSError, ValueError):
        pass
    return None


_MEMORY_GATE = threading.Lock()
_LAST_LAUNCH = [0.0]


def wait_for_memory(min_gib: float, stop_event: threading.Event, settle_s: float = 3.0):
    """Block until at least `min_gib` GiB are available (no-op when the limit is 0 or unknown).

    Launches pass this gate one at a time. With plenty of memory (at least twice the limit) a launch is admitted at
    once; closer to the limit, launches are spaced `settle_s` seconds apart, so that the memory of a process that has
    just started is visible before the next one is admitted."""
    if min_gib <= 0:
        return
    with _MEMORY_GATE:
        while not stop_event.is_set():
            avail = mem_available_gib()
            if avail is None or avail >= 2 * min_gib:
                _LAST_LAUNCH[0] = time.time()
                return
            wait = settle_s - (time.time() - _LAST_LAUNCH[0])
            if wait > 0:
                time.sleep(wait)
                continue
            if avail >= min_gib:
                _LAST_LAUNCH[0] = time.time()
                return
            time.sleep(5)


def main():
    ap = argparse.ArgumentParser(
        prog="scripts/build.sh",
        description="Compile goldbach-frontier Lean modules in dependency order.",
    )
    ap.add_argument("roots", nargs="*", help="Root modules to build (default: Goldbach.Challenge).")
    ap.add_argument("--all", action="store_true", help="Build all modules under lean/ (or selected buckets).")
    ap.add_argument("-j", "--jobs", type=int, default=3, help="Parallel Lean jobs (default: 3).")
    ap.add_argument(
        "--out",
        type=pathlib.Path,
        default=REPO_ROOT / ".lake" / "build" / "lib" / "lean",
        help="Output directory for .olean files and _logs/.",
    )
    ap.add_argument("--lean", default=os.environ.get("LEAN_BIN", "lean"), help="Path to lean binary.")
    ap.add_argument(
        "--lean-path",
        default=None,
        help="Extra LEAN_PATH entries (defaults to $LEAN_PATH or local .lake/packages).",
    )
    ap.add_argument(
        "--skip-buckets",
        default="",
        help="Comma-separated source buckets already provided in LEAN_PATH (e.g. pnt).",
    )
    ap.add_argument(
        "--exclude-data",
        action="store_true",
        help="Skip Goldbach.* modules whose name contains 'Data' (and modules that depend on them).",
    )
    ap.add_argument(
        "--keep-modules",
        default="",
        help="Comma-separated module names to keep even when --exclude-data is set.",
    )
    ap.add_argument("--stop-on-fail", action="store_true", help="Stop launching new modules on first failure.")
    ap.add_argument("--timeout", type=int, default=3600, help="Per-module timeout in seconds (default: 3600).")
    ap.add_argument(
        "--wait-slot-lock",
        "--slot-lock-prefix",
        dest="slot_lock_prefix",
        default=os.environ.get("LEAN_SLOT_LOCK_PREFIX", ""),
        help="Wait for a free flock slot lock (<PREFIX>1..<PREFIX><N>) before launching each Lean process.",
    )
    ap.add_argument("--slots", type=int, default=int(os.environ.get("LEAN_SLOTS", "4")), help="Number of flock slots (default: 4).")
    ap.add_argument(
        "--min-avail-gb",
        type=float,
        default=float(os.environ.get("LEAN_MIN_AVAIL_GB", "0")),
        help="Before launching each Lean process, wait until this many GiB of memory are available (Linux only; 0 disables).",
    )
    ap.add_argument(
        "--mem-budget-gb",
        type=float,
        default=float(os.environ.get("LEAN_MEM_BUDGET_GB", "0")),
        help="Run modules concurrently only while the sum of their expected peak memory stays within this many GiB "
             "(0 disables). The expectation for a module is the largest peak recorded for modules of the same name "
             "pattern in OUT/build.log, or --mem-default-gb when none is recorded.",
    )
    ap.add_argument("--mem-default-gb", type=float, default=10.0,
                    help="Expected peak memory in GiB for a module with no recorded peak (default: 10).")
    ap.add_argument("--dry-plan", action="store_true", help="Print build plan counts and exit.")
    args = ap.parse_args(ARGV)

    out_dir = args.out.resolve()
    logs_dir = out_dir / "_logs"
    if not args.dry_plan:
        logs_dir.mkdir(parents=True, exist_ok=True)

    skip_buckets = {x.strip() for x in args.skip_buckets.split(",") if x.strip()}
    keep_modules = {x.strip() for x in args.keep_modules.split(",") if x.strip()}

    mods = scan_repo()
    imports_all = {m: parse_imports(info[2]) for m, info in mods.items()}
    deps_all = {m: [d for d in deps if d in mods] for m, deps in imports_all.items()}

    if args.all:
        roots = [m for m, info in sorted(mods.items()) if info[0] not in skip_buckets]
    elif args.roots:
        missing = [r for r in args.roots if r not in mods]
        if missing:
            print(f"ERROR: unknown root module(s): {missing}", file=sys.stderr)
            sys.exit(2)
        roots = list(args.roots)
    else:
        roots = ["Goldbach.Challenge"]

    # Compute transitive closure of roots over buildable (non-skipped) buckets
    want = set()
    todo = list(roots)
    while todo:
        m = todo.pop()
        if m in want or m not in mods:
            continue
        if mods[m][0] in skip_buckets:
            continue
        want.add(m)
        for d in deps_all[m]:
            if d in mods and mods[d][0] not in skip_buckets and d not in want:
                todo.append(d)

    excluded = set()
    if args.exclude_data:
        direct_data = {
            m for m in want
            if mods[m][0] == "goldbach" and "Data" in m and m not in keep_modules
        }
        memo = {}
        def dep_data(m):
            if m in memo:
                return memo[m]
            if m in direct_data:
                memo[m] = True
                return True
            memo[m] = False
            for d in deps_all[m]:
                if d in want and dep_data(d):
                    memo[m] = True
                    return True
            return False
        excluded = {m for m in want if dep_data(m)}
        want -= excluded

    # Topological sort check
    indeg = {m: 0 for m in want}
    rdeps = {m: [] for m in want}
    for m in want:
        for d in deps_all[m]:
            if d in want:
                indeg[m] += 1
                rdeps[d].append(m)
    ready = sorted(m for m in want if indeg[m] == 0)
    deg = dict(indeg)
    order = []
    while ready:
        m = ready.pop(0)
        order.append(m)
        for r in sorted(rdeps[m]):
            deg[r] -= 1
            if deg[r] == 0:
                ready.append(r)
    if len(order) != len(want):
        print("ERROR: import cycle among", sorted(want - set(order))[:10], file=sys.stderr)
        sys.exit(2)

    by_bucket = collections.Counter(mods[m][0] for m in want)
    print(
        f"PLAN total={len(want)} excluded={len(excluded)} jobs={args.jobs} "
        f"LEAN_NUM_THREADS={os.environ.get('LEAN_NUM_THREADS', '<unset>')} "
        f"buckets={dict(sorted(by_bucket.items()))}",
        flush=True,
    )
    if args.dry_plan:
        return

    base_lp = args.lean_path if args.lean_path is not None else os.environ.get("LEAN_PATH", "")
    if not base_lp:
        base_lp = discover_default_lean_path(args.lean)
    search_path = [out_dir, GRH_BUILD.resolve(), RIEMANN_BUILD.resolve(),
                   *(pathlib.Path(s).resolve() for s in base_lp.split(os.pathsep) if s)]
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(map(str, search_path))
    external_times = {}
    for dep in sorted({d for m in want for d in imports_all[m] if d not in want}):
        filename = dep.replace(".", os.sep) + ".olean"
        # Do not accept stale copies of the two workspace libraries in Frontier's output.
        if dep == "GRHCompact" or dep.startswith("GRHCompact."):
            dirs = [GRH_BUILD.resolve()]
        elif dep.startswith(("Development.", "Formalism.", "Lemmata.", "ReciprocityTheory.")):
            dirs = [RIEMANN_BUILD.resolve()]
        else:
            dirs = search_path
        artifact = next((d / filename for d in dirs if (d / filename).is_file()), None)
        if artifact is None:
            ap.error(f"missing compiled dependency {dep}; build its Lake package first")
        if dirs is not search_path and (out_dir / filename).is_file():
            ap.error(f"{out_dir / filename} shadows the dependency; use a clean --out directory")
        external_times[dep] = artifact.stat().st_mtime
    driver_time = (REPO_ROOT / "scripts/build.sh").stat().st_mtime
    # LEAN_NUM_THREADS is intentionally left unchanged.

    def olean_path(m: str) -> pathlib.Path:
        return out_dir / (m.replace(".", os.sep) + ".olean")

    def is_fresh(m: str) -> bool:
        o = olean_path(m)
        if not o.exists():
            return False
        t = o.stat().st_mtime
        if max(mods[m][2].stat().st_mtime, driver_time) > t:
            return False
        if any(external_times.get(d, 0) > t for d in imports_all[m]):
            return False
        for d in deps_all[m]:
            if d in want:
                do = olean_path(d)
                if not do.exists() or do.stat().st_mtime > t:
                    return False
        return True

    state = {}
    times = {}
    rss_kib = {}
    lock = threading.Lock()
    cv = threading.Condition(lock)
    stop_event = threading.Event()
    pending = {m: sum(1 for d in deps_all[m] if d in want) for m in want}
    queue = collections.deque(sorted(m for m in want if pending[m] == 0))
    t_start = time.time()
    build_log_fh = (out_dir / "build.log").open("a", encoding="utf-8")

    def log_line(msg: str):
        print(msg, flush=True)
        build_log_fh.write(msg + "\n")
        build_log_fh.flush()

    def dump_status():
        payload = {
            "total": len(want),
            "excluded": len(excluded),
            "elapsed_s": round(time.time() - t_start, 2),
            "counts": dict(collections.Counter(state.values())),
            "state": state,
            "times_s": times,
            "rss_kib": rss_kib,
            "failed": sorted(m for m, st in state.items() if st == "fail"),
        }
        (out_dir / "_status.json").write_text(json.dumps(payload, indent=2), encoding="utf-8")

    def finish(m: str, st: str):
        with cv:
            state[m] = st
            for r in rdeps.get(m, []):
                if r not in want or r in state:
                    continue
                pending[r] -= 1
                if pending[r] == 0:
                    if any(state.get(d) in ("fail", "blocked", "stopped") for d in deps_all[r] if d in want):
                        queue.append(("B", r))
                    else:
                        queue.append(r)
            cv.notify_all()

    # --- memory budget: expected peak per module from earlier log lines, by name pattern ---
    def family(m: str) -> str:
        return re.sub(r"\d+", "#", m)

    fam_peak_gib = {}
    hist = out_dir / "build.log"
    if args.mem_budget_gb > 0 and hist.exists():
        pat = re.compile(r"^OK\s+\d+/\d+ (\S+) wall=[\d.]+s rss=([\d.]+)MiB")
        with hist.open("r", encoding="utf-8", errors="ignore") as fh:
            for line in fh:
                mm = pat.match(line)
                if mm:
                    k = family(mm.group(1)); g = float(mm.group(2)) / 1024.0
                    if g > fam_peak_gib.get(k, 0.0):
                        fam_peak_gib[k] = g
    mem_cv = threading.Condition()
    mem_used = [0.0, 0]  # GiB reserved, running jobs

    def mem_need(m: str) -> float:
        return fam_peak_gib.get(family(m), args.mem_default_gb) * 1.15 + 0.3

    def mem_acquire(need: float):
        if args.mem_budget_gb <= 0:
            return
        with mem_cv:
            while mem_used[1] > 0 and mem_used[0] + need > args.mem_budget_gb and not stop_event.is_set():
                mem_cv.wait(1.0)
            mem_used[0] += need; mem_used[1] += 1

    def mem_release(m: str, need: float, maxrss_kib: int):
        if args.mem_budget_gb <= 0:
            return
        with mem_cv:
            mem_used[0] -= need; mem_used[1] -= 1
            g = maxrss_kib / (1024.0 * 1024.0)
            if g > fam_peak_gib.get(family(m), 0.0):
                fam_peak_gib[family(m)] = g
            mem_cv.notify_all()

    def compile_one(m: str):
        need = mem_need(m)
        mem_acquire(need)
        try:
            st, wall, maxrss = compile_one_inner(m)
        except BaseException:
            mem_release(m, need, 0)
            raise
        mem_release(m, need, maxrss)
        return st, wall, maxrss

    def compile_one_inner(m: str):
        bucket, src_root, src_file, opts = mods[m]
        o = olean_path(m)
        o.parent.mkdir(parents=True, exist_ok=True)
        cmd = [args.lean] + list(opts) + ["-R", str(src_root), "-o", str(o), str(src_file)]

        wait_for_memory(args.min_avail_gb, stop_event)
        slot_fh = acquire_slot(args.slot_lock_prefix, args.slots, stop_event)
        if args.slot_lock_prefix and slot_fh is None:
            return "stopped", 0.0, 0

        t0 = time.time()
        maxrss = 0
        rc = 1
        log_path = logs_dir / f"{m}.log"
        try:
            with log_path.open("w", encoding="utf-8") as lg:
                proc = subprocess.Popen(cmd, env=env, stdout=lg, stderr=subprocess.STDOUT)
                # Poll with timeout; collect exact child ru_maxrss via os.wait4
                while True:
                    pid, status, rusage = os.wait4(proc.pid, os.WNOHANG)
                    if pid != 0:
                        maxrss = int(rusage.ru_maxrss)
                        if os.WIFEXITED(status):
                            rc = os.WEXITSTATUS(status)
                        elif os.WIFSIGNALED(status):
                            rc = 128 + os.WTERMSIG(status)
                        else:
                            rc = 1
                        break
                    if time.time() - t0 > args.timeout:
                        proc.kill()
                        _, _, rusage = os.wait4(proc.pid, 0)
                        maxrss = int(rusage.ru_maxrss)
                        rc = 124
                        break
                    time.sleep(0.05)
        finally:
            if slot_fh is not None:
                slot_fh.close()
        wall = round(time.time() - t0, 2)
        if rc != 0 and o.exists():
            o.unlink()
        return ("ok" if rc == 0 else "fail"), wall, maxrss

    def worker():
        while True:
            with cv:
                while not queue and len(state) < len(want) and not stop_event.is_set():
                    cv.wait(0.5)
                if not queue:
                    return
                item = queue.popleft()
            if isinstance(item, tuple):
                finish(item[1], "blocked")
                continue
            m = item
            if stop_event.is_set():
                finish(m, "stopped")
                continue
            if any(state.get(d) in ("fail", "blocked", "stopped") for d in deps_all[m] if d in want):
                finish(m, "blocked")
                continue
            if is_fresh(m):
                times[m] = 0.0
                rss_kib[m] = 0
                finish(m, "cached")
                with lock:
                    done = len(state)
                    log_line(f"CACHED {done:4d}/{len(want)} {m} wall=0.00s rss=0.0MiB")
                continue
            st, wall, maxrss = compile_one(m)
            times[m] = wall
            rss_kib[m] = maxrss
            finish(m, st)
            with lock:
                done = len(state)
                tag = st.upper()
                log_line(f"{tag:6s} {done:4d}/{len(want)} {m} wall={wall:.2f}s rss={maxrss/1024:.1f}MiB")
                if st == "fail" and args.stop_on_fail:
                    stop_event.set()
                    cv.notify_all()
                if done % 25 == 0 or st == "fail":
                    dump_status()

    threads = [threading.Thread(target=worker, daemon=True) for _ in range(max(1, args.jobs))]
    for t in threads:
        t.start()
    for t in threads:
        t.join()

    dump_status()
    counts = dict(collections.Counter(state.values()))
    total_wall = round(time.time() - t_start, 2)
    sum_cpu_wall = round(sum(times.values()), 2)
    peak_mib = max(rss_kib.values(), default=0) / 1024.0
    built = counts.get("ok", 0)
    cached = counts.get("cached", 0)
    failures = counts.get("fail", 0)
    blocked = counts.get("blocked", 0) + counts.get("stopped", 0)
    log_line(
        f"SUMMARY modules_built={built} cached={cached} failures={failures} blocked={blocked} "
        f"total={len(want)} wall={total_wall:.2f}s sum_module_wall={sum_cpu_wall:.2f}s "
        f"peak_rss={peak_mib:.1f}MiB"
    )
    build_log_fh.close()
    failed = [m for m, st in state.items() if st == "fail"]
    sys.exit(0 if not failed and counts.get("blocked", 0) == 0 and counts.get("stopped", 0) == 0 else 1)


if __name__ == "__main__":
    main()
PY
