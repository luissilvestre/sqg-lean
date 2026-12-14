#!/usr/bin/env bash
set -euo pipefail

# Build and verify the SQG Lean 4 formalization.
#
# Usage:
#   ./scripts/verify.sh              # Fetch needed TauCeti oleans, build stale/missing Sqg oleans, audit
#   ./scripts/verify.sh --audit-only # Skip building; scan for forbidden constructs and run #print axioms
#   ./scripts/verify.sh --rebuild    # Force rebuild of all Sqg .olean files from scratch
#   ./scripts/verify.sh -j 8         # Set parallel build workers (default: nproc or 4)

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

AUDIT_ONLY=0
FORCE_REBUILD=0
JOBS="$(command -v nproc >/dev/null 2>&1 && nproc || echo 4)"

while [ $# -gt 0 ]; do
  case "$1" in
    --audit-only)
      AUDIT_ONLY=1
      shift
      ;;
    --rebuild)
      FORCE_REBUILD=1
      shift
      ;;
    -j)
      JOBS="$2"
      shift 2
      ;;
    -h|--help)
      sed -n '3,10p' "$0"
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

command -v lake >/dev/null 2>&1 || { echo "Error: lake not found on PATH (install elan first)." >&2; exit 1; }
command -v python3 >/dev/null 2>&1 || { echo "Error: python3 not found on PATH." >&2; exit 1; }

if [ "$AUDIT_ONLY" -eq 0 ]; then
  echo "==> [1/4] Fetching required precompiled TauCeti .olean modules..."
  mapfile -t TAUCETI_MODS < <(grep -rh '^import TauCeti\.' Sqg Sqg.lean 2>/dev/null | awk '{print $2}' | sort -u)
  if [ "${#TAUCETI_MODS[@]}" -gt 0 ]; then
    echo "    Found ${#TAUCETI_MODS[@]} imported TauCeti modules."
    lake build "${TAUCETI_MODS[@]}" 2>&1 | grep -v "module system" || true
  fi

  echo "==> [2/4] Building Sqg modules in topological order (-j $JOBS)..."
  python3 - "$JOBS" "$FORCE_REBUILD" <<'PYEOF'
import concurrent.futures
import os
import pathlib
import re
import subprocess
import sys

jobs = int(sys.argv[1])
force_rebuild = int(sys.argv[2]) == 1
root = pathlib.Path.cwd()
olean_root = root / ".lake" / "build" / "lib" / "lean"

# Discover all local modules: Sqg.lean and Sqg/**/*.lean
files = [root / "Sqg.lean"] + sorted((root / "Sqg").rglob("*.lean"))
mod_to_file = {}
for f in files:
    rel = f.relative_to(root).with_suffix("")
    mod = ".".join(rel.parts)
    mod_to_file[mod] = f

local_mods = set(mod_to_file.keys())
deps = {m: set() for m in local_mods}
rdeps = {m: set() for m in local_mods}

import_re = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)")
for m, f in mod_to_file.items():
    for line in f.read_text(encoding="utf-8").splitlines():
        mo = import_re.match(line)
        if mo:
            imp = mo.group(1)
            if imp in local_mods:
                deps[m].add(imp)
                rdeps[imp].add(m)

# Kahn's topological sort
in_deg = {m: len(deps[m]) for m in local_mods}
queue = sorted([m for m, d in in_deg.items() if d == 0])
order = []
while queue:
    cur = queue.pop(0)
    order.append(cur)
    for nxt in sorted(rdeps[cur]):
        in_deg[nxt] -= 1
        if in_deg[nxt] == 0:
            queue.append(nxt)

if len(order) != len(local_mods):
    cycle_nodes = sorted(local_mods - set(order))
    print(f"ERROR: Import cycle detected among: {cycle_nodes}", file=sys.stderr)
    sys.exit(1)

def olean_path(m):
    return olean_root / pathlib.Path(*m.split(".")).with_suffix(".olean")

def ilean_path(m):
    return olean_root / pathlib.Path(*m.split(".")).with_suffix(".ilean")

# Determine which modules need rebuilding (source newer than olean, or any dep rebuilt/newer)
needs_build = {}
for m in order:
    op = olean_path(m)
    src = mod_to_file[m]
    if force_rebuild or not op.exists():
        needs_build[m] = True
        continue
    op_mtime = op.stat().st_mtime
    if src.stat().st_mtime > op_mtime:
        needs_build[m] = True
        continue
    dirty = False
    for d in deps[m]:
        if needs_build.get(d, False):
            dirty = True
            break
        dp = olean_path(d)
        if not dp.exists() or dp.stat().st_mtime > op_mtime:
            dirty = True
            break
    needs_build[m] = dirty

to_build = [m for m in order if needs_build[m]]
print(f"    Total modules: {len(order)} | Up-to-date: {len(order) - len(to_build)} | To build: {len(to_build)}")

if to_build:
    rem_deps = {m: set(d for d in deps[m] if needs_build[d]) for m in to_build}
    rem_rdeps = {m: set(r for r in rdeps[m] if needs_build[r]) for m in to_build}
    ready = sorted([m for m in to_build if not rem_deps[m]])
    done = 0
    total = len(to_build)

    def build_one(m):
        src = mod_to_file[m]
        op = olean_path(m)
        ip = ilean_path(m)
        op.parent.mkdir(parents=True, exist_ok=True)
        cmd = [
            "lake", "env", "lean",
            "-DmaxSynthPendingDepth=3",
            "-DrelaxedAutoImplicit=false",
            "-o", str(op),
            "-i", str(ip),
            str(src.relative_to(root)),
        ]
        res = subprocess.run(cmd, capture_output=True, text=True)
        lines = [
            ln for ln in (res.stdout + "\n" + res.stderr).splitlines()
            if ln.strip() and "module system" not in ln
        ]
        return m, res.returncode, lines

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        in_flight = {}
        while ready or in_flight:
            while ready and len(in_flight) < jobs:
                m = ready.pop(0)
                fut = ex.submit(build_one, m)
                in_flight[fut] = m
            done_futs, _ = concurrent.futures.wait(
                in_flight.keys(), return_when=concurrent.futures.FIRST_COMPLETED
            )
            for fut in done_futs:
                in_flight.pop(fut)
                m, rc, lines = fut.result()
                done += 1
                if rc != 0:
                    print(f"ERROR building {m} (exit {rc}):", file=sys.stderr)
                    for ln in lines:
                        print("  " + ln, file=sys.stderr)
                    sys.exit(rc)
                print(f"    [{done}/{total}] Built {m}", flush=True)
                for nxt in sorted(rem_rdeps[m]):
                    rem_deps[nxt].discard(m)
                    if not rem_deps[nxt]:
                        ready.append(nxt)
PYEOF
fi

echo "==> [3/4] Scanning all .lean files for forbidden constructs (sorry/admit/axiom/native_decide)..."
python3 - <<'PYEOF'
import pathlib, re, sys

root = pathlib.Path.cwd()
files = [root / "Sqg.lean"] + sorted((root / "Sqg").rglob("*.lean"))

def strip_comments(s):
    out, i, n, depth, in_str = [], 0, len(s), 0, False
    while i < n:
        if depth == 0 and not in_str and s[i:i+2] == "--":
            while i < n and s[i] != "\n":
                i += 1
        elif not in_str and s[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and s[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            if s[i] == '"' and (i == 0 or s[i-1] != "\\"):
                in_str = not in_str
            out.append(s[i])
            i += 1
        else:
            if s[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

bad = []
thms = 0
for f in files:
    code = strip_comments(f.read_text(encoding="utf-8"))
    thms += len(re.findall(r"(?m)^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\b", code))
    for idx, line in enumerate(code.splitlines(), 1):
        if re.search(r"\bsorry\b", line):
            bad.append((str(f.relative_to(root)), idx, "sorry", line.strip()))
        if re.search(r"\badmit\b", line):
            bad.append((str(f.relative_to(root)), idx, "admit", line.strip()))
        if re.match(r"^\s*axiom\b", line):
            bad.append((str(f.relative_to(root)), idx, "axiom", line.strip()))
        if re.search(r"\bnative_decide\b", line):
            bad.append((str(f.relative_to(root)), idx, "native_decide", line.strip()))

print(f"    Scanned {len(files)} files ({thms} theorem/lemma declarations): {len(bad)} forbidden constructs.")
if bad:
    for f, idx, kind, line in bad:
        print(f"    FORBIDDEN ({kind}) at {f}:{idx}: {line}", file=sys.stderr)
    sys.exit(1)
PYEOF

echo "==> [4/4] Running Lean kernel #print axioms audit..."
AXIOM_OUT="$(
  lake env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false --stdin <<'EOF' 2>&1 | grep -v "module system"
import Sqg
#print axioms SQG.sqg_blowup
#print axioms SQG.sqg_blowup_full
EOF
)"
echo "$AXIOM_OUT"

EXPECTED_1="'SQG.sqg_blowup' depends on axioms: [propext, Classical.choice, Quot.sound]"
EXPECTED_2="'SQG.sqg_blowup_full' depends on axioms: [propext, Classical.choice, Quot.sound]"

if ! grep -Fqx "$EXPECTED_1" <<<"$AXIOM_OUT"; then
  echo "ERROR: Unexpected axioms for SQG.sqg_blowup!" >&2
  exit 1
fi
if ! grep -Fqx "$EXPECTED_2" <<<"$AXIOM_OUT"; then
  echo "ERROR: Unexpected axioms for SQG.sqg_blowup_full!" >&2
  exit 1
fi

echo "==> SUCCESS: All modules verified with 0 sorry and standard axioms only."
