# Build resources — HARD LIMITS for every Lean build on this machine

**Status: BINDING (owner directive 2026-12-15).** Read this before
launching ANY `lake build`, batch script, or `lake env lean` run.
Violating it has twice brought the machine to the edge of an
unrecoverable OOM; the machine now also hosts the LLM, so an OOM kills
the session itself, not just a build.

## The machine, as it actually is

- 32 cores, 124 GB RAM — **shared with the LLM**, which is resident at
  roughly 60–65 GB. Realistic headroom for builds: **~55–60 GB**, not
  124 GB.
- Each `lean` worker on the huge-rational certificate modules
  (`OnlineZetaJ1Edge*`, `OnlineZetaJ1RE*`, `OnlineZetaJ1GapImGe*`, …)
  uses **~6 GB RSS**.
- `lake`'s worker pool scales with the number of *pending* targets, not
  with the number of targets you "meant" to build in parallel:
  - one invocation with 122 targets → 32 workers (2026-12-14/15 OOM,
    load average >1000, memory 0 available);
  - one invocation with 158 targets → 33 workers, **211 GB RSS**,
    101/124 GB in use (2026-12-15 near-OOM; killed in time);
  - 39 concurrent lean processes from parallel invocations → exit 137.

## What does NOT work (verified, do not retry)

- **No `-j` / `--jobs` / parallelism flag exists** on this `lake`
  (`lake help build` shows none; `lake help` shows none).
- **`taskset` does not constrain lake.** Verified 2026-12-15:
  `taskset -c 0-3 lake build …` still spawned 33 workers / 193 GB RSS.
  Do not waste time on affinity masks, cgroups (needs root), or nice.

## The sanctioned patterns

1. **Batch-of-4, strictly sequential.** One `lake build` invocation at
   a time, at most **4 module targets** per invocation, in a shell
   loop (the `/tmp/batch_build_*.sh` pattern used since J1-D6b). The
   olean cache makes restarts incremental. Example:

   ```bash
   # inside formal/
   for targets in "RhAttack.A RhAttack.B RhAttack.C RhAttack.D" \
                  "RhAttack.E RhAttack.F RhAttack.G RhAttack.H"; do
     timeout 3600 lake build $targets || break
   done
   ```

2. **Single-module scratch validation** (1 lean process, ~6 GB):
   `cd formal && lake env lean RhAttack/X.lean` (exit 0 = clean).

3. **Axiom / `#check` probes**: `cd formal && lake env lean /tmp/probe.lean`
   (1 process). Remember: import the module, name declarations WITHOUT
   the `RhAttack.` prefix, and build the module first.

4. **Full-tree `lake build`**: only when nothing else is resident and
   the tree is otherwise quiet; it will use the whole pool. Prefer
   targeted module builds during active development. (The last full
   build was green at 17454 jobs; the D8b/D8c closeout did it once.)

## Monitoring and emergency kill

```bash
# health check while a build runs
ps aux | grep [l]ean | awk '{rss+=$6; n++} END {print n, "procs,", int(rss/1048576), "GB"}'
free -g

# emergency kill (NEVER `pkill -f` — it matches the invoking shell's
# own command line and self-terminates the session)
pkill -x lake; sleep 2; pkill -9 -x lean
```

Rule of thumb: if the process count exceeds ~6 or `free -g` shows
<20 GB available, kill the build immediately and re-launch throttled.

## Incident log

- **2026-12-14/15 (J1-D6b)**: 122-target single invocation → 32
  workers → box exhausted (load 1024, 0 available). Fixed by
  batch-of-4 sequential script.
- **2026-12-15 (J1-D9)**: 158-target single invocation
  (`RelSegOutL/R` + 45 wire + 111 RE-cell dependencies) → 33 workers →
  211 GB RSS with the LLM resident → killed within ~2 minutes, no
  crash, but zero headroom left. Also verified `taskset -c 0-3` does
  not help.
