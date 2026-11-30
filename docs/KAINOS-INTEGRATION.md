# Kainos-Logos Integration (rh-missing-tail)

**Status:** operational (2026-12-02). The kainos-logos program is the
reasoning + pinned-reference layer for this project. It exists to close
the **training gap**: the models that help write our code were trained
on older Mathlib/Lean versions, so API names, lemma shapes, and library
structure drift silently. The fix is not better memory — it is *pinned
reference*: every Mathlib symbol we write against is a verbatim,
span-locked, hash-verified fact at the exact pin we build against.

## The standing rule (T1/T2/T3)

From the devcodex workstream spec (`~/Projects/mod-kl/program/06-dev-codex.md`):

- **T1** = pinned source span in a pack (re-checkable by span hash + pin).
- **T2** = cited docs (READMEs, changelogs — cited with path + date).
- **T3** = model memory.
- **The rule, sharpened:** for any repo that *has a pack*, T3 is never
  leading and never authoritative. A memory claim about a pinned repo is
  a violation — the pinned answer is one query away. (For repos without
  a pack, memory may inform, flagged T3 — and the correct action is
  always "add the pack", not "trust the memory".)

**Resolve, then write.** Before writing Lean code that references a
Mathlib or in-repo symbol, resolve it through `kl-lookup`. This has
already paid for itself: `ContinuousOn.mono` (real, at
`Topology/ContinuousOn.lean:320`) vs `ContinuousOn.mono_set` (never
existed — a confident training-data ghost that cost a build cycle),
`Filter.tendsto_add_atTop_nat` (namespace-qualified full name),
`HasDerivAt.sub_const` (the alias form of `hasDerivAt_sub_const_iff`).

## The packs (this project)

| pack | pin | files | symbols | what it pins |
|---|---|---|---|---|
| `mathlib` | `0df444a3` (declared **v4.33.1**) | 8,311 | 217,592 | the exact Mathlib source tree under `formal/.lake/packages/mathlib/Mathlib` |
| `rh-lean` | head of this repo's `formal/` | 879 | 17,777 | our own modules (`RhAttack/*`, root) + **resolved dependency pins** from `lake-manifest.json` |

The `rh-lean` pack's `deps` are the T1 answer to "which version of
mathlib are we on":
`mathlib 0df444a360… (declared v4.33.1) pinned (lake-manifest.json)`.

Packs live in `~/Projects/mod-kl/devcodex/data/packs/` (committed there,
byte-identical at their pins).

## Commands

```bash
# resolve names (exact full-name, then unambiguous dotted-suffix;
# unresolved names get the deterministic nearest-real-symbols hint)
scripts/kl/kl-lookup ContinuousOn.mono Filter.tendsto_add_atTop_nat countZerosDisk

# span-locked T1 citation + verbatim lines (the cite is re-checkable:
# the span hash re-derives from the pinned source)
scripts/kl/kl-lookup --cite ContinuousOn.mono

# pinned dependency versions
scripts/kl/kl-lookup --deps

# pack coverage + drift/determinism check
scripts/kl/kl-lookup --status
```

Underneath: `devcodex` (Rust, `~/Projects/mod-kl/devcodex/`):
`search | symbol | cite | coverage | verify | deps | graph | traps`.

## Pin-move discipline

When the mathlib pin moves (toolchain / lake upgrade), in this order:

1. **re-extract**: `devcodex pack add --name mathlib --repo formal/.lake/packages/mathlib/Mathlib`
   (determinism: two runs at one pin → byte-identical index; `verify` is the gate)
2. **`verify`** both packs (byte-compare re-extraction at the pin)
3. **coverage diff** — new/renamed symbols (renames are the trap set;
   `devcodex traps` mines them from git history)
4. `lake build` green, then commit.

Same for `rh-lean` after every Lean commit we want pinned (cheap: ~6s).

## Lean extraction notes (devcodex v0.2)

Lean support is a deterministic line scan (`tree-sitter-lean4` cannot be
used — it pins an older tree-sitter core; native-lib link conflict with
the 0.27 core). It indexes `theorem/lemma/def/example/axiom/constant/
opaque/macro/structure/class/inductive/coinductive` declarations with:

- full **qualified names** (namespace + section + dotted decl names —
  `theorem ContinuousOn.mono` stores as `ContinuousOn.mono` under its
  enclosing scopes, matching Lean's `#print` names),
- file + 1-indexed inclusive span, **span hash** (sha256 of verbatim
  lines — the span lock),
- the `/--` doc comment immediately above (module `/-!` docs never
  attach),
- import edges (`import A.B, C.D as E` → internal file edges),
- `private` → `exports: false` (`protected` stays public: qualified
  access is the API),
- term-level `end`s (matches, if/else blocks) are tracked by counting
  `if`/`match`/`end` tokens so they never corrupt the scope stack.

Known limits (v0.2): span ends are heuristic (a span may stop one line
early after a `:=` payload or run to the next top-level construct — the
signature line, the T1 unit, is always inside); `example`s are indexed
(noise, but they carry API-usage shape); Unicode identifiers are
supported in names.

## The reasoning side (tutor + local model)

The platform's tutor is the OpenAI-protocol face (`kainos tutor serve` →
`/v1/models` + `/v1/chat/completions`, local-only bind, default
`127.0.0.1:8321`, model id `kainos-infant`). Grounding rule: the CODEX
store is the student — content is CODEX-derived (grounded derivations,
replayable chains, `needs_info` instead of fabricated values); the LLM
backend is a surface (classify in confirm mode, phrase only).

The LLM seam runs on **local Ollama** (no hosted APIs — the standing
privacy rule), model from `OLLAMA_MODEL`. Verified operational config
(2026-12-02, end-to-end round-trips confirmed):

```bash
OLLAMA_ENDPOINT=http://localhost:11434/v1 \
OLLAMA_MODEL=qwen3.8:27b \
  ~/Projects/kainos-logos/.venv/bin/kainos tutor serve --backend ollama
```

(`tutor serve` flags: `--backend {none,ollama}`; default persist dir
`tutor-live/`; local-only bind 127.0.0.1:8321. The owner's stale
`~/Projects/kainos-logos/.env` points at a LAN box (192.168.1.65) that
is offline and a model name that exists nowhere — the env above is the
live one; `.env` is user-managed and was not touched.)

Verified behavior with the backend attached (qwen3.8:27b, newest model
available — the accuracy lane): teach `after 3 comes 4` → warm LLM-phrased
ack; drill `what comes after 3?` → `That is 4.` (CODEX-derived, replayable
— the memory works); `what comes after 7?` → honest "i don't know" (never
a fabricated value). The grounding split holds: content is CODEX-derived,
the LLM classifies (confirm mode — must agree with the frozen grammar) and
phrases (surface only).

### Hardware reality (measured, 2026-12-02)

- **This box is a Strix Halo APU**: 32-core Zen5 + **AMD Radeon 8050S/
  8060S iGPU** (lspci; Ollama runs the models on it — 100% GPU in
  `ollama ps`), 124 GiB shared RAM. Ollama 0.40.16, llamacpp runner.
- **Models**: `qwen3.8:27b` (dense 27B Q4_K_M, 19 GB, 256k ctx,
  vision+thinking) and `qwen3.6:35b-a3b-mtp-q8_0` (MoE 35.5B total / ~3B
  active, Q8_0, 37 GB, 256k ctx). The 27B generates in ~2 s/turn once
  resident.
- **The two-model trap (measured failure)**: with BOTH models resident at
  once (18.2 GB + 37.3 GB = 55.4 GB on the iGPU) the runners corrupt on
  model-swap — requests fail with `unexpected EOF` for minutes at a time
  (reproduced 12/12 in the crash window). **Rule: keep one model resident
  for the LLM lane**; single-model 27B measured stable 15/15. Ollama
  unloads idle models after ~5 min (`keep_alive: 0` forces it), so the
  practical rule is: don't interleave the two models, and after switching
  lanes expect a ~1 s reload, not a crash.
- **The constrained-JSON defect (measured + fixed)**: the Ollama
  runner's `format: "json"` decode path corrupts short natural-language
  prompts — the model emits *hosted-API error envelopes as JSON* (Anthropic
  usage-policy / safety-precheck bodies) instead of the requested text.
  The tutor's surface-only phrasing call now requests unconstrained prose
  (`fmt=None`; platform commit `0c16c00`); classify/parse keep JSON
  discipline. If a future LLM lane sees `usage_policy_violation`-style
  content out of a LOCAL model, this is the bug — the error text is
  model-generated, not a server response.
- **Temporary hardware boosts** (suggestion lane, updated): the single
  27B resident + 32-core `lake build` coexist comfortably today (97 GiB
  used at peak with the model loaded, 27 GiB headroom). Dense-reasoning
  bursts can pin the model with `keep_alive` while a build runs. For the
  heavy compute (H1 fill, CE census lanes) the 5900X secondary box
  (`docs/H1-FLEET-RUNBOOK.md`) remains the boost target; a discrete-GPU
  box would move 27B turns from ~2 s to ~0.2 s and would let both models
  coexist, but is **not required** — the pack-first reference workflow
  (kl-lookup) is the accuracy workhorse and needs no model at all.

Environment (venv): the platform is installed at
`~/Projects/kainos-logos/.venv` (editable install from a stable copy at
`~/.local/share/kainos-install` — the in-tree `src/kainos.egg-info` is
root-owned and blocks in-tree builds). **When editing platform source in
`~/Projects/kainos-logos/src`, sync the changed files into
`~/.local/share/kainos-install/src/...`** (the venv resolves there),
or re-copy the whole tree and `pip install -e` again:

```bash
~/Projects/kainos-logos/.venv/bin/kainos --help
export KAINOS_TRAINING_HOME=~/Projects/mod-kl/mathematics   # e6 chain
# LLM lane (verified operational, see Hardware reality above):
export OLLAMA_ENDPOINT=http://localhost:11434/v1
export OLLAMA_MODEL=qwen3.8:27b
~/Projects/kainos-logos/.venv/bin/kainos tutor serve --backend ollama   # :8321
```

Test subset that runs in this minimal venv (no torch — the training
lane needs the pinned image): `pytest tests/ -q --ignore=tests/llm/test_model_a.py --ignore=tests/llm/test_train.py` — 1369 passed locally; 7 failures are pre-existing env gaps (legal-doom checkout / optional modules; identical at pristine HEAD).

## Usage log (how the packs guide the RH program)

### 2026-12-03 — Phase 1 increment 3a: `OnlineZetaPole.lean` green (commit 29f7477)

First RH increment produced **under** the packed reference discipline
(resolve, then write). Every Mathlib name used in the module was either
`kl-lookup`-resolved or grep-verified in the pinned tree before being
written; every risky proof fragment was greened in a standalone probe
first, then spliced. The build went from 72 errors to 0 with **zero
reliance on T3** for any name or signature.

Pin-specific ground truth earned this session (all T1, Mathlib v4.33.1):

- `Tendsto.comp` whnf pathology: `exact ht.comp h6` where the limit
  neighborhood contains a set-integral term exceeds the heartbeat budget
  during implicit-argument synthesis (reproduced in a 27-line probe,
  default 200000 heartbeats). Fix: bind the comp under a `have` with an
  explicit type annotation, then `exact` the have.
- simp normalizes `((n+1 : ℕ) : ℂ)` to `↑n + 1` (NatCast unfolds
  definitionally + `Nat.cast_succ`), silently breaking rw/simp matching
  against `norm_cpow_eq_rpow_re_of_pos`'s `(x : ℂ)` base pattern.
  Keep local facts in the un-simp'd form and bridge with `rw`.
- `eulerFiniteIdentity`'s premise is `2 ≤ M`; the (M+1)-st partial sum
  is `∑ n ∈ Finset.range (M + 2)` — the trap is that
  `Icc 1 (M+1) ⊄ range (M+1)` (M+1 is on the boundary).
- Absent at this pin (do not write): `div_le_div_iff`, `add_lt`,
  `norm_eq_zero_iff`, `congr_pair`, `dist_eq_norm`, top-level
  `sum_union`. Present: `div_le_div_of_nonneg_right (hab) (hc) : a/c ≤ b/c`
  (`GroupWithZero/Basic.lean:1199`), `div_le_iff₀ (hc : 0 < c)`,
  `add_lt_add` (alias of `add_lt_add_of_lt_of_lt`), `norm_pos_iff`,
  `norm_cpow_eq_rpow_re_of_pos {x : ℝ} (hx : 0 < x) (y : ℂ)`.
- `add_le_add_left h c : a + c ≤ b + c` (right-added); the goal shape
  `1 + X ≤ 1 + Y` needs `add_le_add`, not either `add_le_add_*`.
- `norm_num` cannot prove `0 ≤ ↑M + 1` for a free `M`; `by positivity`
  does.
- `ring_nf` closes norm-of-ring-term equalities
  (`‖x‖ = ‖(x-1)+1‖`) — verified by probe before use.

Warning hygiene: the whole-project `lake build` is now 0 errors / 0
warnings (fixed 2 pre-existing lints in `OnlineZeta.lean`, 1 in
`W2SAtZeros.lean`; heartbeat options carry linter comments).

NO RH CLAIM: increment scope only — the pole representation on
`Re s > 1` + first arc nonvanishing; the N1/N2/N3 critical-strip
assembly is untouched.

### 2026-12-04 — Phase 1 increment 3 (9/5 slice): `OnlineZetaNonvanishing.lean` green (commit 90f98b0)

Explicit quantitative nonvanishing `‖ζ s‖ ≥ 18101/170000` on
`9/5 ≤ Re s` + `ζ s ≠ 0` corollary, Euler-tsum route, every constant
an exact rational. All names kl-lookup/grep-verified at the pin before
writing; the three fragile fragments (ℕ/ℝ-power chain, ℚ blockBound
sum, per-term simpa bridge) greened in standalone probes first.

Pin-specific ground truth earned this session (all T1, v4.33.1):

- `norm_num` does not expand finset sums with opaque rpow summands,
  does not expand `Ico` finsets at all, and REDUCES ℚ fractions
  (302/10000 → 151/5000), which breaks matching against ℝ-literal
  RHS forms. It DOES expand literal finsets and evaluates a computable
  `ℕ → ℚ` def (incl. nested closed ifs) when passed as a simp arg:
  `norm_num [blockBound]`. Working per-term pattern:
  `have hc : ((a/b : ℚ) : ℝ) = (a : ℝ)/b := by norm_num` +
  `simpa [blockBound, hc] using hK`.
- `Rat.cast_sum` (`Data/Rat/BigOperators.lean:33`, @simp):
  `(∑ i ∈ s, f i : ℚ) = ∑ i ∈ s, (f i : α)` — the cast-through-sum
  bridge for ℚ→ℝ; with `Ico (2:ℕ) 12 = {2,...,11}` (ext/simp/omega)
  + `norm_num [blockBound]` it closes the block-sum equality in three
  lines.
- `add_le_add_left h c : x + c ≤ y + c` (bounded term LEFT) and
  `add_le_add_right h c : c + x ≤ c + y` (bounded term RIGHT) — both
  take the constant `c` EXPLICITLY at this pin. (The gcongr-based
  steps silently no-op'd: "No goals to be solved" — replaced by these
  explicit terms.)
- `Real.rpow_neg (hx : 0 ≤ x) (y) : x^(−y) = (x^y)⁻¹` — forward
  rewrites `x^(−y)`; `←` rewrites `(x^y)⁻¹` (direction matters;
  confused once when the goal was already on the `x^(−y)` side).
- calc + ℕ-power/ℝ-power mixing: calc step elaboration silently
  inserts exponent casts across `HPow` instances, so in-step `rw`
  patterns can miss. Robust form: TERM-LEVEL calc — explicit `have`-
ed equations (`Real.rpow_natCast x n : x^(n:ℝ) = x^n`,
  `Real.rpow_mul`) + `congrArg` for the exponent rename — no `rw`
  inside calc steps.
- `interval_cases` needs bounds as SEPARATE hypotheses (a `∧` is not
  consulted).
- Linter: no empty lines inside `by` blocks (style linter, even before
  section comments); bare goal-modifying `simp [..]` triggers the
  flexible-simp linter but `simpa [..] using t` does not (probe-
  verified) — the lint-clean per-term bridging form.

NO RH CLAIM, with a CORRECTION to the record: `9/5 > 1` — the slice is
strictly RIGHT of the critical line (a pure right-side analytic
estimate), NOT inside the strip; the 90f98b0 commit message's "inside
the critical strip" phrasing was wrong, the module header and
0515 are correct. On the disk circle the slice covers the rightmost arc
(`Re s ≥ 1.8`). The remaining arcs (`0 < Re s ≤ 9/5` incl. the line
region, `Re s < 0`) are the next increment — that is where the eta/
FE-transport engine work lives.

## What is NOT here yet (next-step lane)

- the with/without stale-reference-rate bench axis (needs the live
  Model-A LLM seam + approved spend — declared in the e7.devref config;
  same blocker class as e7.legalbattle)
- a devref T1-layer corpus join (white matter; consumed by S5.1)
- per-band auto-lookup wiring into the Lean editing loop itself
  (today the discipline is the `kl-lookup` habit above; making it
  mechanical is the natural next increment)
