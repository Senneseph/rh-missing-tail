# honline formalization scope

> **⚠ PROGRAM DIRECTION (owner directive, 2026-11-26) — THE HONLINE PROGRAM CONTINUES.**
> The external Alpöge/Claude announcement (2026-11-20, Lean v4.33.1,
> ~17M lines) is **not our approach and is not the basis for this program**.
> Per the owner's explicit directive we do **not** treat that external
> artifact as a reason to stop, re-prioritize around it, or rebrand this
> program's remaining phases: **we keep working towards OUR SOLUTION.**
> The honline route is a different approach (online/eta-transform
> formalization from the B25 endpoint, with our own engine theorems and
> our own Phase 3 disk count), and the months of work already committed
> to it are not being abandoned. `docs/RH-SOLUTION.md` is retained as a
> historical record of the external event only (discovery entry 0504); it
> does not govern this program's plan. The no-RH-claim invariant
> continues to govern this program's own output.
>
> **GOAL FRAMING (owner directive, 2026-12-14) — CANDIDATE RH SOLUTION.**
> This program's goal is to produce a **candidate solution for the Riemann
> Hypothesis**: a complete, formally verified argument that every
> nontrivial zero of ζ lies on the critical line (endpoint: `RH qz` on
> Mathlib's actual zero set, via the B25 endpoint with its named inputs
> discharged). The standing **no-RH-claim invariant governs CERTIFICATION
> LANGUAGE ONLY**: no artifact here may assert *official* correctness —
> certification is an external decision (Clay Institute / peer review),
> and the solution must work regardless of that feedback; it is "simply
> not official" until certified. Consequences for documentation and
> reports: (1) state the goal as a complete candidate solution, never as
> a bounded fragment or exercise; (2) keep the disclaimers (no
> official-certification claims) but never use them to downplay the goal;
> (3) completeness audits must track the FULL chain to `RH qz` — the
> `honline` lane AND the other named faces (`hzF`/`hPT2`/`hOffCPT2`, see
> docs/FRONTIER-AND-RECORD-PLAN.md).

## Tooling (2026-12-02): kainos-logos pinned reference — resolve, then write

The kainos-logos program is now wired into this project (discovery 0512,
`docs/KAINOS-INTEGRATION.md`). The Mathlib pin (v4.33.1, `0df444a3`) is
a **devcodex pack** (217,592 span-locked symbols) plus a pack of this
repo's `formal/` tree. Standing rule for every Lean increment from here
on: **resolve referenced Mathlib/in-repo symbols through
`scripts/kl/kl-lookup` before writing the code** (model memory about a
packed repo is never authoritative — the pinned answer is one query
away). `kl-lookup --cite NAME` gives the span-locked T1 citation;
`--status` checks pack drift. Pin moves: re-extract → `verify` →
coverage diff → build (see the integration doc).

## Build resources (BINDING, owner directive 2026-12-15): see docs/BUILD-RESOURCES.md

**The machine hosts the LLM (~60–65 GB resident); realistic build
headroom is ~55–60 GB of the 124 GB, NOT the whole box.** Hard rules
(full detail + incident log in `docs/BUILD-RESOURCES.md`):

- **At most 4 module targets per `lake build` invocation, strictly one
  invocation at a time** (batch-of-4 sequential script).
- This `lake` has **no `-j`/`--jobs` flag**, and **`taskset` does not
  constrain it** (verified 2026-12-15: 33 workers / 193 GB RSS under
  `taskset -c 0-3`). Do not retry affinity tricks.
- Each lean worker on the certificate modules uses ~6 GB RSS; a
  158-target invocation spawned 33 workers / 211 GB RSS (2026-12-15
  near-OOM, killed in time). Monitor with
  `ps aux | grep [l]ean | awk '{rss+=$6; n++} END {print n, int(rss/1048576), "GB"}'`
  + `free -g`; kill with `pkill -x lake; pkill -9 -x lean` (never
  `pkill -f`).
- Single-module validation stays 1-process and safe:
  `lake env lean RhAttack/X.lean`.

## The target statement

The B25 endpoint (`RHEnd.rh_program78_stripfront_mach_unifiedContinuumAnchor_PT2`,
and its concretization `ZetaConcrete.rh_program78_qz_continuumAnchor_PT2`)
carries the named input

```
honline : ∀ ρ ∈ qz.Z, 0 < |ρ.im| → |ρ.im| < 707/50 → ρ.re = 1/2
```

(the classical small-height on-line fact; 707/50 = 14.14). It is the
smallest of the four residual named inputs (`hzF`, `honline`, `hPT2`,
`hOffC`) and the only one that is a theorem of classical mathematics with
a bounded numerical proof — i.e. the only one that can in principle be
DISCHARGED in-tree, the same way `hqz` was discharged by ZetaConcrete
(0476).

### The full chain to `RH qz` (candidate-solution completeness map)

Per the 2026-12-14 goal framing, the deliverable is a COMPLETE candidate
solution: the B25 endpoint instantiated at `qz` with every named input
discharged. The chain and its faces (details and live mechanisms in
docs/FRONTIER-AND-RECORD-PLAN.md):

| face | content | status |
|---|---|---|
| `hqz` | `qz.Z` = Mathlib non-real zeta zeros | DISCHARGED (ZetaConcrete, 0476) |
| `hzF` ([Z78]) | zero-free half-plane θ | record family at method contact (TEN in tree, 0256); ladder idle below contact |
| `hPT2` ([Z-PT2]) | on-line data to tPT2 = 3,000,175,332,800 | provenance-complete + bit-pinned (0263): Platt isolation + Platt–Trudgian, SHA-256 anchored |
| `honline` | on-line below 14.14 | THIS LANE (OnlineZeta* chain: N2 → N1 disk count → N3 → assembly) |
| `hOffC`/`hOffCPT2` | no off-pair on [tPT2, ∞) | TERMINAL FACE — open; the remaining mathematical work item |

The `honline` lane is the critical path currently under construction;
the terminal face is tracked as the open mathematical residue of the
candidate solution. No face may be described as decorative: the
candidate solution is complete only when the endpoint theorem closes
with all inputs discharged.

## Proof structure (classical, independent of any external exposition)

Let `T0 := 707/50`. Take `ρ ∈ qz.Z` with `0 < |ρ.im| < T0`.

1. **Strip.** `0 < ρ.re < 1` — already PROVEN in-tree
   (`ZetaConcrete.zetaNontrivialInStrip`; fe-pairing +
   `riemannZeta_ne_zero_of_one_le_re`). So `ρ` lies in the open
   rectangle `R0 = (0,1) × (0, T0)` (or its conjugate; the case split
   on the sign of `ρ.im` is harmless).

2. **Count.** The slice
   `S(T0) := {ρ | ζ ρ = 0 ∧ 0 < ρ.re < 1 ∧ 0 < ρ.im < T0}` is a SINGLE
   element. This is the new mathematical content: a rigorous zero-count
   `#S(T0) = 1` (multiplicity-free, since the count must be exactly one
   and zeros of ζ are simple off the real axis — or prove the count and
   simplicity together).

3. **Orbit.** If `ρ ∈ S(T0)` had `ρ.re ≠ 1/2`, the orbit
   `{ρ, ρ*, 1-ρ, 1-ρ*}` (closure under `zetaConjZero` and
   `zetaFeZero`, both PROVEN in-tree) would be four distinct points, all
   in `S(T0)` — contradicting the count. Hence `ρ.re = 1/2`.

Steps 1 and 3 are pure logic over the already-proven `ZeroSet` fields;
the entire remaining work is step 2.

## Phase status (milestones, in order)

- **Phase 1a (strip)** — DONE: `ZetaConcrete.zetaNontrivialInStrip`
  (`0 < ρ.re < 1` for every non-real zero).
- **Phase 1b (right-side explicit engine)** — DONE:
  `OnlineZeta.zetaDirichletTail` — for `1 < Re s` and `0 < N`,
  `‖ζ s − Σ_{n ≤ N} n^{−s}‖ ≤ N^{1−σ} / (σ − 1)` (explicit
  Dirichlet-series tail bound, locally derived; no such bound in the
  pinned build).
- **Phase 1c (left-side FE transport)** — DONE:
  `OnlineZetaFE.zetaFEtransport` + `OnlineZetaFE.zetaTailTransportLeft`
  — explicit bound for `‖ζ s‖` at `Re s < 0` via Mathlib's functional
  equation `ζ(1−s) = 2(2π)^{−s} Γ(s) cos(πs/2) ζ(s)`.
- **Phase 1c.1 (critical-line Gamma constants)** — DONE:
  `OnlineZetaGamma.gammaHalfItExact` —
  `‖Γ(1/2 + it)‖ = sqrt(π / cosh(π t))` (exactly, via Euler reflection
  + `Γ(conj s) = conj(Γ s)`), with decay corollary
  `gammaHalfItDecay`: `‖Γ(1/2 + it)‖ ≤ sqrt(2π) · e^{−π|t|/2}`.
  These are the constants the disk-count machinery uses to control the
  completed zeta factor on a circle about the first zero.
- **Phase 1d (left-region explicit Gamma bound)** — DONE
  (discovery 0508 = foundation; discovery 0509 = real-Gamma bound +
  region corollary):
  `formal/RhAttack/OnlineZetaGammaBound.lean` (green, 0 real warnings —
  one pre-existing `maxHeartbeats` style lint shared with the committed
  sibling modules):
  - `tPowExpTailBound (a t : ℝ) (ha : 0 ≤ a) (ht : 2a ≤ t) :
    t^a e^{-t} ≤ (2a)^a e^{-a} e^{-t/2}` — the pointwise engine for the
    real-Gamma tail, from `log u ≤ u − 1` at `u = t/(2a) ≥ 1` (the
    case `a = 0` handled separately via `0^0 = 1` and `e^{-t} ≤
    e^{-t/2}` for `t ≥ 0`).
  - `cGammaLeRealGammaRe {z : ℂ} (hz : 0 < z.re) :
    ‖Γ z‖ ≤ Γ(z.re)` — the complex-to-real reduction: Euler integral
    `Γ z = ∫₀^∞ e^{-x} x^{z−1} dx` (pinned Mathlib `Gamma_eq_integral`),
    `norm_integral_le_integral_norm`, and the pointwise identity
    `‖e^{-x}(x:ℂ)^{z−1}‖ = e^{-x} x^{z.re−1}` for `x > 0` via
    `cpow_def_of_ne_zero` + `ofReal_log` + `norm_exp` + `‖exp(Iu)‖ = 1`,
    with the a.e. integral equality through
    `integral_congr_ae` + `ae_restrict_iff'` over
    `volume.restrict (Ioi 0)`.
  - `expIoc1A` / `expNegHalfIoi` — the two elementary exponential
    integrals (FTC; the `Ioi` one via
    `intervalIntegral_tendsto_integral_Ioi` +
    `tendsto_nhds_unique`).
  - `gammaTailInteq (q : ℝ) (_hq : 0 < q) (A : ℝ) (hA : 1 ≤ A)` —
    the one-step integration-by-parts identity on `[1, A]`:
    `∫₁ᴬ e^{-t} t^q = e^{-1} − e^{-A}A^q + q ∫₁ᴬ e^{-t} t^{q−1}`.
  - `rpowIntervalIntegral (q : ℝ) (hq : −1 < q) (a b : ℝ) (ha : 0 < a)
    (hab : a ≤ b)` — `∫_a^b x^q = (b^{q+1} − a^{q+1})/(q+1)`.
  - `realGammaBound (p : ℝ) (A : ℝ) (hp : 1 ≤ p) (hA1 : 1 ≤ A)
    (hA2 : 2(p−1) ≤ A)` — the explicit real-Gamma upper bound
    `Γ p ≤ 1 + e^{-1} A^{p−1} + 2(2(p−1))^{p−1} e^{−(p−1)} e^{−A/2}`
    (integral split `0..1` + `1..A` + `A..∞`; `p = 1` case separate).
  - `cGammaBoundRe {z : ℂ} (hz : 1 ≤ z.re)` — the region corollary
    `‖Γ z‖ ≤` closed form in `z.re` alone (cutoff
    `A := max 1 (2(z.re−1))`), combining `cGammaLeRealGammaRe` +
    `realGammaBound`. This is the EXPLICIT computable bound for
    `‖Γ(1−s)‖` that `zetaTailTransportLeft` needs on the left arc of
    the disk circle. Phase 1d is COMPLETE; the module is green with
    0 warnings (the pre-existing unscoped-`maxHeartbeats` lint was
    removed — the Lean 4.33.1 default of 100000 heartbeats is
    already looser than the old 40000 cap).
- **Phase 2 (in-strip explicit engine)** — IN PROGRESS. Done so far:
  `OnlineZetaEta.etaIdentity` — for `Re s > 1`,
  `η(s) = (1 − 2^{1−s}) · ζ(s)` with `η(s) = Σ (−1)^{n−1} n^{−s}`
  (even/odd split of the Dirichlet series, `tsum_even_add_odd`, local
  `cpowMulRealNonneg` product law for `x, y ≥ 0` real bases and complex
  exponent).
  **Phase 2.1 (conditional convergence on `0 < Re s`) — DONE:**
  `OnlineZetaEta2` (green, no `sorry`/`admit`/axioms) —
  `abelSummation` (finite Abel/partial-summation identity, pure algebra),
  `etaDiffBound` (mean-value bound
  `‖n^{−s} − (n+1)^{−s}‖ ≤ ‖s‖ · n^{−(Re s + 1)}` for `0 < Re s`, `0 < n`,
  via `HasDerivAt.cpow_const` + `norm_sub_le_integral_of_norm_deriv_le_of_le`),
  `etaTailBound` (`‖P_M − P_N‖ ≤ (2 + ‖s‖/Re s) · N^{−Re s}` for
  `1 ≤ N ≤ M`, by Abel decomposition + integral test via
  `AntitoneOn.summable_of_integrableOn_Ioi` and
  `AntitoneOn.tsum_comp_add_le_integral` with the local
  `OnlineZeta` rpow facts), and `etaPartialSumsCauchy` — the eta partial
  sums form a `CauchySeq` for `0 < Re s` (the conditional-convergence
  witness needed before any `tsum` is defined in the strip).
  **Phase 2.2a (strip eta function, sequential limit) — DONE:**
  `OnlineZetaEta3` (green, no `sorry`/`admit`/axioms) —
  `etaStrip (s : ℂ) : ℂ := if 0 < s.re then atTop.limUnder (fun N ↦ etaPartial s N)
  else 0` — the strip eta function as the SEQUENTIAL limit of the partial
  sums (for `Re s > 1` this agrees with the tsum `etaSeries`, see below).
  KEY FORMAL FINDING: for `0 < Re s ≤ 1` the eta series is NOT `Summable`
  in the Mathlib sense — `Summable`/`∑'` is the unconditional Finset-net
  notion, and Riemann's rearrangement theorem makes that net non-Cauchy
  for conditionally convergent series (thinning the positive terms past
  any `N₀` makes it diverge; at `s = 1/2` the odd-index partial sums grow
  like `(1/2)·ln N`). So the strip eta value must be the `limUnder` of the
  ordinal-indexed partial sums, not a `∑'` tsum. Consequences:
  (a) `etaStripTendsto` — convergence for `0 < Re s` via
  `CauchySeq.tendsto_limUnder`; (b) `etaStripAgreesEtaSeries` — for
  `Re s > 1` (absolute convergence) the sequential limit equals the tsum
  `etaSeries`, so the Phase 2.0 identity `etaIdentity` applies to
  `etaStrip` on `Re s > 1` (proved with `HasSum.tendsto_sum_nat`,
  `tendsto_atTop_atTop_of_monotone`, `Filter.Tendsto.limUnder_eq`,
  `HasSum.tsum_eq`); (c) `etaStrip_of_nonpos_re` — inert `else` branch.
  **Phase 2.2b (local uniform convergence on balls) — DONE:**
  `OnlineZetaEta3` (green) — `etaPartialSumsUniformCauchyOn` /
  `etaPartialSumsUniformOn`: for `0 < s₀.re`, the eta partial sums are
  uniformly Cauchy (hence converge uniformly) on
  `Metric.ball s₀ (s₀.re / 2)`, from `etaTailBound` with the radius bound
  `r < s.re` on the ball (`ballReStrict`).
  **Phase 2.2c (analyticity + strip identity) — DONE:**
  `OnlineZetaEta4` (green, no `sorry`/`admit`/axioms) —
  (a) `etaPartialDifferentiableOn` — each partial sum
  `etaPartial · N` is differentiable on `0 < Re s` (termwise, via
  `OnlineZetaEta2.etaTermDifferentiableOn` + `DifferentiableOn.fun_sum`);
  (b) `etaPartialTendstoLocallyUniformlyOn` + `etaStripDifferentiableOn`
  + `etaStripAnalyticOnNhd` — `etaStrip` is differentiable, hence
  analytic, on `U = {s : 0 < s.re, s ≠ 1}` (Weierstrass route via
  `TendstoLocallyUniformlyOn.differentiableOn` +
  `analyticOnNhd_iff_differentiableOn`);
  (c) `etaZetaFunAnalyticOnNhd` — `s ↦ (1 − 2^{1−s}) · ζ(s)` is analytic
  on `U` (`differentiable_twoPow` via `differentiable_const_cpow_of_neZero`,
  `analyticOn_riemannZeta` on `{1}ᶜ`, product rule);
  (d) `isPathConnected_reGEOneSdiffOne`,
  `isPathConnected_reBandSdiffOne`, `isPathConnected_isPreconnected`,
  `isPreconnected_U` — `U` is preconnected (straight segments from `2` in
  `{1 ≤ Re s}` and from `1/2` in the band `{0 < Re s ≤ 1}`, glued at
  `1 + i`, the segment arithmetic in `hleg` done in `re`/`im` coordinates
  with `field_simp` + `div_lt_one`/`one_lt_div`);
  (e) `etaFreqEq` — the identity holds frequently at `2` in `𝓝[≠] 2`
  (punctured-neighborhood filter, `NeBot` via `inf_eq_bot_iff` + a
  ball-point argument, `frequently_iff_neBot`);
  (f) **`etaIdentityStrip` — for `0 < Re s` and `s ≠ 1`,
  `etaStrip s = (1 − 2^{1−s}) · ζ(s)`** — the Phase 2.0 identity
  extended to the whole strip `0 < Re s` (except `s = 1`) by the identity
  theorem `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`.
  **Phase 2.3 (explicit evaluation/truncation half) — DONE, green
  (discovery 0503).** New module
  `formal/RhAttack/OnlineZetaEta5.lean` is fully green: 820 lines, 15
  theorems, 0 `sorry` / 0 `admit` / 0 axiom. Section 3 delivers
  `etaIntegral_eq_Gamma_etaSeries` (at `1 < Re s`, the kernel's Mellin
  transform equals `Gamma(s) · etaSeries s`, Fubini via
  `hasSum_integral_of_summable_integral_norm`) and Section 4 delivers
  `etaStripTruncationBound` (explicit `N^{-Re s}` tail bound on all
  `0 < Re s`). The draft's error ledger is superseded by the verified
  fix list in discovery 0503; the original draft remains preserved at
  `tmp/OnlineZetaEta5-draft-sections34.lean`.

  **Section 1 (kernel + Mellin transform) — DONE, green:**
  `etaKernel t := 1/(e^t+1)`, `etaKernelC t := (etaKernel t : ℂ)`,
  `etaIntegral s := mellin etaKernelC s`.
  `etaKernel_continuousOn`, `etaKernel_locInt`,
  `etaKernel_Oexp : etaKernelC =O[atTop] exp(-·)`,
  `etaKernel_O1 : etaKernelC =O[𝓝[>] 0] const 1`,
  `etaIntegral_convergent` (Mellin convergence for `0 < Re s` via
  `mellinConvergent_of_isBigO_rpow_exp`),
  `etaIntegral_differentiableAt` (holomorphic at every `0 < Re s` via
  `mellin_differentiableAt_of_isBigO_rpow_exp`).

  **Section 2 (Laplace building block) — DONE, green:**
  `mellin_expNeg_eq_GammaIntegral` (`mellin (exp(-·)) s =
  Complex.GammaIntegral s`) and
  `laplace_n (s) (hs : 0 < s.re) (n) (hn : 0 < n) : ∫₀^∞ t^{s-1}
  e^{-nt} dt = Complex.Gamma s · (n:ℂ)^{-s}` (Mellin scaling
  `mellin_comp_mul_left` + `Complex.Gamma_eq_integral`).

  **Section 3 (Fubini step at `1 < Re s`) — DONE, green:**
  `etaKernelCcpow_integrableOn_Ioi` (domination bound on the
  cpow-lifted kernel), `tsumAltExp` (pointwise kernel expansion
  `1/(e^t+1) = ∑' n, ...` as a geometric series at `x = e^{-t}`,
  `‖x‖ < 1`), `laplaceTermNormIntegral`
  (`∫ ‖laplaceTerm s n‖ = Γ(Re s)·n^{−Re s}` for `n ≥ 1`, `0` for
  `n = 0`, via `Real.integral_rpow_mul_exp_neg_mul_Ioi` with
  `a = 1`, `b = n`), `laplaceTermIntegral`
  (`∫ laplaceTerm s n = Γ(s)·(n:ℂ)^{-s}`, indicator form +
  `integral_smul` + `laplace_n`), `laplaceTermNormSummable` (via
  `Real.summable_nat_rpow` at exponent `−Re s < −1`),
  `laplaceTerm_integrable` (`integrable_indicator_iff` +
  `MellinConvergent.comp_mul_left` scaling of the `exp(-·)` base +
  `const_smul`), and `etaIntegral_eq_Gamma_etaSeries` (Fubini via
  `hasSum_integral_of_summable_integral_norm` + `tsum_mul_left` +
  `Complex.cpow_neg` for `(n:ℂ)^{-s} = 1/(n:ℂ)^s`).

  **Section 4 (explicit truncation bound, all `0 < Re s`) — DONE,
  green:** `etaStripTruncationBound (hs : 0 < s.re) (N) (hN : 1 ≤ N) :
  ‖etaStrip s − etaPartial s N‖ ≤ (2 + ‖s‖/s.re) · (N:ℝ)^{-s.re}`
  (Phase 2.1 `etaTailBound` + `etaStripTendsto` + `Tendsto.sub_const`
  + `continuous_norm`, then by_contra + gap/2 ball: a limit-distance
  exceeding the eventual bound `B` would put all sufficiently large
  partial sums inside a radius-`gap/2` ball of the limit, contradicting
  the eventual `B`-bound, via `Filter.eventually_atTop.mp` +
  `Metric.mem_ball`).

  **Phase 2.3 handoff (exact error ledger at pause) — SUPERSEDED by
  discovery 0503.** The ledger below is the historical record of the
  draft's first failed build (discovery 0501). The green build (0503)
  shows which fixes actually landed and which names did not exist in
  this pinned Mathlib (in particular
  `Real.integral_rpow_mul_exp_neg_mul_Ioi` replaced the drafted
  `integral_rpow_mul_exp_neg_mul_rpow`, and `ContinuousOn.cpow`
  replaced `ContinuousOn.const_cpow`). Original ledger — the draft
  failed its first full build with these localized errors (fixes
  identified):
  1. `Complex.GammaIntegral_convergent` takes `s` IMPLICIT: use
     `Complex.GammaIntegral_convergent hs`, not `(s hs)`.
  2. `tsum_smul` does NOT exist in this Mathlib. Use
     `Summable.tsum_mul_left (a) (hf : Summable f L) : ∑' i, a * f i =
     a * ∑' i, f i` (Mathlib/Topology/Algebra/InfiniteSum/Ring.lean:55)
     after a pointwise `smul_eq_mul` bridge, or `congr_arg (fun F =>
     ∑' n, F n)` + pointwise equality (no summability needed).
  3. The bare root name `AEStronglyMeasurable` fails elaboration; use
     `MeasureTheory.AEStronglyMeasurable` (or `open MeasureTheory`).
     `MeasurableOn` no longer exists in this Mathlib version — use
     `aestronglyMeasurable_indicator_iff` (root name, exposed) +
     `ContinuousOn.aestronglyMeasurable` (IntegrableOn.lean:760,
     restricted-measure form) for "continuous on the set" measurability.
  4. Verified usable lemmas: `summable_geometric_iff_norm_lt_one`,
     `tsum_geometric_of_norm_lt_one`, `tsum_add`, `tsum_zero`,
     `tsum_congr`, `tsum_coe_ne_top_iff_summable` (ENNReal),
     `summable_nat_rpow {p} : Summable (fun n => (n:ℝ)^p) ↔ p < -1`,
     `integral_rpow_mul_exp_neg_mul_rpow` (MeasureTheory/Integral/
     Gamma.lean: `∫₀^∞ x^q e^{-b x^p} = b^{-(q+1)/p} (1/p) Γ((q+1)/p)`
     with `0 < p`, `-1 < q`, `0 < b`), `Real.Gamma_eq_integral`,
     `integral_indicator`, `integral_const_mul`, `setIntegral_congr`,
     `IntegrableOn.congr_fun`, `HasFiniteIntegral.mono`,
     `norm_cpow_eq_rpow_re_of_pos`, `Real.norm_eq_abs`,
     `Real.cpow_neg`/`Complex.cpow_neg`, `Real.one_rpow`,
     `Complex.GammaIntegral_convergent` (both ℝ and ℂ forms),
     `Real.GammaIntegral_convergent`, `ContinuousOn.const_cpow`,
     `Tendsto.sub_const`, `Filter.eventually_atTop`,
     `abs_lt.mp`, `Complex.norm_add_le'`.
  5. `norm_cpow_ofNat` and `norm_cpow_eq_rpow_re_of_pos` verified for
     the norm identities; `Real.exp_neg_lt_one` for `e^{-t} < 1`.

  **Phase 2.3.2 — DONE (discovery 0505).**
  `formal/RhAttack/OnlineZetaEta6.lean` (36 theorems/defs, green):
  the Euler-transformed η-series with explicit Δ^k terms and a
  2^{-K} remainder, built on the green Phase 2.3 module
  (`OnlineZetaEta5.lean`). Key results:
  - `deltaEta s k = ∑_{j<k+1} (-1)^j C(k,j) (j+1)^{-s}` (the Δ^k
    terms), `etaEuler s K = ∑_{k<K} 2^{-(k+1)} Δ^k a_1`.
  - Kernel split
    `x/(1+x) = x · ∑_{k<K} (1-x)^k/2^{k+1} + 2^{-K} x(1-x)^K/(1+x)`
    with `x = e^{-t}` (`etaKernel_split`), integrability of both pieces
    (`eulerKernelPart_integrableOn`, `etaRemKernel_integrableOn`).
  - Fubini identity
    `etaIntegral = Γ · etaEuler + etaRemK`
    (`etaIntegral_eq_Gamma_etaEuler_plus_rem`).
  - Remainder bound
    `‖etaRemK s K‖ ≤ 2^{-K} (1/(Re s + K) + e^{-1})`
    (`etaRemK_norm_bound`).
  - **Engine theorem** (`etaEuler_engine_bound`), for `0 < Re s ≤ 1`
    and `1 - 2^{1-s} ≠ 0`:
    `‖ζ(s) - etaEuler(s,K)/(1-2^{1-s})‖ ≤
     2^{-K} (1/(Re s + K) + e^{-1}) / (‖Γ(s)‖ ·
     ‖1 - 2^{1-s}‖)` — the explicit 2^{-K} error the Phase 3
    disk count consumes.
  House rules held: `lake build RhAttack.OnlineZetaEta6` 0 errors,
  full `lake build` green (17454 jobs), `sorry`/`admit`/axioms = 0.

  **Phase 1d increment 2 — DONE (discovery 0509).** Explicit
  real-Gamma bound + region corollary in
  `OnlineZetaGammaBound.lean`: `realGammaBound (p) (A) (hp : 1 ≤ p)
  (hA1 : 1 ≤ A) (hA2 : 2(p−1) ≤ A)` : `Γ p ≤ 1 + e^{-1} A^{p−1} +
  2(2(p−1))^{p−1} e^{−(p−1)} e^{−A/2}` (integral split `0..1` + `1..A`
  + `A..∞`; IBP on `[1,A]`; tail via `tPowExpTailBound` +
  `∫_A^∞ e^{-t/2} = 2e^{-A/2}`; the `p = 1` case separate) and
  `cGammaBoundRe {z} (hz : 1 ≤ z.re)` — the closed-form bound for
  `‖Γ z‖` in `z.re` alone (cutoff `A := max 1 (2(z.re−1))`).
  Supporting lemmas: `expIoc1A`, `expNegHalfIoi`, `gammaTailInteq`,
  `rpowIntervalIntegral`. Module green, 0 errors 0 warnings.

  **Next:** the disk-count program, now that its ENGINE is done
  (Phase 0.5 `countZerosDisk`, discovery 0507): Phase 1 (explicit ζ
  evaluation lemmas feeding the engine — **increment 1 DONE, discovery
  0510**: the concrete disk geometry module
  `formal/RhAttack/OnlineZetaDiskGeom.lean` fixes `T0 := 707/50`,
  `C := 1/2 + 7.07·I`, `R := sqrt(1/4 + 7.07²) + 1/100` and proves the
  strip-slice ⊂ disk containment, the `Re s ∈ (−6.6, 7.6)` /
  `Im s < T0 + 3/100` / `Im s > −1` ranges, and the N3 band width
  `3/100`);

  **Phase 1 increment 2 — DONE (discovery 0511).** First explicit ζ
  evaluation arc on the disk circle, `Re s > 1` Dirichlet side:
  `formal/RhAttack/OnlineZetaEta7.lean` proves
  `etaRemK_norm_bound_right (hs : 1 < s.re) (K : ℕ)` — the
  Phase 2.3.2 Euler-transform remainder
  `‖etaRemK s K‖ ≤ 2^{-K}·(1/(Re s + K) + (2·Re s)^{Re s−1} e^{−1}
  + 2 (2·Re s)^{Re s−1} e^{−2 Re s})`, via the piecewise majorant
  `t^{σ+K−1}` on `(0,1]`, `(2σ)^{σ−1} e^{−t}` on `(1,2σ)`,
  `(2σ)^{σ−1} e^{−σ} e^{−t/2}` on `[2σ,∞)` (σ := Re s > 1) and the
  explicit integral `1/(σ+K) + (2σ)^{σ−1} e^{−1} + 2 (2σ)^{σ−1}
  e^{−2σ}`. On the `Re s > 1` arc this makes `ζ(s)` = finite explicit
  sum − bounded remainder, feeding N2 via the
  `|ζ(s)| ≥ |partial sum| − tail` separation. Module green, 0 errors
  0 warnings.

  **Phase 1 increment 3 — PARTIAL (discovery 0515, commit 90f98b0):**
  the `Re s ≥ 9/5` slice is closed by
  `formal/RhAttack/OnlineZetaNonvanishing.lean` —
  `zeta_norm_lower_re95 (hs : 9/5 ≤ s.re) : ‖riemannZeta s‖ ≥
  18101/170000` plus the corollary `riemannZeta_nonzero_re95` — via a
  direct Euler-tsum route (Mathlib `zeta_eq_tsum_one_div_nat_cpow`,
  split at 12, certified 10-term block `≤ 7097/10000` by exact integer
  arithmetic `m^9·a^5 ≥ b^5`, antitone real tail
  `11^{1−σ}/(σ−1) ≤ 25/136`, reverse triangle). CORRECTION TO THE
  RECORD: `9/5 > 1`, so this slice lies strictly RIGHT of the critical
  line — a pure analytic estimate, NOT critical-strip territory (the
  90f98b0 commit message's "inside the critical strip" phrasing was
  wrong; the module header and 0515 are correct). On the disk circle it
  covers the rightmost arc (`Re s ≥ 1.8`; the circle's `Re s` ranges
  roughly `(−6.57, 7.57)`). REMAINING for increment 3: the arc
  `0 < Re s ≤ 9/5` (including the critical-line region — via the
  Phase 2.3.2 `etaEuler_engine_bound` + `(1−2^{1−s})^{−1}`
  normalization on `0 < Re s ≤ 1`, and the increment 2
  Euler/Dirichlet separation on the `Re s > 1` part of that arc as
  needed), giving N2 together with increment 4's left arc, then N1
  (disk count = 1) + N3 (annulus band nonvanishing), then
  **Assembly**: `#S(T0) = 1` + orbit argument
  (`ZetaConcrete.zetaSliceSubsingletonOnLine`) discharge `honline`.

  **Phase 1 increment 4 — DONE (discovery 0516):** the LEFT arc
  `Re s ≤ 0` of the disk circle is closed by
  `formal/RhAttack/OnlineZetaCircleLeft.lean`: `sphere_ne_zero` (0 is
  strictly inside), `sphere_left_arc_off_even_negative_integers` (no
  negative even integer `-2k` lies on the circle: `k = 0` strictly
  inside; `k ≥ 1` gives `dist ≥ sqrt((5/2)^2 + T02^2) > R` by exact
  rational computation), and the arc theorem
  `zeta_nonzero_circle_left (hs : s ∈ sphere C R) (hσ : s.re ≤ 0) :
  riemannZeta s ≠ 0` — route: Mathlib `riemannZeta_one_sub` at `1−s`
  (no need for the repo's own `OnlineZetaFE` transport here), every
  factor nonzero (`cpow_ne_zero_iff`, `Complex.Gamma_ne_zero`,
  `riemannZeta_ne_zero_of_one_le_re` at `(1−s).re ≥ 1`), and the cos
  factor's zeros `1−s = 2k+1` (i.e. `s = −2k`) excluded by the
two circle-geometry lemmas above. Module green, 0 errors 0 warnings;
  full tree 17454 jobs green. Circle coverage now: `Re s ≥ 9/5`
  (increment 3) ∪ `Re s ≤ 0` (increment 4); the middle arc
  `0 < Re s < 9/5` remains for the eta-transform engine.

  **Phase 1 increment 5a — DONE (discovery 0517):** the explicit Gamma
  lower bound on the band, a prerequisite for making the eta-engine
  error term's `1/‖Γ s‖` factor explicit on the arc `0 < Re s ≤ 1`.
  `formal/RhAttack/OnlineZetaGammaLower.lean` proves
  `norm_Gamma_lower_band (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1)
  (ht : |s.im| ≤ 3/100) : ‖Complex.Gamma s‖ > 2/5` in three parts:
  **(A)** `real_Gamma_ge_seven_twelfths : Real.Gamma a ≥ 7/12` for
  `1 ≤ a ≤ 2`, via `Real.Gamma_eq_integral` split over `(0,1] ∪ (1,∞)`
  — on `(0,1]` the cubic alternating bound `exp(-t) ≥ 1 − t + t²/2 − t³/6`
  (from `R s = (1−s+s²/2−s³/6)·exp s`, `R' = −s³ exp s/6 ≤ 0`, `R 0 = 1`,
  antitone on `[0,t]`) gives `∫ ≥ 1/4`; on `(1,∞)`, `t^(a−1) ≥ 1` so
  `∫ ≥ exp(−1) ≥ 1/3`. **(B)** `norm_Gamma_add_it_sub_real_Gamma_le :
  ‖Γ((σ+1)+it) − Γ(σ+1)‖ ≤ 9/50` for `0 < σ ≤ 1`, `|t| ≤ 3/100`, from the
  integral difference `∫₀^∞ e^{-x} x^σ (x^{it} − 1) dx` (local
  `setIntegral_sub_Ioi` + `Complex.cpow_add`) with `‖x^{it} − 1‖ ≤
  |t·log x|`, split at 1: on `(0,1]`, `−log x ≤ 2 x^{−1/2}` majorizes the
  integrand by `|t|·2 x^{σ−1/2}` whose integral is `≤ 4|t|` (`integral_rpow`);
  on `(1,∞)`, `x^σ log x ≤ x²` and `∫ x² e^{-x} = Γ 3 = 2` give `≤ 2|t|`;
  total `6|t| ≤ 9/50`. The norm integrand's integrability is free (the
  product integrand is the difference of the two Gamma integrands, so
  `Integrable.norm` + `IntegrableOn.mono_set` supply it). **(C)** the
  recurrence `Γ(s+1) = s Γ(s)` (`Complex.Gamma_add_one`) gives `‖Γ s‖ ≥
  (7/12 − 9/50)/‖s‖ = (121/300)/‖s‖ ≥ (121/300)/(2001/2000) > 2/5`, using
  `norm_le_two_thousand_one : ‖s‖ ≤ 2001/2000` on the band. Module green,
  0 errors 0 warnings; full tree 17454 jobs green. NO RH CLAIM: a pure
  analytic estimate for `‖Γ s‖` on a compact band.

  **Phase 1 increment 5b — DONE (discovery 0518):** ζ nonvanishing on the lower
  band, the first concrete piece of the middle arc `0 < Re s < 9/5`.
  `formal/RhAttack/OnlineZetaBandNonzero.lean` proves `zeta_nonzero_band (hs :
  0 < s.re) (hσ : s.re ≤ 1) (ht : |s.im| ≤ 3/100) (hden : 1 - (2:ℂ)^(1-s) ≠ 0)
  : riemannZeta s ≠ 0` via the Euler-transformed eta engine at **K = 3**
  (`OnlineZetaEta6.etaEuler_engine_bound`) plus the increment-5a Gamma bound.
  **Why K = 3 (not the K = 1 of the design note):** the K-term separation needs
  `‖etaEuler s K‖ > 2^{-K}(1/(σ+K)+e^{-1})/‖Γ s‖`; at K = 1 this demands `‖Γ s
  ‖ > 1/(σ+1)+e^{-1} ∈ (0.87,1.37)`, beyond the proved `‖Γ s‖ > 2/5`, but at
  K = 3 the explicit `etaEuler s 3 = 7/8 − (1/2)/2^s + (1/8)/3^s` gives `‖etaEuler
  s 3‖ ≥ 1/4` (reverse triangle, `|2^{-s}| = 2^{-σ} ≤ 1`, `|3^{-s}| ≤ 1`), so
  the separation only needs `‖Γ s‖ > (1/2)(1/3+e^{-1}) = 0.3506 < 2/5`, i.e.
  `e > 15/7`. **Route:** (1) `etaEuler_three` evaluates the K = 3 partial sum
  (`simp [etaEuler, deltaEta, Finset.sum_range_succ]; ring`); (2)
  `etaEuler_three_norm_ge : ‖etaEuler s 3‖ ≥ 1/4` via
  `Complex.norm_cpow_eq_rpow_re_of_pos` (`‖(2:ℂ)^s‖ = 2^σ`) + `div_le_self`;
  (3) by contradiction, clear the positive denominator `‖1−2^{1−s}‖·‖Γ s‖`
  (`field_simp`) to force `‖Γ s‖ ≤ (1/2)(1/(σ+3)+e^{-1})`, contradicting `‖Γ s
  ‖ > 2/5` via `band_sep` and `exp_neg_one_lt : e^{-1} < 7/15` (from
  `Real.exp_one_gt_d9`). Module green, 0 errors 0 warnings; full tree 17454
  jobs green; `#print axioms` = `[propext, Classical.choice, Quot.sound]`. NO
  RH CLAIM: a pure arc-wise nonvanishing estimate. The middle arc's remaining
  piece is the UPPER band (`Im s ≈ 14.15…14.168`, where `‖Γ s‖ ≈ 5e−10`), which
  forces a larger K — the Phase 3 numerical-certification core.

  **Phase 1 increment 5c — DONE (discovery 0519):** the reusable eta-engine
  separation template — the analytic core turning the eta engine into a
  nonvanishing criterion for ANY truncation order `K`.
  `formal/RhAttack/OnlineZetaEtaSeparation.lean` proves
  `zeta_nonzero_of_eta_separation` (multiplicative: `0 < s.re → s.re ≤ 1 →
  1 − 2^{1−s} ≠ 0 → (2:ℝ)^K * ‖etaEuler s K‖ * ‖Γ s‖ > 1/(s.re + K) + e^{-1} →
  riemannZeta s ≠ 0`) and the divisive variant
  `zeta_nonzero_of_eta_separation_div`. **Route:** set `ζ s = 0` in
  `etaEuler_engine_bound`, clear the positive denominators `‖1−2^{1−s}‖·‖Γ s‖`
  (`field_simp`), multiply by `2^K` cancelling `2^K·(1/2)^K = 1` (`mul_pow`),
  contradicting the separation hypothesis. **Why:** the middle arc
  `{0 < Re s ≤ 1} ∩ circle` splits into the lower band (`|Im s| ≤ 3/100`, closed
  by 5b at K=3) and the UPPER band (`Im s ≈ 14.150…14.1676`, just above the first
  critical-line zero `14.1347251417` — the design note's `14.1746` figure is
  wrong); there `‖Γ s‖` is tiny (min ≈ 1.49e−10), so K=3 fails. Numerical study
  (mpmath): the separation margin is negative at K=30 (−1.07), first positive at
  K=34 (+0.019), comfortable at K=40 (+0.061), saturating at `|η s| ≈ 0.062`; so
  the upper band instantiates this template at **K=40**, reducing to two numeric
  side-conditions (a Gamma lower bound at height ≈14 — a Stirling-type local-lemma
  project, since Mathlib's Stirling is for `n!` only — plus a stable certification
  of `‖etaEuler s 40‖ ≥ c_E` on the band). Module green, 0 errors 0 warnings; full
  tree 17454 jobs green; `#print axioms` = `[propext, Classical.choice,
  Quot.sound]`. NO RH CLAIM: a pure analytic separation criterion. (Pre-existing
  unused-tactic warnings in the unmodified `OnlineZetaEta6.lean`/`W2SAtZeros.lean`
  are repo-wide and deferred to a dedicated hygiene pass.)

  **Phase 1 increment 5d — DONE (discovery 0520):** the Gamma lower bound on the
  UPPER band — first of the two side-conditions the separation template needs
  there. `formal/RhAttack/OnlineZetaGammaUpperBand.lean` proves
  `norm_Gamma_upper_band : 0 < s.re → s.re ≤ 1 → 1414/100 ≤ s.im → s.im ≤ 709/50
  → ‖Complex.Gamma s‖ > 41/10^15` (the box `[14.14, 14.18]` contains the true
  band `[14.150025, 14.167658]` with ≥ 0.01 clearance per side). **Route:**
  Euler reflection `Complex.Gamma_mul_Gamma_one_sub` gives
  `‖Γ s‖·‖Γ(1−s)‖·‖sin(π s)‖ = π`; a 14-step recurrence bounds
  `‖Γ(1−s)‖ ≤ 14!/(1414/100)^14` (via `cGammaLeRealGammaRe`,
  `Real.convexOn_Gamma`, `Real.Gamma_nat_eq_factorial`); the sine bound
  `‖sin(π s)‖ ≤ (2.7182818286^44·(867/500)+1)/2` comes from the definition of
  `Complex.sin`, `Real.pi_lt_d4`, `Real.exp_one_lt_d9`, and the exact 20th-power
  certificate `e^{11/20} < 867/500` (i.e. `(e^1)^{11} = 59874.14… < 60392.34… =
  (867/500)^{20}`); combination plus a `norm_num` comparison on exact rationals
  (independently verified with Python `Fraction` arithmetic; final margin 0.75%).
  The true min of `‖Γ‖` on the band is ≈ 1.48e−10, so the proved bound leaves a
  >3000× margin against the truth. **K-SHIFT:** with the proved Gamma bound the
  0519 K=40 plan is unachievable (it would need `‖etaEuler s 40‖ > 8.7`, while
  the true value is ≈ 0.0635; a sharper Weierstrass-product Gamma bound ≥ 5.7e−12
  would be required and is not attempted). At **K=50** with `‖etaEuler s 50‖ ≥
  1/100` the separation closes: `2^50·(1/100)·4.1e−14 ≈ 0.4616 > 1/50 + e^{−1} ≈
  0.38788` (19% margin) — and the larger K *loosens* the etaEuler certification
  precision needed (~2 digits instead of 3). Module green, 0 errors 0 warnings;
  full tree 17454 jobs green; `#print axioms` = `[propext, Classical.choice,
  Quot.sound]`. NO RH CLAIM: a pure Gamma estimate on a compact band.

  **Phase 1 increment 5e (part 1) — DONE (discovery 0521):** the binomial
  (collapsed-Euler) form of `etaEuler` — the structural key to the upper-band
  etaEuler lower bound. `formal/RhAttack/OnlineZetaEtaUpperBand.lean` proves
  `etaEuler_eq_sum_binom : etaEuler s K = ∑_{j<K} (−1)^j·c_j(K)·(j+1)^{−s}`
  with `c_j(K) = ∑_{k=j}^{K−1} C(k,j)·2^{−(k+1)} ∈ [0,1]` (exact dyadic
  rationals, `etaBinomCoeff`), plus the re/im decomposition `cpow_neg_re/im`.
  **Why:** the raw `deltaEta` double sum has 2^K-scale alternating binomials
  (hopeless to certify at K=50); the collapsed form has O(1) coefficients —
  certification needs ~4 digits per term instead of ~17. Numerical study
  (mpmath): identity verified to 2.7e−50; min `‖etaEuler s 50‖` = 0.062 on the
  true band (6.2× margin over 1/100); eight σ-slices of `[14.15,14.17]×[0,1]`
  on each of which `Re` or `Im` is sign-definite with magnitude ≥ 1/50
  (critical slice σ ∈ [0.45,0.55]: `im ≥ 0.0209`); the separation closes at
  K=50 on exact rationals: `2^50·(1/100)·41/10^15 = 0.4616 > 0.3879 =
  1/50+e^{−1}` (19% margin). Module green, 0 errors 0 warnings; full tree
  17454 jobs green; `#print axioms` = `[propext, Classical.choice,
  Quot.sound]`. **Part 2 in progress:** the numeric certificate (certified
  prime-log bounds + Taylor/range-reduction cos/sin intervals + slice assembly
  + instantiation of the separation template at K=50). NO RH CLAIM: an
  algebraic re-association of a finite sum.

  **Phase 1 increment 5e (part 2) — IN PROGRESS (foundation landed):** the
  numeric certificate for `‖etaEuler s 50‖ ≥ 1/100` on the disk-circle upper
  arc. *Cover (mpmath 60 dps, `scripts/rh/cert5e2_gen.py`):* a unified greedy
  σ-cover of `[0,1]` into **N=39** pieces (roles re−/im+/re+ = 17/9/13) on
  which a single component of `etaEuler s 50` clears `THR = 1/100` with
  `SAFETY = 1/2000`; min certified clearance 0.0085. Per-term enclosures:
  `e^{−σL}` via `Real.exp_bound` at `−qmid/4` (n=12) + 4th power + window
  factors; `cos/sin(τL)` via angle addition about a *global* per-j center
  `c_j = τ(1/2)·L̄_j` with certified `±eps` and `Real.cos_bound`/`sin_bound`.
  *Five Lean mechanisms validated at the pin* (scratch, all compile, no
  sorry): (M1) prime log via `Real.abs_log_sub_add_sum_range_le` +
  `log_two_near_10`; (M2) `Real.exp_bound` (RHS in division form) + `exp_add`
  chain + `gcongr` for the 4th power (`pow_le_pow_left` is gone at v4.33.1);
  (M3a) the crux — exact rational `.re` of the range-12 complex partial sum by
  `norm_num` (`exp_bound` at n=12 sums `range 12`, off-by-one trap); (M3b/M4)
  range reduction `cos/sin(u+qπ)` via `*_add_int_mul_two_pi` + `*_add_pi`,
  case C through `sin/cos_pi_div_two_sub`. *Foundation module landed:*
  `formal/RhAttack/OnlineZetaArcCertBase.lean` proves `log m ∈ [lo,hi]` (exact
  `Set.Icc`, gen5e2 rationals) for every `m ∈ [2,51]` — Mathlib constants for
  2/3/5, Mercator series at a 7-smooth `m0` for primes 7…47, factorization
  peeling (`log_mul`/`log_pow`) for composites; 62 theorems, in-tree build
  green (8706 jobs), 0 sorry/admit/axioms. Generators preserved under
  `scripts/rh/cert5e2_{gen,emit}.py` (the emitted module is byte-identical on
  regeneration). *Center-eval layer landed (0522):*
  `formal/RhAttack/OnlineZetaArcCenters.lean` proves
  `|cos(ĉ_j) − Ccos_j| ≤ EC_j ∧ |sin(ĉ_j) − Csin_j| ≤ EC_j` for all 49 global
  centers `ĉ_j = k/113` — each via a **π/2 reduction** (period `355/226`,
  keeping the Taylor argument `|t| ≤ 0.785 ≤ 1` so `Complex.exp_bound` applies;
  a π-reduction was impossible since it leaves `|t| ≤ 1.571 > 1` and the pin has
  no general-`|x|` exp/cos Taylor remainder), range-12 complex partial sums by
  `norm_num`, `q mod 4` reduction via `cos/sin_add_int_mul_two_pi` +
  `cos/sin_add_pi` + `cos/sin_add_pi_div_two`, and the `355/226`-vs-`π/2` shift
  absorbed by `abs_cos/sin_sub_sin_le` + `pi_gt/lt_d20`; 49 theorems, in-tree
  build green (8706 jobs), 0 sorry/admit/axioms, generator
  `scripts/rh/cert5e2_centers.py` reproduces byte-identically.
- **Phase 1 increment 5e (part 2) — per-piece/per-term certificates LANDED
  (discovery 0523):** the certified numeric layer of the upper-band etaEuler
  lower bound `‖etaEuler s 50‖ ≥ 1/100`. `formal/RhAttack/OnlineZetaArcPieceBase.lean`
  (namespace `OnlineZetaArcPiece`) packages the reusable interval-arithmetic
  mechanisms — `mul/add/sub/sum_mem_Icc`, the `cos_quad_mem_Icc` /
  `sin_quad_mem_Icc` quadratic enclosures (`Real.cos_bound`/`sin_bound` at
  `M ≤ 1/4`), and the fat exp window `exp_window_mem_Icc` (`Real.exp_bound` at
  `−qmid/4`, n=12, + 4th power + `e^{4d}` window factors) — plus the shipped
  term shapes `sreTerm`/`simTerm` built from `OnlineZetaEtaUpperBand.etaBinomCoeff j 50`.
  On top of it `scripts/rh/cert5e2_emit_pieces.py` generates the **39** modules
  `OnlineZetaArcPiece00..38` (one per σ-piece of the unified greedy cover of
  `[0,1]`, roles re−/im+/re+ = 17/9/13), each proving the 49 per-term
  `exp`/`cos`/`sin` enclosures (j=1..49; the j=0 term collapses via `log 1 = 0`)
  and folding them via `sum_mem_Icc` into the piece theorem certifying
  `|component of etaEuler s 50| ≥ 1/100 + 1/2000 = 0.0105` on the piece × arc
  slice (min certified clearance 0.00767, max width 2.4276). All constants are
  exact `Fraction`s from `scripts/rh/cert5e2_pieces.py` (centers from
  `cert5e2_centers.center_data`, log brackets from `cert5e2_gen.LB`, 40-digit
  outward τ brackets, angle enclosures with `M < 1/4`, exp window via the 1e-4
  z-grid with `e^{4δ}` widening); Lean only replays `norm_num`/`linarith`.
  All 39 build green by name (8723 jobs each), 0 errors / 0 warnings / 0
  sorry/admit/axiom; full tree 17454 jobs green. *Remaining after part 2
  (landed in part 3, see below):* the
  main theorem `norm_etaEuler_arc : ‖etaEuler s 50‖ ≥ 1/100` on the band
  (bridge `etaEuler_eq_sum_binom` + `Complex.re_sum/im_sum` + `cpow_neg_re/im`
  + `Complex.cpow_neg` to the `sreTerm`/`simTerm` sums, case analysis over the
  39 pieces; the piece τ-bracket `[tlo,thi]` is a tight outward bracket of
  `τ([sa,sb])`, NOT the full box `[14.14,14.18]`, so the arc hypothesis enters
  through the circle equation), a sharper `exp(−1) < 3679/10000` certificate
  (5b's `exp_neg_one_lt : e⁻¹ < 7/15 ≈ 0.467` is too loose — K=50 separation
  needs `e⁻¹ < 0.4416`), the `hden : 1 − 2^{1−s} ≠ 0` π-bound certificate
  (`t·ln2 ∈ [9.80,9.83]` contains no multiple of `2π`), and the separation
  instantiation at K=50 → `zeta_nonzero_upper_band`. NO RH CLAIM: certified
  real-analysis bookkeeping on exact rationals.
- **Phase 1 increment 5e (part 3) — main arc module LANDED (discovery 0524):**
  `formal/RhAttack/OnlineZetaArcMain.lean` (namespace `OnlineZetaArcMain`,
  2158 lines, generated by `scripts/rh/cert5e2_emit_arcmain.py`) proves
  `norm_etaEuler_arc : ‖etaEuler s 50‖ ≥ 1/100` and
  `zeta_nonzero_upper_band : riemannZeta s ≠ 0` for `s` on the circle
  `|s − (1/2 + 707/100 I)| = (√502349 + 1)/100` with `0 < Re s ≤ 1` and
  `T0 = 707/50 ≤ Im s`. Assembly: exact circle-geometry consequences
  (`sphere_sq` via `Complex.sq_norm`/`normSq_apply`, `sphere_im_eq`,
  `im_le_709_50`, `im_lt_1417_100`); 39 τ-membership lemmas `tau_mem_i`
  (type A/B factored sign analysis + the exact `qd_le`/`qd_ge` squared checks
  against `502349/25000000`); the component bridge `etaEuler_re`/`etaEuler_im`
  (`etaEuler_eq_sum_binom` + `Complex.re_sum/im_sum` + `Complex.cpow_neg` +
  `cpow_neg_re/im`); four role finishers via `abs_of_nonpos/nonneg` +
  `Complex.abs_re_le_norm`/`abs_im_le_norm` at threshold `21/2000`; the 38-step
  `by_cases` cover chain instantiating `OnlineZetaArcPieceNN.piece` at
  `t = s.im = τ(s.re)`; `one_sub_two_cpow_ne_zero` via `cpow_def_of_ne_zero` +
  `exp_eq_one_iff` and `t·ln2 ∈ (9.8, 9.83)` vs the `2πn` lattice; `sep_at_50`
  with `norm_Gamma_upper_band` (`‖Γ s‖ > 41/10^15`) and
  `Real.exp_neg_one_lt_d9` in decimal form; final instantiation of
  `zeta_nonzero_of_eta_separation_div` at K=50 (`exact_mod_cast` for the
  `Nat.cast` literal). **Data fix landed with it:** `tau_bracket` in
  `cert5e2_pieces.py` had evaluated endpoint τ at float σ (~1e-19 error —
  piece 14's `thi` sat `1.1e-19` inside the true max τ); now exact `mpf`
  rational endpoints + `TB_SLACK = 1e-15`, the 39 piece modules regenerated
  (cover unchanged) and rebuilt. 8761 jobs green for the main module, 0 errors
  / 0 warnings / 0 sorry/admit/axiom; full tree 17454 jobs green. The upper
  band of arc `0 < Re s ≤ 1` is now fully certified. NO RH CLAIM.
- **Phase 2 N2 assembly — boundary separation LANDED (discovery 0525):**
  `formal/RhAttack/OnlineZetaCircleNonzero.lean` proves
  `zeta_nonzero_circle : riemannZeta s ≠ 0` for every `s` on the circle
  `|s − C| = R`. Case analysis: `Re s ≤ 0` → increment 4's left arc;
  `0 < Re s ≤ 1 ∧ T0 ≤ Im s` → the 5e-part-3 upper band; `0 < Re s ≤ 1 ∧
  Im s < T0` → circle geometry forces `(Im s − T02)² ≥ R² − 1/4 ≥ (708/100)²`
  (via `R_sq_expand` + `le_sqrt_of_sq_le`), so with `Im s < T0` the negative
  branch gives `Im s ≤ −1/100`, and `|Im s − T02| ≤ R < 71/10` gives
  `Im s ≥ −3/100` — the thin band closes with the K=3 engine
  (`zeta_nonzero_band`), its denominator re-certified on this arc
  (`Im s · log 2 ∈ (−0.0208, 0)` contains no `2πn`); `1 ≤ Re s` → Mathlib
  `riemannZeta_ne_zero_of_one_le_re`. **No middle-band gap exists:** the
  circle never enters `0 < Re s ≤ 1, 3/100 < Im s < T0`. 8765 jobs green,
  0 errors / 0 warnings / 0 sorry/admit/axiom. **N1 design note:** the pole
  at `s = 1` lies strictly inside the disk at distance exactly `Δ = 1/100`
  (`R − |1 − C| = 1/100`), so `countZerosDisk` does not apply to ζ directly
  and `zeroCount` counts zeros minus poles — N1 must handle the pole
  (meromorphic argument principle or an entire auxiliary like `(s−1)·ζ`).
  NO RH CLAIM.
- **Phase 3 N1 setup — pole-removed zeta LANDED (discovery 0526):**
  `formal/RhAttack/OnlineZetaPoleRemoved.lean` defines the regular part
  `Gfun s = ζ s − 1/(s−1)/Γℝ s` (Mathlib: differentiable at `1` via
  `HurwitzZeta.differentiableAt_hurwitzZetaEven_sub_one_div`) and
  `ffun s = (s−1)·Gfun s + (Γℝ s)⁻¹`, and proves: `ffun` entire;
  `ffun s = (s−1)·ζ s` off `{1}`; `ffun 1 = 1` (residue 1);
  `meromorphicOrderAt ffun x ≠ ⊤` everywhere (identity theorem via
  `eqOn_zero_of_preconnected_of_frequently_eq_zero`); `1 ∉ sphere C R`
  (`‖1−C‖² = 502349/10000 < R²`); and the N1 engine equation
  `∮ ffun′/ffun = 2πi · zeroCount C |R| ffun` (argument principle via
  `countZerosDisk` + N2). **Design audit (CORRECTED 2026-12-13):**
  Mathlib's ζ is NOT entire (simple pole at `1`, residue `1`, junk value
  there). The original 0526 audit claimed the A11 direct-ζ Jensen route
  was invalid because "the pole term `−log(100R) ≈ −6.57` swamps zero
  terms" — that was a GEOMETRY ERROR: it used `‖C−1‖ = 0.01` (the
  pole-to-*circle* distance) instead of `‖C−1‖ = √502349/100 ≈ 7.0876`
  (the pole-to-*center* distance). The true pole Jensen weight is only
  `−log(R/‖C−1‖) ≈ −0.00141`. The direct-ζ route is therefore viable
  but DOMINATED by the ffun route: the analyticity strip of
  `log‖ζ(z(t))‖` is capped by the pole singularity (`z(t) → 1` as
  `Im t → log(R/‖C−1‖) ≈ 0.00141`), giving α ≈ 0.0014 and N ≈ 5400
  samples, whereas `log‖ffun(z(t))‖` (ffun entire) has its strip capped
  only by the first zero u₀ (α ≈ 0.0042, N ≈ 1800). Pole removal is
  kept — not because the pole term swamps (it does not), but because the
  ffun strip is 3× wider. No `windingNumber`/Rouché API exists at this pin. N1 is now reduced to
  the single task `zeroCount C |R| ffun = 1` — a rigorous evaluation of
  the argument-principle integral (candidate: certified discrete argument
  principle over ∂D samples from the K=50 engine). 8766 jobs green,
  0 errors / 0 warnings / 0 sorry/admit/axiom. NO RH CLAIM.
- **N1 extraction design (audit 2026-12-13, no code yet).** Routes that
  are DEAD: (i) discrete argument principle via chord deviation — the
  Lipschitz constant of `ffun∘∂D` near the pole-side circle point
  (`‖ζ‖ ~ 100` at distance `0.01` from `s = 1`) forces ~10⁷–10⁸ samples;
  (ii) crude sup/inf arc bounds for the Jensen mean — `A ≈ 0.0047` needs
  cancellation-level precision, bounds give width ~6; (iii) maximum
  principle for `log‖ffun‖` — same crudeness; (iv) Rouché / windingNumber
  — absent from the pinned Mathlib. VIABLE route: **Jensen with exact
  pole handling + certified quadrature**:
  - **(J1) 2D annulus nonvanishing** on `{R−η ≤ |z−C| ≤ R}` with
    `η ≈ 0.03` (must stay `< R − ‖C−u₀‖ ≈ 0.033` so the first zero stays
    inside): then every zero of `ffun` in `D` has weight
    `log(R/‖C−u‖) ≥ log(R/(R−η)) ≈ 0.0042`, so `T ≤ A/0.0042`, and
    `T ≤ 1` follows once `A < 0.0084` is certified (T is an integer).
    Three regions: **(J1c) left part (`Re ≤ 0`): DONE** — module
    `OnlineZetaAnnulus.lean` (discovery 0527, unit 222):
    `zeta_nonzero_left_disk (hσ : z.re ≤ 0) (hz : ‖z - C‖ < R) :
    riemannZeta z ≠ 0` — the FE route of `zeta_nonzero_circle_left` uses
    the sphere only to exclude `s = −2k`; annulus points are at distance
    `≥ ‖−2−C‖ ≈ 7.499 > R`, and `ζ 0 = −1/2 ≠ 0` covers `k = 0`.
    **(J1a) upper part (`0 ≤ Re ≤ 1`, `Im ≥ T0`-ish): re-emit the 39
    pieces with `im`-widened τ-brackets** `[τ_{R−η}(σ), τ_R(σ)]` (width
    ≈ 1.004η) — mechanical generator rerun; clearance 0.00767 must
    absorb `|∂comp/∂im|·η` (generator decides η). **(J1b) thin band
    (`0 ≤ Re ≤ 1`, `Im < T0`): 2D K=3 engine** — mechanical.
    **⚠ J1a/J1b ETA-ENGINE ROUTE BLOCKED 2026-12-14 (discovery 0534,
    unit 229)** — feasibility probes (annulus τ-brackets, η = 3/100, both
    strips, THR down to 1e-10, re-centered centers) show the greedy cover
    fails (~750/816 pieces uncertified).  Measured cause: on a σ-width
    0.0002 piece at σ = 1/2 the certified component intervals have width
    ~0.32–0.34 (Minkowski sum of the 49 term-intervals over the 0.03-wide
    τ-bracket) while the TRUE components are ~0.0003–0.06 — the band
    passes within 0.003 of the first zero u₀ = 1/2 + 14.1347251i, where
    `etaEuler ≈ η = ζ·(1−2^{1−s}) → 0`.  The ~60× termwise cancellation
    (true re-variation 0.005 vs termwise variation sum ~0.3) defeats every
    interval-style refinement (term-interval, t-Taylor, Lipschitz,
    monotonicity); a pointwise grid fine enough would need ~10⁶–10⁷
    certified evaluations.  The count forces η ≈ 0.03 (w_min ≈ 0.0042,
    T < A/w_min ≤ 2 → T ≤ 1 with A < 0.0084), so a thinner (resolvable)
    band kills the count — the tension is fundamental, not tuning.  The
    engine error is ABSOLUTE ((1/2)^K(1/(re+K)+e⁻¹)/(‖Γ‖‖D‖) ≈ 9.14e-12
    at K=50; the circle's THR = 1/100 had a ~10⁹ margin) but lowering THR
    does not help — the obstruction is certified interval WIDTH.  Routes
    audited and rejected: K=3/K=21 engines (remainder too large near u₀);
    two-radius Jensen, max-principle/two-constants (circular — need the
    very zero-freeness); moving the count geometry (locked: pole at
    Δ = 1/100 inside, u₀ ∈ D for the sign-change count).  **A genuinely
    different route for the 2D band nonvanishing is required before the
    disk count can proceed**; the J1-0 toolkit (left/right pieces) and
    everything outside the bands is unaffected.
    **J1 ROUTE-DESIGN STATE 2026-12-14 (probes /tmp/me_probe*.py)** —
    candidate replacement engine "monotonicity + endpoint", measured at
    dps=60 with exact truncated c_j (c_j = Σ_{k≥j}^{49} C(k,j)2^{−(k+1)};
    termwise derivative sums S_m(σ) = Σ_j c_j L_j^m e^{−σL_j}): S_0(0.5) =
    8.61, S_1(0.5) = 16.40, S_2(0.5) = 39.95, S_3(0.5) = 104.4.  Findings:
    (i) ∂_t im at the band center is positive for every σ ∈ (0,1] (3.87 at
    σ=0.05 down to 0.89 at σ=0.95) and exceeds S_2·(band halfwidth) by ≥
    0.70 everywhere ⇒ **im is t-monotone (increasing) across the whole
    band, certifiable per σ-cell** (center point-eval + S_2 variation).
    (ii) im at the inner edge τ_{R−η}(σ) decreases 0.027 (σ=0.25) → 0.0055
    (σ=0.50) → 0.00087 (σ=0.537) → negative (σ≥0.55): the im+ role covers
    σ ≲ 0.51 with σ-interval cells of width δσ ≈ 2e-4 (termwise σ-derivative
    scale S_1 + S_1·|t'| ≈ 17.5 ⇒ width ≈ 0.0035 vs edge min ≈ 0.0055);
    ~2450 σ-cells over (0, 0.51].  (iii) For σ ≥ 0.55 the re component
    takes over (re_edge 0.09 → 0.60) BUT re is NOT monotone-certifiable:
    ∂_t re ≈ +0.10…+0.18 while S_2·halfwidth = 0.28…0.68 — the true re
    variation across the band is ~0.005 vs termwise S_1·0.03 ≈ 0.49 (~100×
    cancellation in the variation itself).  (iv) Escape for the re-region:
    certify ∂_t re ∈ [c₁,c₂], c₁ > 0, on a 2D grid of POINT evaluations
    (each resolves to ~5e-6 regardless of cancellation) with spacing set by
    the termwise Lipschitz S_2 ≈ 40 (δ ≈ 0.004 ⇒ ~600–2000 grid points over
    the re-region), then shift the ALREADY-CERTIFIED arc values (N2 circle
    pieces) radially inward by ∫∂_t re ∈ [0.003, 0.008] — sign preserved.
    (v) "Expand around an approximate zero ũ₀" (certified 2D winding-number
    bisection, ~500–2000 point evals) + Taylor: linear-term dominance
    |ζ| ≥ |ζ'(ũ₀)|·|s−ũ₀| − |ζ(ũ₀)| − higher resolves only |s−ũ₀| ≲ 0.1;
    the GAP region 0.1 ≤ |s−ũ₀| ≤ 0.5 (|ζ| ~ 0.2–0.9) remains outside both
    the Taylor disk and termwise resolution — the ∂_t-re grid (iv) is the
    only identified closure for it.  Estimated total ~0.5–1M generated
    lines + new Lean machinery (etaEuler t-derivative lemma, rational S_m
    bounds, sqrt-intervals for τ_{R−η}); heavy but the only viable route
    found.  NO RH CLAIM.
    **J1 ROUTE REFINEMENT 2026-12-14 (same probes)** — the arc values
    re_arc(σ) = re(σ, τ_R(σ)) are ALREADY certified by N2 (circle pieces)
    wherever a component role is large; combining with a bound on ∂_t re
    gives band bounds by radial shift: if ∂_t re ∈ [0, c₂] on the band then
    re ∈ [re_arc − 0.03·c₂, re_arc].  Measured: ∂_t re ≈ +0.10…+0.18 > 0
    (true), but certifying it needs a 2D POINT-EVAL grid (spacing from the
    termwise Lipschitz S₂ ≈ 40 ⇒ δ ≈ 0.004; ~2000 pts over (0,1] × band).
    Region plan: (A) σ ∈ (0, 0.45]: re ≤ re_arc ≤ −0.09 via ∂_t re ≥ 0 +
    re_arc σ-certificates (~50 adaptive cells) — OR the harmonic maximum
    principle for re(etaEuler) on the sub-band (max re = max boundary re;
    boundary = inner/outer arc σ-certs + σ=0.45 segment (11 point evals) +
    σ→0 end) which avoids the grid for A entirely — Mathlib maximum-
    principle machinery for a 2D sub-band is UNVERIFIED (risk); (B)
    σ ∈ [0.45, 0.515]: im t-monotone + im_edge σ-certs (adaptive, fine
    near 0.515, ~300 cells); (C) σ ∈ [0.505, 1]: re ≥ re_arc − 0.03·c₂ via
    the ∂_t-re grid + re_arc σ-certs (~150 cells; re_arc(0.505) ≈ 0.01,
    re_arc(0.52) ≈ 0.042 — fine cells only near 0.505–0.52); (B)∩(C) =
    [0.505, 0.515] overlap closes the gap.  With the harmonic shortcut for
    (A): ~1200 certificates ≈ 0.3–0.4M generated lines.  First Lean piece
    to build (riskiest new machinery): the etaEuler t-derivative lemma
    (∂_t^m as explicit cpow sums, m ≤ 2) + rational S_m upper-bound
    certificates + point-eval machinery for derivative values.
    **J1-D1 DONE 2026-12-14** (discovery 0535, unit 230): module
    `OnlineZetaJ1Deriv.lean` — `sreDerivTerm`/`simDerivTerm` (the t-derivatives
    of the sreTerm/simTerm summands), termwise + summed `HasDerivAt` lemmas
    (`HasDerivAt.fun_sum`), bridges `hasDerivAt_etaEuler_re/im` to
    `(etaEuler (σ+t*I) 50).re/.im`, and the majorant scale
    `Sbound m σ = ∑_{j<50} c_j L_j^m e^{-σ L_j}` with
    `|sreDerivSum|, |simDerivSum| ≤ Sbound 1 σ`.  Targeted build green
    (8762 jobs), 0 diagnostics, axioms `[propext, Classical.choice,
    Quot.sound]`.  Traps: `convert` on `HasDerivAt` emits typeclass-equality
    goals (use explicit hfun/hderiv rewrites); bare `I` with only `open Real`
    is AUTO-BOUND as an implicit (qualify `Complex.I`); `mul_const` gives
    `1 * L` (simpa); gcongr side-goals (use `mul_le_mul_of_nonneg_left`).
    Next: second derivatives + S₂ majorant, 2D Lipschitz assembly, generator
    for the σ-cell certificates.
    **J1-D2 DONE 2026-12-14** (discovery 0536, unit 231): `OnlineZetaJ1Deriv`
    extended with `sub_ge_of_deriv_ge` (one-sided MVT: deriv f ≥ d on (a,b)
    ⇒ f b − f a ≥ d·(b−a), via `exists_deriv_eq_slope`), the second
    t-derivatives `sreDeriv2Term`/`simDeriv2Term` (+ summed versions, S₂
    majorizations `|·| ≤ Sbound 2 σ`), and the specialized increment bounds
    `etaEuler_im_sub_ge`/`etaEuler_re_sub_ge`.  Region-B plan confirmed by
    the probes: ∂_t im ≈ 1.9 vs termwise width S₂·0.03 ≈ 1.2 — the
    derivative itself IS termwise-resolvable per σ-cell (unlike re, whose
    ∂_t ≈ 0.17 is not), so region B needs no grid.  Traps: `|(-1)^j|` needs
    its own abs lemma; `(-1)^{j+1}·(−1) = (−1)^j` needs `pow_succ` +
    `linarith` (ring treats variable-exponent powers as atoms).  Next:
    generator for the σ-cell certificates (termwise intervals for the
    derivative sums), then the region-B assembly lemma.
    **J1 REGION PLAN v2 (probe `/tmp/j1d3_probe.py`, dps=60, exact c_j)
    2026-12-14** — refined 3-mechanism cover of the J1-in band
    `{R−η ≤ |z−C| ≤ R} ∩ {0 < Re ≤ 1}`, η = 3/100:
    - **Mechanism 1 (im): σ ∈ [~0.15, ~0.54].** im_edge(σ) = im(σ, τ_{R−η}(σ))
      measures 0.0275 (0.25), 0.0115 (0.45), 0.0043 (0.51), 0.0011 (0.535),
      crossing 0 at σ ≈ 0.545. ∂_t im measures 2.81 (0.25) → 2.04 (0.45) →
      1.85 (0.51) vs termwise width S₂·0.03 = 2.33 → 1.37 → 1.17 — resolves
      with margin ≥ 0.5 for σ ≳ 0.15. FAILS for σ ≲ 0.1: S₂ blows up as
      σ→0 (S₂(0.05) ≈ 133 ⇒ width 4.0 > ∂_t im 3.87). Assembly: im(σ,t) ≥
      im_edge(σ) + d·(t−τ_in) ≥ e > 0 via `etaEuler_im_sub_ge`; σ-cells
      adaptive (δσ ≈ 2.6e-4 near 0.51, coarser below).
    - **Mechanism 2 (re upper): σ ∈ [0, ~0.15]** (where im fails). re is
      strongly negative there (re_arc(0.45) = −0.0922, decreasing in σ).
      ∂_t re ≥ 0 via point-eval grid (slack budget = true ∂_t re ≈ 0.17,
      S₂-Lipschitz ⇒ δ ≈ 0.003) ⇒ re(band) ≤ re_arc ≤ −0.09 (N2 circle
      σ-certificates) ⇒ ‖etaEuler‖ ≥ 0.09. Grid ~300-400 points.
    - **Mechanism 3 (re lower): σ ∈ [~0.51, 1].** re_arc(σ) = 0.024 (0.51),
      0.069 (0.535), 0.095 (0.55), 0.64 (1.0) (N2 circle certs). ∂_t re ≤ c₂
      via adaptive point-eval grid (δ < 0.006 near 0.51, coarse above) ⇒
      re(band) ≥ re_arc − 0.03·c₂ ≥ 0.009 via the DUAL one-sided MVT
      (`sub_le_of_deriv_le`, to be added — deriv f ≤ d ⇒ f b − f a ≤ d·(b−a)).
      Grid ~500-1000 points (adaptive).
    - Overlaps at σ ≈ 0.15 and σ ∈ [0.51, 0.54] close all gaps. Total
      ~1500-2500 certificate points + ~500-1000 im σ-cells. The max-principle
      route is NO LONGER NEEDED (grids suffice, no Mathlib risk).
    Next: J1-D3 = dual MVT lemma + region-B im generator (cert5e3-style
    exact-Fraction σ-cell emitter), then mechanism 2/3 ∂_t-re grids.
    **J1-D3 DONE 2026-12-14** (discovery 0537, unit 232): dual one-sided MVT
    `sub_le_of_deriv_le` + `etaEuler_re_sub_le`/`etaEuler_im_sub_le` landed
    (trap: `deriv_neg` at pin v4.33.1 is about the negation FUNCTION, not
    `deriv (fun x => -f x)` — prove the dual directly from the MVT).
    **J1-D4 DONE 2026-12-14** (discovery 0538, unit 233): generator
    `scripts/rh/cert5e4_imcells.py` VALIDATED — exact-rational im-mechanism
    cell certificates; region B [0.45,0.52] → 86 cells (min dlo 1.439, min
    elo 0.000140), full im region [0.15,0.53] → 288 cells (min dlo 1.422,
    min elo 7e-6 ≈ 766× engine error).  Circle centers reused (band angle
    offset ≤ 0.03·L_j < 1/4, asserted).  Assembly cores landed:
    `etaEuler_im_pos_of_edge` (mech 1) + `etaEuler_re_ge_of_arc` (mech 3).
    Next: emit the 288 cell Lean modules, `tau_in` definition + band plumbing,
    mechanism 2/3 ∂_t-re grids, then the ζ≠0/ffun≠0 wiring.
    **J1-D5 DONE 2026-12-14** (discovery 0539, unit 234): band geometry
    module `OnlineZetaJ1Band.lean` landed — `etaBand = 3/100`,
    `Rin = R − etaBand`, `tauIn σ = T02 + √(Rin² − (σ−½)²)`,
    `tauOut σ = T02 + √(R² − (σ−½)²)`, and the core `mem_band_iff`
    (for Re z ∈ [0,1], Im z > T02: Rin ≤ ‖z−C‖ ≤ R iff tauIn (Re z) ≤
    Im z ≤ tauOut (Re z)), plus `norm_sub_C_sq`, `R_gt_7`, `Rin_pos`,
    `sq_sub_le_quarter`, `rin_sq_sub_pos`/`r_sq_sub_pos`,
    `tauIn_le_tauOut`.  Green (direct `lake env lean` EXIT 0, zero
    diagnostics; axioms [propext, Classical.choice, Quot.sound]).
    **J1 REGION PLAN v3** (probe `scripts/rh/j1_small_sigma_probe.py`,
    dps=60, exact c_j) — refines the v2 boundaries, same 3 mechanisms:
    re-upper [0, ~0.45] (re_arc ≤ −0.092, strongly negative, decreasing),
    im [0.45, 0.52] = the already-validated 86-cell cert5e4 region B,
    re-lower [0.51, 1].  The im region SHRINKS from 288 cells (v2) to 86
    (v3): the small-σ probe shows the im DERIVATIVE only resolves for
    σ ≳ 0.08 (dt_im 3.69 vs termwise width 3.68 at σ=0.08; fails at 0.05),
    while re_arc stays ≤ −0.092 up to σ = 0.45, so re-upper carries
    [0, 0.45] and the im mechanism only needs the narrow [0.45, 0.52]
    gap.  New traps at pin v4.33.1: `le_of_mul_self_le_mul_self` absent
    (use `sq_le_sq.mp` + `abs_of_nonneg`); `add_le_add_left h c` adds c on
    the RIGHT (use `add_le_add (le_refl c)`); `simp only [pow_two]`
    rewrites ^2 inside sqrt arguments too; `rw [← pow_two]` hits only the
    first `a*a` occurrence (bridge `sqrt*sqrt = x` via `Real.sq_sqrt`).
    Next: emit the 86 region-B cell Lean modules and wire `mem_band_iff`
    into the im assembly, then mechanism 2/3 re grids, then the
    ζ≠0/ffun≠0 wiring.
    **J1-D6a DONE 2026-12-14** (discovery 0540, unit 235): per-term
    certificate data layer `scripts/rh/cert5e5_dercells.py` (additive — does
    not touch the validated cert5e4).  `deriv_term_data`/`edge_term_data`
    expose the per-summand brackets [plo_j, phi_j] for simDerivTerm
    (= (-1)^(j+1) c_j L_j e^{-σL_j} cos(tL_j), the ∂_t im summand, with one
    extra L_j prefactor vs the cert5e2 simTerm shape) and simTerm (edge,
    on the tau_in inner-arc t-range).  VALIDATED: summing plo_j over j=1..49
    reproduces the cert5e4 cell bounds EXACTLY (Fraction equality) on all 86
    region-B cells (min dlo 1.439253, min elo 0.000140).  The Lean replay
    reuses the OnlineZetaArcPieceBase interval machinery (mul_mem_Icc,
    cos_quad_mem_Icc, exp_window_mem_Icc, ArcCert.log_bound/center_eval).
    Next: J1-D6b = emit the 86 region-B cell modules (D + E per cell) and
    wire each into `etaEuler_im_pos_of_edge` via `mem_band_iff`.
    **J1-D6b IN PROGRESS 2026-12-14** (discovery 0541, unit 236): emitter
    `scripts/rh/cert5e5_imemit.py` — the per-cell derivative replay is
    VALIDATED (cell 0, all 49 `simDerivTerm` theorems green, 3827 lines,
    direct `lake env lean` EXIT 0): the cert5e2 chain plus one extra
    `mul_mem_Icc` for the `L_j` prefactor; trap: the closing `exact` after
    `simp only [simDerivTerm]` must share `simp only`'s column (no bullet).
    **Derivative-wide-cell finding**: dlo > 0 even for the WHOLE region
    [0.45,0.52] as ONE cell (dlo = 0.5208; grows to 1.58 when narrowed) —
    the derivative needs 1 wide cell, not 86.  The EDGE is the binding
    constraint (elo < 0 above width ~0.00125), which is what forces the 86
    cells.  **Region-plan v4 candidate**: re_arc crosses 0 at σ ≈ 0.4974,
    so weak re-upper/re-lower thresholds shrink the im gap to
    [~0.4974, ~0.5005] (~5–10 edge cells, ~10× less emission) — verify the
    N2 re_arc coverage and the gap edge-elo before committing.  Next:
    edge (E) emission + sum theorems, then the v3/v4 coverage decision.
    **J1-D6b DONE 2026-12-14** (discovery 0542, unit 237): full-gap cover
    adopted — the N2 pieces audit showed the true neither-re band is
    [0.4609375, 0.53125] ('re+' pieces cannot reach below 0.5313, 're-'
    cannot extend past 0.4609375), so region-plan v3's "re-lower from
    0.51" would have left a coverage hole at [0.52, 0.5313];
    `cert5e4_imcells.cover(460937, 531250)` → 121 contiguous cells (min
    dlo 1.419703, min elo 0.000045091, exact Fractions).  Emitter
    `cert5e5_imemit.py` now has two families: `--mode derivbox` → ONE
    `OnlineZetaJ1DerivBox.lean` (49 `simDerivTerm` theorems + `deriv_box`
    over the whole gap box σ ∈ [0.460937, 0.53125] × t ∈ [min τ_in, max
    τ_out]; DLO = 0.522885 > 0 — the derivative mechanism needs only this
    ONE wide cell) and `--mode edge` → 121 × `OnlineZetaJ1EdgeNNN.lean`
    (49 `etterm` theorems + `edge` sum theorem on each cell's τ_in
    range).  Trap: `linarith` cannot normalize the ~10⁴⁹-digit
    `Set.Icc_subset_Icc` side goals — replaced by exact `le_of_eq`
    replays.  All 122 modules green in the throttled batch-of-4 build
    (each lean worker ~6 GB RAM; unthrottled 32-way parallelism OOMs the
    124 GB box — and GNU `seq` is FIRST INCREMENT LAST).
    **J1-D6c DONE 2026-12-14** (discovery 0543, unit 238): wiring emitter
    `scripts/rh/cert5e5_gapwire.py` emits three families: (1)
    `OnlineZetaJ1GapBase.lean` — `R_eq`, `Rin_sq_expand` (Rin² =
    502353/10000 − √(502349/10000)/25) and the sqrt-crossing lemmas
    `qd25_le`/`qd25_ge`; (2) 121 × `OnlineZetaJ1EdgeWNNN.lean` —
    `tau_in_mem` (the cell's inner-edge height τ_in(σ) lies inside the
    edge certificate's t-bracket, via exact squared checks over Rin²) and
    `im_pos` (edge certificate + wide derivative box fed through
    `etaEuler_im_pos_of_edge`); (3) `OnlineZetaJ1GapIm.lean` —
    `im_pos_gap` with a balanced binary case tree (depth 7) over the 121
    cells.  Every cell pre-validated in Python with exact Fractions
    (q1/q2 squared checks, bracket order, elo/DLO positivity) before
    emission; all three σ-case branches (below/split/above 1/2)
    scratch-validated (cells 0/39/80) first.  Axiom probe: only
    [propext, Classical.choice, Quot.sound].  The im mechanism now covers
    the ENTIRE neither-re band of the J1-in annulus; the remaining band
    segments σ ∈ [0, 0.460937] ∪ [0.53125, 1] are the D7 re-mechanisms.
    Next: J1-D7 — feasibility from the existing probes: the termwise
    sreDerivTerm bracket over the FULL band t-width (~0.03) is S₂·0.03 ≈
    1.4–4.0 vs true ∂_t re ≈ 0.14–0.19, so mechanisms 2/3 need 2D (σ × t)
    cells (δt ≲ 0.001–0.004, ~60–120 modules; new sreDerivTerm term-data
    = sin shape + L_j prefactor); the endpoint re-bounds reuse the existing
    N2 re−/re+ piece certificates (no new emission).  Assembly: left via
    `etaEuler_re_sub_ge` (d=0) + re_arc ≤ −TARG, right via
    `etaEuler_re_sub_le` (d=c₂) + re_arc ≥ +TARG; then the band assembly +
    ζ≠0/ffun≠0 wiring via the eta engine bound.
    **J1-D7 DONE 2026-12-15** (discovery 0544, unit 239): the two side
    segments landed via a SIMPLER route than the D6c "Next" sketch —
    DIRECT 2D rectangle re certificates, no derivative/MVT/endpoint bridge:
    each cell is a (σ × t) rectangle inside its σ-column's band t-range
    [τ_in σ, τ_out σ]; the re sum is enclosed in [relo, rehi] with
    rehi ≤ −TARG (left) / relo ≥ +TARG (right), TARG = 21/2000.  Data
    layer `scripts/rh/cert5e6_recells.py` (exact-Fraction cover validated
    before emission): LEFT [0, 0.460937] → 62 cells (3 σ splits, min
    slack 4.78e-4); RIGHT [0.53125, 1] → 50 cells (3 σ splits, min slack
    1.87e-3).  Emitter `cert5e6_reemit.py` → 112 modules
    `OnlineZetaJ1REL000..061`/`RER000..049` (49 `sterm_j` + `re_cell`);
    wiring `cert5e6_rewire.py` → 44 column modules (`tauIn_ge`/`tauOut_le`
    bridges + `re_bound` t-case chains) + 2 segment assemblies
    `re_le_neg_targ_seg`/`re_ge_targ_seg` (22-column σ trees).  Traps
    fixed: `lt_or_ge` (not `le_or_lt`) at pin v4.33.1; single-t-cell
    columns need leaf tactics at the by-block column; segment trees
    `rcases hσ` first (linarith cannot unfold `Set.Icc` membership).
    **D8 PREP also landed**: `OnlineZetaJ1DerivGe.etaEuler_im_ge_of_edge`
    (quantitative `e + d·(t−a) ≤ im`) + `OnlineZetaJ1GapImGe.im_ge_gap`
    (`4.5091289e-5 ≤ im` on the whole gap, new emitter
    `cert5e6_imge.py`) — the engine wiring needs numeric bounds, not just
    positivity.  Engine-wiring feasibility (exact rationals,
    `/tmp/d8_margin_check.py`, CORRECTED 2026-12-15): the eta-engine bound
    carries 1/‖Γ(s)‖ with ‖Γ(½+14.14i)‖ ≈ 5.7e-10, and the existing
    `norm_Gamma_lower_band` only covers |Im| ≤ 3/100; the Γ route is
    REFLECTION: ‖Γ(s)‖ = π/(‖sin πs‖·‖Γ(1−s)‖), ‖sin πs‖ ≤ cosh πt
    (|sin(x+iy)|² = sin²x+sinh²y), ‖Γ(1−s)‖ ≤ n!/∏_{j≤n}‖j−s‖ via
    `Gamma_add_one` + `cGammaLeRealGammaRe` + `Real.Gamma_strictMonoOn_Ici`:
    at n=50, ‖Γ‖ ≥ 2.59e-12.  NOTE: an earlier draft of this block
    claimed a “sharpened remainder” (1−e^{−t})^K ≤ (1−e^{−1})^K on
    (1,∞) giving a 19× better majorant — WRONG: (1−e^{−t})^K is
    INCREASING in t, so that inequality is false (the tail factor → 1);
    the repo’s e^{−1} tail bound is near-optimal (true tail ≈ 0.14–0.32).
    Consequences with the unsharpened error bound ERR·‖den‖ ≤
    2^{−50}(1/(σ+50)+e^{−1})/2.59e-12 ≤ 1.33e-4: LEFT/RIGHT segments are
    fine (TARG = 0.0105, margin 79×); the GAP needs its lower bound raised
    above 1.33e-4 (min_elo = 4.509e-5 falls short by 2.95×) — route:
    STRIP+TOP decomposition of the gap band — a thin bottom strip
    t ∈ [min τ_in, min τ_in + w], w ≈ 5–7e-4, gets a DIRECT rectangle im
    certificate (true im ≈ 0.005 there, termwise width ≈ 2w ≪ 0.005);
    the top t ≥ min τ_in + w uses `elo + DLO·(t − τ_in) ≥
    4.509e-5 + 0.5229·(w − 7e-5) ≈ 2.7–3.7e-4 > 1.33e-4` (τ_in varies by
    only 7e-5 across the gap).  Mathlib anchors confirmed: `Complex.Gamma_
    mul_Gamma_one_sub`, `Complex.Gamma_add_one`, `Real.Gamma_strictMonoOn_
    Ici`.  Ruled out: unsharpened-remainder reflection (caps 2.6e-12 vs
    needed 7.64e-12); ‖sin‖-bounds with Γ(1−σ) upper (cosh factor fatal);
    Weierstrass product (absent from Mathlib); larger engine K
    (certificates are K=50-specific); functional equation (maps the band
    to itself); recurrence-shifted reflection (worse constants).
    STATE: the ENTIRE J1-in band now carries etaEuler≠0 certificates
    (left re ≤ −TARG, gap im ≥ 4.509e-5, right re ≥ +TARG).  Next:
    J1-D8 — (a) `OnlineZetaJ1Engine.lean`: reflection Γ lower bound
    (‖Γ‖ ≥ 2.5e-12 on the band; the engine bound itself already exists
    as `etaEuler_engine_bound`); (b) gap STRIP certificates: direct
    rectangle im cells on the thin bottom strip (raises the gap lower
    bound above the 1.33e-4 engine error); (c)
    `OnlineZetaJ1BandNonzero.lean`: band case assembly → ζ≠0 → ffun≠0.
    Then J1-out, sample certificates, zeroCount = 1, N3, assembly,
    honline.
    **J1-D8a DONE 2026-12-15** (discovery 0545, unit 240, commit
    `d320d3a`): module `OnlineZetaJ1Engine.lean` (364 lines, emitter
    `scripts/rh/cert5e7_engine.py`) — `norm_Gamma_lower_J1in :
    3.775988e-12 ≤ ‖Gamma s‖` for `0 < s.re ≤ 1`, `14.1199499053 ≤
    s.im ≤ 14.1676583`, via the reflection formula
    `Gamma s · Gamma (1−s) = π/sin(πs)`, `‖sin(πs)‖² ≤ cosh(π s.im)²
    ≤ CHI²` (CHI = FAC·S_lit^64 ≈ 1.4667e19, FAC = (1+1/e)/2, S_lit ≥
    exp(1391/2000) via `Real.exp_bound'`, `Real.exp_nat_mul`), and
    `‖Gamma (1−s)‖²·P ≤ (50!)²` via the recurrence
    `Gamma (1−s)·∏_{k<50}(k+1−s) = Gamma (51−s)` +
    `cGammaLeRealGammaRe` + `Real.Gamma_strictMonoOn_Ici` +
    `Real.Gamma_nat_eq_factorial`, with `P = ∏_{k<50}(k²+t_lo²)`.
    Engine-error consequence (ERR = 2^−50(1/50+1/e_lo) = 3.445061e-16):
    SIDE segments margin 115.1× (TARG = 0.0105 ≫ ERR/GLO); GAP margin
    4.51× with the strip+top lower bound c_gap = 4.111108e-4.  Full
    `lake build` green (17454 jobs); axioms `[propext, Classical.choice,
    Quot.sound]`.  Traps recorded in 0545: `30.factorial` parser break;
    multi-line calc RHS breaks the calc parser; `Real.exp_bound'` needs
    explicit `(x := …) (n := …)`; the DIVISION form of the final
    2300-digit inequality makes `norm_num` return FALSE — use the
    product-of-quotients form; `div_le_div_right`/`div_le_div_iff` do
    NOT exist at this pin — `gcongr` closes the division-monotonicity
    steps autonomously.
    **J1-D8b DONE 2026-12-15** (discovery 0546, unit 241): the
    strip+top plan was REPLACED by a full split-cell cover after two
    route kills: (a) the direct bottom strip t ∈ [TLO_DB, 14.1384] is
    infeasible — the per-term σ-exp bracket width (~10.6%) dominates
    and the cancellation wall Σ|terms| ≈ 5.4 swamps the true im ≈
    0.005–0.011 even at σ-column width 50e-6; (b) raising the engine n
    dead-ends — the reflection GLO plateaus at ≈ 5.07e-12 (peak n≈100)
    while the threshold stays > min_elo = 4.5e-5.  Instead: halving the
    28 cells with edge bound < 1/2000 of the 121-cell cover gives a
    149-cell cover with min edge bound **5.0125319e-4** (margin 5.49×
    over the n=50 engine threshold 9.124e-5; no subcell below 5e-4).
    New modules: `OnlineZetaJ1Edge500…555.lean` (56 subcell edge
    certificates — the validated `cert5e5_imemit.emit_edge_module`
    reused at idx ≥ 500, emitter `scripts/rh/cert5e8_gapge2.py`),
    `OnlineZetaJ1GapTauS.lean` (the 56 `tau_in_memS` box memberships
    CONSOLIDATED into one module — the EdgeW template collapsed to save
    55 build units), `OnlineZetaJ1GapTau.lean` (gap-wide
    `tauIn_mem_gap`, emitter `scripts/rh/cert5e8_gaptau.py`), and
    `OnlineZetaJ1GapImGe2.lean` (`im_ge_gap2 : 5.0125319e-4 ≤ im` —
    149-leaf balanced case tree; the 93 unchanged cells keep their
    landed EdgeW/Edge references).
    **J1-D8c DONE 2026-12-15** (discovery 0546, unit 241):
    `OnlineZetaJ1BandNonzero.lean` (270 lines, emitter
    `scripts/rh/cert5e8_bandnz.py`) — `zeta_nonzero_band_J1 :
    0 < s.re → s.re ≤ 1 → tauIn s.re ≤ s.im → s.im ≤ tauOut s.re →
    riemannZeta s ≠ 0`: the three-piece assembly (LEFT re ≤ −21/2000 /
    GAP im ≥ 5.0125e-4 / RIGHT re ≥ +21/2000) against
    `etaEuler_engine_bound` (K=50) + `norm_Gamma_lower_J1in`
    (Glo = 3.775988e-12), product-form contradiction
    `min_bound·Glo ≤ ‖etaEuler‖·‖Γ‖ ≤ (1/2)^50(1/50+e⁻¹) <
    min_bound·Glo` with margins 5.49× (gap) / 115× (sides).  The
    denominator `1 − 2^(1−s)` is certified nonzero on the whole band
    because s.im·log 2 ∈ (9.7, 9.83) can never equal −n·2π (n=−1 gives
    2π < 9.7, n ≤ −2 gives 4π > 9.83), via `Complex.exp_eq_one_iff` +
    `Real.pi_lt_d20/pi_gt_d20` + `Real.log_two_gt_d9/lt_d9`.  Band
    geometry side-lemmas: `tauOut_le_T02_add_R`, `tauIn_ge_1407_100`,
    `t_lo_le_tauIn` (the 7.8e-5 t_lo margin via the qd25 witness),
    `T02_add_R_le_t_hi`.  Full `lake build` green; axioms
    `[propext, Classical.choice, Quot.sound]`.  **The ENTIRE J1-in band
    now carries etaEuler≠0 certificates.**
    **J1-D9 DONE 2026-12-16** (discovery 0547, unit 242, code commit
    `6ac8e98`): the outer-band re mechanism is GREEN — 164 files, 0
    errors / 0 warnings, full build 17454 jobs, all 10 axiom probes
    clean.  D9a: `OnlineZetaJ1Engine.lean` extended with
    `norm_Gamma_lower_J1out` (cosh bound at t ≤ 71/5: xexp2 = 279/400,
    S_lit2 = 80349/40000, GLO2 = 16611811990177/5·10²⁴) and
    `OnlineZetaJ1BandOut.lean` adds the tauP geometry (`tauP σ = T02 +
    sqrt((R+3/100)² − (σ−1/2)²)`; `tauOut_le_tauP`, `tauP_le_142_10`,
    `tauOut_ge_1415_100`, `tauOut_sub_tauIn_ge`).  D9b:
    `OnlineZetaJ1DerivBoxOut.lean` — ONE wide derivative box over the
    outer gap box (dlo = 0.133335 > 0; option α from the D9 probe — no
    new edge cells needed).  D9c: outer covers with the patched
    `band_t_range` (left 70 cells / min slack 0.000963658, right 41 /
    0.000951358) → 111 RE-cell rectangle certificates (idx 200+),
    23+22 column wirings (`tauOut_ge` / `tauP_le` bridges + `re_bound`
    t-chain), 2 segment trees (`re_le_neg_targ_seg_out` /
    `re_ge_targ_seg_out`): on the outer band, re ≤ −21/2000 (left) /
    ≥ +21/2000 (right), margin 101.3× over the K=50 engine error.
    Bridge traps: (i) the J1-in “drop sqrt” witness is INVALID for
    `tauOut_ge` — the sqrt term of R² is ADDED (dropping it loses
    0.1417); fix = 16-digit rational lower bound
    SQ_LO = 7087658287474079/10¹⁵ ≤ sqrt(502349/10000).  (ii) the final
    `nlinarith` cannot chain the (R+3/100)² substitution — restructured
    to explicit `hexp` (ring) + `hgoal` (norm_num) + `linarith`.
    Also this increment: the BINDING build-resources policy
    (`docs/BUILD-RESOURCES.md`) — the machine hosts the LLM, so builds
    run batch-of-4 and strictly sequential (a 158-target invocation
    spawned 33 workers / 211 GB RSS → near-OOM; `taskset` verified
    useless against lake's worker pool).
    **J1-D10 DONE 2026-12-16** (discovery 0548, unit 243, code commit
    `8bca4cb`): `OnlineZetaJ1BandNonzeroOut.lean` (278 lines, emitter
    `scripts/rh/cert5e10_bandnzout.py`) — `zeta_nonzero_band_J1out :
    0 < s.re → s.re ≤ 1 → tauOut s.re ≤ s.im → s.im ≤ tauP s.re →
    riemannZeta s ≠ 0`.  GAP piece reuses the landed J1-in edge bound
    (`im_ge_gap2` at t = tauOut σ — its t-upper `T02 + R` covers tauOut)
    plus the outer derivative-box monotonicity (`DerivBoxOut.deriv_box`,
    dlo = 0.1333351670) from tauOut up to s.im; margins ~4.8× (gap,
    conservative) / ~101× (sides) against `norm_Gamma_lower_J1out`
    (Glo2).  Denominator: s.im ∈ [14.15, 14.2] ⇒ s.im·log 2 ∈ (9.8,
    9.85) ≠ −n·2π.  New side-lemmas `tauIn_le_tauOut`,
    `tauOut_ge_TLO_DB`, `tauP_le_THI_OUT` (16-digit sqrt UPPER bound
    7087658287474080/10¹⁵ — mirror of D9's SQ_LO).  Emitter discipline
    upgraded: literals regex-extracted from the BUILT modules (the
    2026-12-16 reboot wiped the /tmp stashes).  Traps: `im_ge_gap2` /
    `deriv_box` take the 17/32 gap-upper literal, not 531250/10⁶
    (explicit `hsigma'` rewrite needed); implicit σ must be explicit in
    `tauOut_ge_TLO_DB (σ := s.re)` inside fact lists; `rw [Complex.
    re_add_im s]` for the etaEuler congruence.  0 errors / 0 warnings;
    6/6 axiom probes clean; full build green (17454 jobs).
    **The ENTIRE J1-out band now carries etaEuler≠0 certificates.**
    **J1-D11 DONE 2026-12-16** (discovery 0549, unit 244, commit
    `9d8240c`): `OnlineZetaGammaWide.lean` (445 lines) —
    `zeta_nonzero_band_wide : 0 < s.re → s.re ≤ 1 → |s.im| ≤ 6/100 →
    1-(2:ℂ)^(1-s) ≠ 0 → riemannZeta s ≠ 0` plus
    `norm_Gamma_lower_band_wide` (‖Γ s‖ > 2/5 on the wide band).
    Motivation: the annulus thin part reaches
    `Im = 707/100 − (R+3/100) ≈ −0.0577` at `Re = 1/2`, below the old
    `|Im| ≤ 3/100` width.  The Part B estimate is linear in `|t|` with
    constant 6; replacing the `(0,1]` majorant `−log x ≤ 2x^(−1/2)` by
    `e^{−x}x^σ(−log x) ≤ −log x` (integral `∫₀¹(−log x) = 1` via
    `intervalIntegral.intervalIntegrable_log'` + `integral_log_from_zero`)
    drops the constant to 3, so `3·(6/100) = 9/50` and the chain
    `(121/300)/(501/500) = 605/1503 > 2/5` survives.  Denominator:
    `|s.im·log 2| < 0.042 < 2π` forces `n = 0`, hence `s = 1`.
    0 errors / 0 warnings; 6/6 axioms clean; full build green.
    **J1-D12 DONE 2026-12-16** (discovery 0550, unit 245, commit
    `95d5d1e`): `OnlineZetaJ1Annulus.lean` (221 lines) —
    `ffun_nonzero_annulus : R−3/100 ≤ ‖z−C‖ → ‖z−C‖ ≤ R+3/100 →
    ffun z ≠ 0` — the FULL annulus nonvanishing.  The rational-radius
    η-annulus contains the α-annulus `R·e^{±α}` of the Fourier contour
    shift (since `R·(e^α−1) ≈ 0.0298 < 3/100`).  Split: left FE /
    right `re ≥ 1` (J1Base) / `0 < re ≤ 1` via `geom_split` — thin band
    (`z.im ≤ 6/100`, lower edge via `R ≤ 71/10`) by `D11`, high band
    `[tauIn, tauOut] ∪ [tauOut, tauP]` by D8c+D10, `z = 1` excluded in
    the high band since `z.im ≥ tauIn ≥ 707/100`.  **J1 IS COMPLETE
    (in + out): the J3 quadrature strip for `g = (1/2)·log h` is
    zero-free and every zero of `ffun` in `D` has certified weight
    `[-3/100, -1/100]`.**  Traps: whitespace linter flags signature
    lines combining `‖z−C‖` with unspaced `3/100` (write `R + 3 / 100`);
    `simp [C, T02, T0]` on `C.im` needs a `norm_num` tail.
    Next: **J3 quadrature instantiation** — design INVESTIGATED
    2026-12-16 (see the J3-D13..D18 plan below).

- **J3 instantiation plan (investigated 2026-12-16, post-D12)** —
  the remaining pipeline to `zeroCount C |R| ffun = 1` and beyond.
  Setup: `g(t) = log‖ffun(z(t))‖`, `z(t) = C + R·e^{it}`;
  `A := circleAverage (log ‖ffun‖) C R − log ‖ffun C‖ = ∑ divisor·log(R/‖C−u‖)`
  (Jensen, `AnalyticOnNhd.circleAverage_log_norm`, JensenFormula.lean:377;
  `zeroCount = ∑ᶠ divisor`, OnlineZetaDisk.lean:43).  The count needs
  `0 < A < 2·log(R/(R−3/100)) ≈ 0.0085` (true `A ≈ 0.0047`).
  **Findings**: (i) the analytic continuation of `g` is
  `h(t) = ffun(C+R·e^{it})·ffun(conj C+R·e^{−it})` — entire, 2π-periodic,
  `h = ‖ffun‖² > 0` on ℝ, and zero-free on `|Im t| < α ≈ 0.0042` by D12 +
  `riemannZeta_conj`/`Complex.Gamma_conj` (the second factor is
  `conj(ffun)` of a point in the conjugate annulus);  (ii) **Mathlib has
  NO "zero-free + simply connected ⇒ analytic log" theorem** — the branch
  `L = (1/2)log h` must come from a primitive construction
  (`MeasureTheory/Integral/CurveIntegral/Poincare.lean` convex-set API)
  or be avoided;  (iii) **the g′-route avoids the branch for the Fourier
  decay**: `g′ = (1/2)·h′/h` is analytic (h zero-free), the contour shift
  (`J3Shift.norm_integral_exp_mul_le`) gives `‖ĝ′(k)‖ ≤ M′·e^{−kα′}`,
  and integration by parts (boundary terms cancel by periodicity) gives
  `ĝ(k) = ĝ′(k)/(ik)` for `k ≠ 0`, hence decay `‖ĝ k‖ ≤ (M′/(e(α′−α)))·e^{−kα}`;
  pointwise Fourier convergence `hser` follows from
  `has_pointwise_sum_fourier_series_of_summable` (AddCircle.lean:504) +
  `fourierCoeffOn_eq_integral` + the `AddCircle.liftIoc` bridge;
  (iv) **the true critical path is quantitative `‖ffun‖` bounds on the
  WHOLE η-annulus** (the strip image wraps around `C`: includes
  `s ≈ 1`, `Re s > 1`, `Re s < 0`).  **CORRECTION 2026-12-16: there is
  NO middle-range gap** — the annulus is thin (radii
  `[R·e^{−α}, R·e^{α}] = [7.067917, 7.127534]`) and wraps around `C`, so
  points with `Re s ∈ (−0.07, 1.07)` are forced into `|Im s| ≤ 0.06`
  (thin band) or `Im s ∈ [14.12022, 14.19753]` — the latter strictly
  between `tauIn σ` and `tauP σ` since `R·e^{−α} > Rin` and
  `R·e^{α} < R+3/100`, i.e. inside the J1-in ∪ J1-out engine bands.
  FINAL gap-free region split: (1) `Re s ≥ 1.07`: Dirichlet series
  (`‖ζ‖ ≤ ∑n^{−1.07} ≤ 22`); (2) `Re s ≤ −0.07`: functional equation
  `riemannZeta_one_sub` → `ζ(1−s)`, `Re(1−s) ≥ 1.07` → Dirichlet +
  bounded prefactor; (3) `−0.07 < Re s < 1.07`, `|Im| ≤ 0.06`: eta-trick
  split `{σ ≤ 0.93: ‖1−2^{1−s}‖ ≥ 0.048}` ∪ `{D(1,0.1): integral rep,
  ratio ≤ 1.554}`; (4) upper branch: J1 engine bands (existing Γ lower
  bounds).  Shared core work: a `‖etaEuler s K‖` UPPER-bound lemma
  (termwise) — regions 3+4 need it.
  (v) **near s=1 no Laurent expansion is needed**:
  `ffun = (s−1)·η/(1−2^{1−s})` and `1−e^{−w} = w·∫₀¹ e^{−wt} dt` give
  `‖(s−1)/(1−2^{1−s})‖ ≤ 1/(log 2 − 0.051)` on `D(1, 0.07)`, with
  `‖η‖ ≤ ‖etaEuler s 50‖ + tiny` from the engine;  (vi) **A > 0 is
  FREE via a Riemann-Xi sign change**: `Xi(t) = ξ(1/2+it)` is real, and a
  certified sign change on a narrow interval inside `(14, 14.1677)` (both
  endpoints ≥ the engine's `t_lo = 14.12`, e.g. `(14.13, 14.14)`) yields a
  genuine zero `u′ = 1/2+it₀ ∈ D` (the ξ prefactor is nonzero there), so
  `A ≥ log(R/‖C−u′‖) > 0` — **the quadrature is needed only for the upper
  bound**.  Increments: **D13** annulus `‖ffun‖` bounds (upper+lower,
  three-region split + s≈1 disk); **D14** h/branch/strip machinery
  (periodicity, zero-freeness, log branch or g′-route); **D15** quadrature
  + aliasing instantiation (N ≈ 2000–2600 at α ≈ 0.0042, M from D13);
  **D16** Jensen wiring → `zeroCount C |R| ffun = 1` (+ Xi sign change for
  A > 0); **D17** N3 annulus; **D18** assembly → `honline`.
    **J1-D13a DONE 2026-12-16** (discovery 0551, unit 246, commit
    `1f03abe`): module `OnlineZetaAnnulusBound.lean` (154 lines) —
    `norm_zeta_le_of_one_le_re' : (107:ℝ)/100 ≤ s.re → ‖riemannZeta s‖ ≤ 16`,
    the FIRST region (Re s ≥ 1.07) of the D13 annulus ‖ffun‖ upper bound.
    Proof: `zeta_eq_tsum_one_div_nat_add_one_cpow` + termwise MVT
    telescoping `(m+1)^{−107/100} ≤ (100/7)·(m^{−7/100} −
    (m+1)^{−7/100})`, partial sums ≤ `1 + 100/7 = 107/7 ≤ 16`.
    Key new names: `Summable.tsum_le_tsum` (bare `tsum_le_tsum` moved),
    `Real.antitoneOn_rpow_Ioi_of_exponent_nonpos`,
    `Real.deriv_rpow_const`, `Complex.norm_cpow_eq_rpow_re_of_pos`.
    Traps fixed: `/**` docstring breaks parser (use `/--`);
    zeta tsum base is `(↑n + 1)` not `↑(n+1)` (need `base_cast` lemma);
    `(107:ℝ)/100` without spaces trips whitespace linter. 5/5 axiom
    probes clean; full build green (17454 jobs).
    **J1-D13b DONE 2026-12-20** (discovery 0552, unit 247, commit
    `2a31ca1`): same module (now 324 lines) —
    `norm_zeta_le_of_re_le : s.re ≤ −7/100 → −67/10 ≤ s.re →
    |Im s| ≤ 143/10 → ‖riemannZeta s‖ ≤ 2·5040·16·(2.7182818286^22·(867/500))`,
    the SECOND region (Re s ≤ −0.07) of the D13 annulus ‖ffun‖ upper bound.
    Proof: `riemannZeta_one_sub` at `1−s` gives
    `ζ s = 2(2π)^{s−1}Γ(1−s)cos(π(1−s)/2)ζ(1−s)`; factorwise
    `ζ(1−s) ≤ 16` (D13a), `‖2(2π)^{s−1}‖ ≤ 2`, `‖Γ(1−s)‖ ≤ 5040 = 7!`
    (`realGamma_le_on` via `Gamma_strictMonoOn_Ici` + recurrence split at 2),
    `‖cos(π(1−s)/2)‖ ≤ 2.7182818286^22·(867/500)`
    (`norm_cos_pi_one_sub_div_two_le`, power trick).  New names:
    `realGamma_le_on`, `exp_forty_fifths`, `norm_cos_pi_one_sub_div_two_le`.
    Traps fixed: FE base `(2 * ↑π)` is not a real cast (rewrite to `↑(2π)`
    via `push_cast;ring` before `norm_cpow_eq_rpow_re_of_pos`); `gcongr`
    discharges all five factor goals from context (surplus bullets give
    "no goals"); whitespace linter flags bare `(N:ℝ)/M` and unparenthesized
    `143/10` in signature binders; no `‖cos‖ ≤ cosh` lemma in Mathlib
    (derive from the `Complex.cos` def); `Real.pi_gt_d3` absent (use
    `Real.pi_gt_three`).  5/5 axiom probes clean; full build green.
    **J1-D13 shared core DONE 2026-12-21** (discovery 0553, unit 248, commit
    `c705ec2`): integrated the validated etaEuler termwise upper bound from
    `scripts/rh/validated/etaEuler_upper_bound.lean` into the built module
    `OnlineZetaAnnulusBound.lean` (now 406 lines) — the D13 SHARED CORE the
    plan calls for.  New in-module lemmas: `norm_etaEuler_le`
    (`‖etaEuler s K‖ ≤ ∑ k<K ‖(1/2)^{k+1}‖·‖deltaEta s k‖` via `norm_sum_le`
    + `norm_mul`), `norm_half_pow`, `norm_deltaEta_le` (termwise
    `‖deltaEta s k‖ ≤ ∑ j≤k C(k,j)(j+1)^{−Re s}`), `norm_deltaEta_le_two_pow`
    (`0 ≤ Re s → ‖deltaEta s k‖ ≤ 2^k` via `Real.one_le_rpow` +
    `Nat.sum_range_choose`), and the headline `norm_etaEuler_le_K_div_two`
    (`0 ≤ Re s → ‖etaEuler s K‖ ≤ K/2`).  This is the ingredient that turns
    the eta-engine identity `ζ = etaEuler/(1−2^{1−s}) + remainder` into an
    explicit `‖ζ‖` bound on `Re s ≥ 0` (thin-band region 3).  Traps fixed:
    `positivity` can't prove `0 < (j+1)^{Re s}` for a real exponent nor
    `1 ≤ (j+1:ℝ)` (use `lt_of_lt_of_le zero_lt_one h1` / `exact_mod_cast
    (by omega)`); `gcongr` on a product with a `Nat.cast` factor gets
    typeclass-stuck (use `mul_le_mul_of_nonneg_left`); `Nat.sum_range_choose`
    needs `← Nat.cast_sum` first to pull the ℝ cast out.  5/5 axiom probes
    clean; D13a/D13b re-probed clean; full build green (17454 jobs,
    OnlineZetaAnnulusBound 0 warnings).
    **J1-D13 region 3 (eta-engine range) DONE 2026-12-21** (discovery 0554,
    unit 249, commit `2ab1b2b`): same module (now 496 lines) —
    `norm_one_sub_two_cpow_ge : s.re ≤ 93/100 → ‖1 − 2^{1−s}‖ ≥ 6/125`
    (denominator bound: reverse triangle + `2^{7/100} ≥ 1 + (7/100)log 2 ≥
    1 + 6/125` via `Real.add_one_le_exp` + `Real.log_two_gt_d9`) and
    `norm_zeta_le_thin_band : 0 < s.re ≤ 93/100 → |Im s| ≤ 6/100 →
    ‖riemannZeta s‖ ≤ 40` — the eta-engine range of the thin band (region 3).
    Route: `etaEuler_engine_bound` (K=3) + termwise shared core `‖etaEuler s
    3‖ ≤ 3/2` + denominator `≥ 6/125` + `‖Γ s‖ > 2/5` (D11); engine error
    `< 625/72`, termwise `≤ 125/4`, sum `< 2875/72 ≤ 40`.  New import
    `OnlineZetaGammaWide`.  Traps: `etaEuler_engine_bound` takes `s` as an
    explicit section variable; `Real.rpow_def_of_pos` needs the exponent as an
    explicit arg (log-first order); `div_lt_div_iff` absent (use
    `one_div_lt_one_div_of_lt`); a `git stash`+build+pop cycle leaves a STALE
    olean that a later full build cache-hits — always re-run the targeted build
    after a stash test.  2/2 axiom probes clean; full build green.
    **J1-D13 sliver prerequisite (complex sine bound) DONE 2026-12-21**
    (discovery 0555, unit 250, commit `44fbb1e`): same module (now 582 lines)
    — `norm_sin_le : ‖z‖ < 1 → ‖Complex.sin z‖ ≤ ‖z‖ / (1 − ‖z‖²)`, the
    proportional complex sine bound Mathlib lacks at this pin
    (`Trigonometric/Bounds.lean` is real-only).  Route: power series
    `sin z = ∑' n, (-1)^n z^{2n+1}/(2n+1)!` (`Complex.hasSum_sin`) +
    termwise norm `≤ ‖z‖^{2n+1}` (`norm_tsum_le_tsum_norm`, factorial ≥ 1)
    + geometric sum `∑' ‖z‖^{2n+1} = ‖z‖/(1−‖z‖²)`
    (`hasSum_geometric_of_abs_lt_one`, `HasSum.mul_left`).  Helpers:
    `norm_sin_term`, `summable_majorant`, `summable_factorial_series`.
    Prerequisite for the D13 region-3 `Re s ≤ 0` sliver, where the FE factor
    `cos(π(1−s)/2) = sin(πs/2)` must vanish linearly against the pole of
    `ζ(1−s)` at `s = 0`.  Traps: `Geometric` is a section not a namespace
    (geometric lemmas at root); `!` factorial notation doesn't parse (use
    `Nat.factorial`); `Summable.const_smul` gets typeclass-stuck (use
    `Summable.of_norm_bounded` + `HasSum.mul_left`); `convert … with n`
    doesn't bind `n` for a following `rw` (use `funext` + `rw`).  4/4 axiom
    probes clean; targeted + full build green.

    **J1-D13 region-3 D(1,0.07) ratio bound DONE 2026-12-21**
    (discovery 0556, unit 251, commit `625465b`): same module (now 662
    lines) — `norm_sdiv_one_sub_two_cpow_le : s ≠ 1 → ‖s−1‖ ≤ 7/100 →
    ‖(s−1)/(1−2^{1−s})‖ ≤ 1/(log 2 · (1 − (7/100) log 2))`, the s≈1 piece
    of the thin band (region 3): the ratio factor of
    `ffun = (s−1)·η/(1−2^{1−s})` where the eta engine's denominator
    `1−2^{1−s}` vanishes linearly at `s = 1`.  Tightens the plan's
    `≤ 1/(log 2 − 0.051)` (since `(7/100)(log 2)² ≤ 0.051`); ≈ 1.516 vs
    1.554.  Route (Taylor-remainder, no Laurent expansion): `w = (1−s) log 2`,
    `2^{1−s} = exp w` (`cpow_def_of_ne_zero` + `ofReal_log`);
    `1−2^{1−s} = −(exp w − 1)`; reverse triangle + `‖exp w − 1 − w‖ ≤ ‖w‖²`
    (`norm_exp_sub_one_sub_id_le`, `‖w‖ ≤ 1`) give `‖exp w − 1‖ ≥ ‖w‖(1−‖w‖)`;
    `‖w‖ = ‖s−1‖ log 2 ≤ (7/100) log 2`; cancel `‖s−1‖ ≠ 0`.  Traps:
    `Real.log_two_pos` absent (derive from `log_two_gt_d9`); `rw [hwid]`
    mangles `exp w` (prove the `norm_sub_le` instance first, then `rw … at`);
    module doesn't `open Complex` (qualify all `Complex.*`); signature binder
    needs `(7 : ℝ) / 100` with spaces (whitespace linter).  Axiom probe clean;
    targeted + full build green (17454 jobs).

    **J1-D13 region-3 η-composition ingredient DONE 2026-12-21**
    (discovery 0557, unit 252, commit `ac45646`): same module (now 722
    lines) — `norm_etaZetaFun_le_etaEuler : 0 < Re s ≤ 1 → 1−2^{1−s} ≠ 0 →
    ‖etaZetaFun s‖ ≤ ‖etaEuler s K‖ + 2^{−K}(1/(Re s+K)+e^{−1})/‖Γ s‖`, the
    η-factor of the D(1,0.1) `‖ffun‖` bound (the `‖η‖ ≤ ‖etaEuler s K‖ + tiny`
    ingredient).  Route: `etaEuler_engine_bound` multiplied through by
    `‖1−2^{1−s}‖` (cancelling the denominator via
    `(1−2^{1−s})·(ζ−etaEuler/(1−2^{1−s})) = etaZetaFun − etaEuler`,
    `norm_mul_le` + `field_simp`), then `norm_add_le`.  Corollary
    `norm_etaZetaFun_le_half_K` folds in `norm_etaEuler_le_K_div_two`
    (`‖etaEuler s K‖ ≤ K/2`) via `linarith`.  Composes with 0556's ratio
    bound for the full D(1,0.1) `‖ffun‖` estimate.  Traps:
    `etaEuler_engine_bound` takes `s` first; trailing `ring` after `field_simp`
    hits "no goals"; binder needs `(2 : ℂ) ^ (1 - s)` spaced.  Axiom probes
    2/2 clean; targeted + full build green (17454 jobs, 0 warnings).

    **J1-D13 region-3 D(1,0.07) `‖ffun‖` assembly DONE 2026-12-26**
    (discovery 0558, unit 253, commit `980d465`): same module (now 757
    lines) — `norm_ffun_le_ratio_mul_eta : s ≠ 1 → ‖s−1‖ ≤ 7/100 → 0 < Re s ≤ 1 →
    1−2^{1−s} ≠ 0 → ‖ffun s‖ ≤ [1/(log 2·(1−(7/100) log 2))]·(K/2 +
    2^{−K}(1/(Re s+K)+e^{−1})/‖Γ s‖)`, the final composition of the s≈1
    piece: multiplies the 0556 ratio bound by the 0557 η bound through
    `ffun s = ((s−1)/(1−2^{1−s}))·etaZetaFun s` (`ffun_eq_off_one` + the
    `etaZetaFun` def + `field_simp`).  Adds `import RhAttack.OnlineZetaPoleRemoved`
    (for `ffun`); cycle-safe since AnnulusBound is a LEAF and PoleRemoved's
    imports don't reach it; module stays a LEAF.  Scratch `/tmp/ffuncomp.lean`
    clean first try.  Axiom probe clean; targeted + full build green (17454
    jobs, 0 new warnings).

    **J1-D13 region-3 D(1,0.07) `tiny`-explicit Γ composition DONE 2026-12-26**
    (discovery 0559, unit 254, commit `c011256`): same module (now 795
    lines) — `norm_ffun_le_D1_explicit : s ≠ 1 → ‖s−1‖ ≤ 7/100 → 0 < Re s ≤ 1 →
    |Im s| ≤ 6/100 → 1−2^{1−s} ≠ 0 → ‖ffun s‖ ≤ [1/(log 2·(1−(7/100) log 2))]·(K/2
    + (5/2)·2^{−K}(1/(Re s+K)+e^{−1}))`: composes 0558's `‖ffun‖` bound with
    `OnlineZetaGammaWide.norm_Gamma_lower_band_wide` (`‖Γ s‖ > 2/5`), replacing
    the engine-error factor's `1/‖Γ s‖` by `5/2` (`div_le_div_of_nonneg_left`
    + `field_simp`, then `mul_le_mul_of_nonneg_left`).  The extra
    `|Im s| ≤ 6/100` hypothesis is automatic on the region-3 thin band —
    intersection, not extension (D(1,7/100) alone permits |Im| ≤ 7/100; the
    wide-band Γ bound stops at 6/100).  Scratch `/tmp/ffungamma.lean`: clean
    after one `positivity` prelude fix (`0 < log 2` from `Real.log_two_gt_d9`,
    `1−(7/100) log 2 > 0` from `Real.log_two_lt_d9`).  Trap: the 100-char
    line linter — the shared RHS at 10-space indent was 102 chars (the
    identical RHS at 8-space indent is exactly 100, passes); fixed by
    splitting the calc continuation.  Axiom probe clean; targeted + full
    build green (17454 jobs, 0 new warnings).

    **J1-D13 region-3 `Re s ≤ 0` sliver cancellation factor DONE 2026-12-26**
    (discovery 0560, unit 255, commit `e31dbc5`): same module (now 941
    lines) — `norm_sin_pi_s_div_two_sdiv_one_sub_two_cpow_le : s ≠ 0 →
    −7/100 < Re s ≤ 0 → |Im s| ≤ 6/100 → ‖sin(πs/2)/(1−2^s)‖ ≤ 3`: the core
    cancellation factor for the sliver.  On the sliver the FE at 1−s gives
    `ζ(s) = 2(2π)^{s−1}Γ(1−s)sin(πs/2)ζ(1−s)` and the eta engine writes
    `ζ(1−s)` with denominator `1−2^{1−(1−s)} = 1−2^s`, so `sin(πs/2)` pairs
    with `1/(1−2^s)`; both vanish linearly at s = 0 (numerator ~ πs/2,
    denominator ~ −s·log 2), so the ‖s‖ cancels.  Route: `‖s‖ ≤ 13/100` via
    `Complex.norm_le_abs_re_add_abs_im`; `‖1−2^s‖ ≥ ‖s‖ log 2 (1−‖s‖ log 2)`
    via the Taylor remainder `Complex.norm_exp_sub_one_sub_id_le` (same move
    as 0556); `‖sin(πs/2)‖ ≤ (π‖s‖/2)/(1−(π‖s‖/2)²)` via 0555's `norm_sin_le`;
    cancel ‖s‖, bound at ‖s‖ = 13/100 (π < 3.1416, 0.6931 < log 2 < 0.6932),
    and close `(π/2)/((1−(13π/200)²)·log 2·(1−(13/100)log 2)) ≤ 3` (true
    value ~2.60) by `nlinarith`.  Traps: `norm_pos.mpr`→`norm_pos_iff.mpr`,
    `div_le_iff`→`div_le_iff₀`, `pow_le_pow_left` absent (explicit
    `mul_le_mul` calc), a redundant `ring` after a closing `rw`, and
    `nlinarith` cannot square π alone (prove 13π/200 < 1 first, then
    `mul_pos`).  Scratch `/tmp/sliverfactor.lean`: clean.  Axiom probe
    clean; targeted + full build green (17454 jobs, 0 new warnings).

    **J1-D13 sliver prerequisites DONE 2026-12-26**
    (discovery 0561, unit 256, commit `e05435c`): same module (now 1072
    lines) — FOUR prerequisites for the sliver `‖ζ‖` assembly:
    `realGamma_le_two_of_one_le : 1 ≤ y ≤ 2 → Real.Gamma y ≤ 2` (recursion
    mirror of `realGamma_le_on`'s y<2 branch, lower endpoint 1);
    `norm_Gamma_one_sub_le_two_on_sliver : −7/100 < Re s ≤ 0 → ‖Γ(1−s)‖ ≤ 2`
    (via `cGammaLeRealGammaRe` + the real-Gamma bound on `Re(1−s) ∈
    [1, 107/100]`, BELOW `realGamma_le_on`'s 107/100 threshold — hence the
    new helper); `one_sub_two_cpow_ne_zero_of_sliver : s ≠ 0 → |Im s| ≤ 6/100
    → 1 − 2^s ≠ 0` (`2^s = exp(s log 2)`; `exp z = 1` forces `z = 2πk·I`;
    the imaginary part `Im s · log 2 = 2πk` with `|Im s| ≤ 6/100` gives
    `|k| < 1`, so `k = 0` and `s = 0` — Re s is irrelevant, the argument is
    uniform in it); and `etaEuler_engine_identity_sliver : s ≠ 0 → Re s ≤ 0 →
    (1 − 2^s)·ζ(1−s) = etaEuler(1−s) K + etaRemK(1−s) K / Γ(1−s)` — the
    eta-engine identity at `w = 1−s` (`Re w ≥ 1`) from `etaIdentityStrip` +
    `etaEuler_split`; the engine's `Re ≤ 1` hypothesis is NOT needed for the
    identity (used only for the remainder BOUND).  Traps: `linarith` can't
    solve the complex `1 − 2^s = 0` (use `sub_eq_zero.mp … |>.symm`); `simp`
    rewrites the coercion `↑(Real.log 2)` into `Complex.log 2` and then
    stalls (extract `.im` via `rw [Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re]`, since `rw` does not simp-mangle); `rw [abs_mul,
    abs_mul]` double-fires on the nested `|2π|`; the side condition
    `(1:ℂ) − s ≠ 1` needs `s ≠ 0` directly (Re s = 0 is allowed on the
    sliver, unlike D13b where Re s ≤ −7/100); unused-hypothesis linter
    (dropped `hσ` from the two lemmas that don't need it).  Scratch
    `/tmp/deninz.lean` + `/tmp/ident.lean`: clean.  Axiom probe clean for all
    four; targeted + full build green (17454 jobs, 0 new warnings).  No new
    import (the engine identity uses only Eta6/Eta4, already transitively
    imported); `OnlineZetaEta7` (the right remainder bound
    `etaRemK_norm_bound_right`) comes in the next increment for the assembly.

    **J1-D13 region-3 `Re s ≤ 0` sliver `‖ζ‖` assembly DONE 2026-12-26**
    (discovery 0562, unit 257, commit `1313362`): same module (now 1237
    lines) — `norm_zeta_le_on_sliver : s ≠ 0 → −7/100 < Re s ≤ 0 →
    |Im s| ≤ 6/100 → ‖riemannZeta s‖ ≤ 24`, completing the sliver
    `‖ζ‖` bound.  Route: FE at 1−s (D13b template),
    `cos(π(1−s)/2) = sin(πs/2)` via `Complex.cos_pi_div_two_sub`,
    pair `sin(πs/2)` with `1−2^s` through the 0560 cancellation factor
    (≤ 3), multiply through the 0561 engine identity for
    `(1−2^s)·ζ(1−s)`, and bound the factors (etaEuler ≤ K/2 at K=3,
    Γ(1−s) ≤ 2, remainder `‖etaRemK(1−s) 3‖` ≤ 1).  The remainder
    bound is the only case split: `Re s = 0` uses the LEFT bound
    `etaRemK_norm_bound` (`0 < Re w ≤ 1`), `Re s < 0` the RIGHT bound
    `etaRemK_norm_bound_right` (`1 < Re w`) — hence the NEW
    `import RhAttack.OnlineZetaEta7` (Eta7 imports only Eta6 + GammaBound,
    no cycle; the module stays a leaf).  Traps: Eta7 was an ORPHAN module
    (tracked but imported by nothing, so never built — built it explicitly
    first); Eta6's `etaRemK_norm_bound` takes `s` EXPLICIT but Eta7's
    `etaRemK_norm_bound_right` takes `s` IMPLICIT (`#check` authoritative)
    and Eta7 declares NO namespace (unqualified reference); `mul_le_mul`
    nonnegativity needs `norm_nonneg`/`positivity` (linarith can't see
    `exp ≥ 0`); trailing `ring` after `field_simp` and bullets after
    `gcongr` both hit "No goals" (each alone closes); `norm_mul` is an
    equality (use `rw`, not `exact`).  Scratch `/tmp/sliverasm.lean`:
    clean, 0 warnings.  Axiom probe clean; targeted + full build green
    (17454 jobs, 0 new warnings — only the pre-existing 230:56 ring-info
    baseline).

    **J1-D13 region-4 high-band denominator bound DONE 2026-12-26**
    (discovery 0563, unit 258, commit `51d5dae`): same module (now 1283
    lines) — `two_cpow_im : Im(2^s) = 2^{Re s}·sin(Im s·log 2)` and
    `norm_one_sub_two_cpow_ge_im : ‖1−2^s‖ ≥ 2^{Re s}·|sin(Im s·log 2)|`,
    the DENOMINATOR lower bound the region-4 (annulus high band) eta-engine
    route needs.  Route: `‖1−z‖ ≥ |Im z|` (`Complex.abs_im_le_norm`) plus the
    imaginary-part computation `2^s = exp(log 2·s)` (`Complex.cpow_def_of_ne_zero`
    + `Complex.log 2 = ↑(Real.log 2)` via `Complex.arg_ofReal_of_nonneg` +
    `Complex.exp_im` + `Real.rpow_def_of_pos`).  WHY region 4 needs it: the
    annulus high band is `|Im s| ∈ [14.11, 14.20]`, `Re s ∈ (−0.07, 1.07)`
    (verified numerically); there `2^s` oscillates on a circle of radius
    `2^{Re s} ∈ [1/2, 2]`, so the thin-band bound `‖1−2^{1−s}‖ ≥ 2^{1−σ}−1`
    (needs small `|Im|`) does not extend, but `‖1−2^s‖ ≥ 2^{Re s}|sin(Im s
    log 2)|` does (`|sin| ∈ [0.34, 0.47]` on the band, since `Im s·log 2 ∈
    [9.77, 9.91]` sits ≥ 0.35 from the nearest multiple of `π`).  Traps: the
    `hexp` block is a single `rw [Real.rpow_def_of_pos ...]` (closes by `rfl`,
    no `congr`/`ring`); the final sin-argument reorder is one
    `rw [mul_comm (Real.log 2) s.im]`; `|2^{Re s}·sin(...)|` must be split with
    `abs_mul` + `abs_of_nonneg` before matching `2^{Re s}·|sin(...)|`.
    Scratch `/tmp/denim.lean`: clean, 0 warnings.  Axiom probe clean (both
    lemmas); targeted + full build green (17454 jobs, 0 new warnings).

    **J1-D13 region-4 `‖ζ‖` upper bound DONE 2026-12-26**
    (discovery 0564, unit 259, commit `7c786e4`): same module (now 1439
    lines) — the FIRST region-4 (annulus high band) `‖ζ‖` UPPER bound and its
    two prerequisites: `abs_sin_im_mul_log_two_ge` (for `1411/100 ≤ t ≤ 71/5`,
    `|sin(t·log 2)| ≥ 1/3`), `norm_one_sub_two_cpow_ge_high_band` (`Re s ≤ 1`,
    high band ⇒ `‖1−2^{1−s}‖ ≥ 1/3`), and `norm_zeta_le_high_band`
    (`0 < Re s ≤ 1`, `1414/100 ≤ Im s ≤ 709/50` ⇒ `‖ζ s‖ ≤ 76`).  KEY ENABLER:
    the repo already has the TIGHT high-band Γ lower bound
    `OnlineZetaGammaUpperBand.norm_Gamma_upper_band` (`‖Γ s‖ > 41/10^15`,
    increment 5d) versus the loose J1 `Glo = 3.77e-23`, so the eta engine at
    K=50 gives a finite bound: main `≤ 25/(1/3) = 75` + engine error `≤ 1`
    (exact rational arithmetic, `2^50 = 1125899906842624`).  Sine cert route:
    `sin x = −sin(x−3π)` (`sin_sub_two_pi`+`sin_sub_pi`), reduced angle
    `x−3π ∈ [7/20, π/2]`, monotonicity + `sin_ge_sub_cube` at `7/20`.  Traps:
    the final `gcongr` could not chain the engine bound with the error bound
    (fixed by an explicit `linarith [hengine, heng]`); the WHITESPACE linter
    flags fraction patterns in SIGNATURE BINDERS only (fixed by spaced style
    `(1411 : ℝ) / 100`); `abs_sin` absent (use `Real.sin_neg`+`abs_neg`).
    Scratch `/tmp/final0564.lean`: clean, 0 warnings.  Axiom probe clean (all
    three); targeted + full build green (17454 jobs, 0 new warnings).

    **J1-D13 region-4 FULL J1-out high-band `‖ζ‖` bound DONE 2026-12-26**
    (discovery 0565, unit 260, commit `a8c2d71`): same module (now 1528
    lines) — `norm_zeta_le_high_band_J1out : 0 < Re s ≤ 1 → t_lo ≤ Im s ≤
    t_hi2 → ‖ζ s‖ ≤ 121`, COMPLETING the region-4 high-band `‖ζ‖` upper bound
    on the J1-out band `[t_lo, t_hi2] = [14.1199499, 14.2]` (which contains
    the α-annulus high band `[14.12022, 14.19753]` the Fourier contour shift
    needs).  Route: eta engine K=80 (height-free) + the LOOSE J1-out Γ bound
    `OnlineZetaJ1Engine.norm_Gamma_lower_J1out` (`Glo2 = 3.32e-24`) + the
    denominator `‖1−2^{1−s}‖ ≥ 1/3` (0564; its band `[14.11, 14.2]` contains
    the J1-out band) + termwise `‖etaEuler s 80‖ ≤ 40`.  Main `≤ 120`, error
    `≤ 1` via `(1/2)^80·(81/80) ≤ Glo2·(1/3) ≤ ‖Γ‖·‖denom‖` (exact rational
    arithmetic, `2^80 = 1208925819614629174706176`).  The loose Glo2 forces
    K=80 (vs K=50 for the tight sub-band) and the constant rises 76 → 121.
    NEW IMPORT `RhAttack.OnlineZetaJ1Engine` (only Mathlib + GammaBound — no
    cycle).  Traps: `mul_le_mul`'s 4th arg is `0 ≤ ‖Γ s‖` (norm_nonneg), not
    `0 ≤ Glo2`; the `show` tactic tripped `linter.style.show` (replaced by
    `rfl`+`rw`); the division bound was restructured to a numerator chain +
    `div_le_one`.  Scratch `/tmp/fullband0565.lean`: clean, 0 warnings.
    Axiom probe clean; targeted (8770 jobs) + full build green (17454 jobs).

    **J1-D13 ffun-level region bound suite DONE 2026-12-26**
    (discovery 0566, unit 261, commit `dab17b9`): same module (now 1580
    lines) — the ffun-level consolidation of the region `‖ζ‖` bounds. Helper
    `norm_ffun_le_of_norm_zeta_le : s ≠ 1 → ‖ζ s‖ ≤ M → ‖ffun s‖ ≤ ‖s−1‖·M`
    (via `ffun_eq_off_one`), plus five region lifts: `norm_ffun_le_of_one_le_re`
    (region 1, ≤ `‖s−1‖·16`), `norm_ffun_le_of_re_le` (region 2, ≤
    `‖s−1‖·(D13b)`), `norm_ffun_le_thin_band` (region 3 thin, ≤ `‖s−1‖·40`),
    `norm_ffun_le_on_sliver` (region 3 sliver, ≤ `‖s−1‖·24`),
    `norm_ffun_le_high_band_J1out` (region 4, ≤ `‖s−1‖·121`).  The D15/D16
    quadrature operates on `ffun`, so these lift the region `‖ζ‖` bounds to the
    level the quadrature consumes.  INVESTIGATED (numerical scan): the
    whole-annulus NUMERIC bound is harder — the thin band `|Im| ≤ 6/100` meets
    the annulus over `Re s ∈ [−0.78, 1.79]`, and there is a GAP at thin-band
    `Re s ∈ (93/100, 1.07)`, `‖s−1‖ ∈ (7/100, ~0.092]` (not covered by the thin
    band bound nor the D(1,7/100) disk bounds); resolving it needs the D(1,1/10)
    integral-rep extension (the region-3 split's intended radius).  Traps: none
    new (scratch clean first try).  Scratch `/tmp/ffunsuite0566.lean`: clean,
    0 warnings.  Axiom probe clean (all six); targeted (8770 jobs) + full build
    green (17454 jobs).

    **J1-D13 D(1,1/10) disk-bound extension DONE 2026-12-26**
    (discovery 0567, unit 262, commit `6a55bcb`): same module (still 1580
    lines — constant substitutions) — widened the D(1,…) `‖ffun‖` disk bounds
    from radius 7/100 to **1/10** (the region-3 split's intended radius): the
    ratio constant `1/(log 2·(1−(7/100)log 2))` → `1/(log 2·(1−(1/10)log 2))`
    ≈ 1.55 (cf. the plan's 1.554) in `norm_sdiv_one_sub_two_cpow_le` (0556),
    `norm_ffun_le_ratio_mul_eta` (0558), `norm_ffun_le_D1_explicit` (0559).
    This COVERS the 0566 thin-band gap (thin-band annulus points with
    `Re s ∈ (93/100, 1.07)`, `‖s−1‖ ∈ (7/100, ~0.092]`, covered by neither the
    thin-band bound nor D(1,7/100)); D(1,1/10) ⊇ D(1,7/100) so the extension is
    strictly more general, and the 0556→0558→0559 chain is internal (0559 a
    leaf), so no external caller is affected. The sliver's distinct `−7/100 <
    Re s` bound was deliberately not touched.  Traps: none new (scratch clean;
    line-scoped substitution avoided the sliver's 7/100; the long-line linter
    does not flag docstrings).  Scratch `/tmp/sd10.lean`: clean.  Axiom probe
    clean (all three); targeted (8770 jobs) + full build green (17454 jobs).

    **J1-D13 high-band edge `‖ζ‖` bounds DONE 2026-12-26**
    (discovery 0568, unit 263, commit `79c62d7`): same module (1580 → 1671 
    lines) — closed the two region-4 high-band `Re s` edges the J1-out bound 
    (0565, `0 < Re s ≤ 1`) leaves open.  `norm_zeta_le_high_band_left` 
    (`-(7/100) < Re s ≤ 0`, `1 ≤ Im s ≤ 709/50`, `‖ζ‖ ≤ ~1.23e12`) routes via 
    the functional equation at `1−s` (side conditions `∀ n, (1−s) ≠ −n`, 
    `(1−s) ≠ 1`) + `Ap3.RvM.riemannZeta_linear_growth` (δ=1) on `ζ(1−s)`; the 
    crude constant keeps the whole-annulus `‖ffun‖` assembly finite on this 
    edge.  `norm_zeta_le_high_band_right` (`1 ≤ Re s`, `1 ≤ Im s ≤ 709/50`, 
    `‖ζ‖ ≤ (7/2)·(709/50) ≈ 49.63`) is a direct δ=1 linear-growth 
    specialization covering the `Re s ∈ (1, 107/100)` high-band edge.  Adds 
    `import RhAttack.Ap3Growth` (cycle-safe: the Ap3/Zeta23 track does not 
    import this leaf; the symbol is `Ap3.RvM.riemannZeta_linear_growth`, not 
    `Ap3.…`).  Traps: `linter.style.whitespace` flags unspaced fractions in 
    SIGNATURE BINDERS — write `(1 : ℝ)`, `(709 : ℝ) / 50`, `-(7 : ℝ) / 100` 
    (proof bodies may stay unspaced); the right-gap `Re s ≤ 107/100` upper 
    bound was unused (removed).  Scratch `/tmp/hblgap0568.lean`: clean (0 
    warnings).  Axiom probe clean (both); targeted + full build green (17424 
    jobs, 0 errors, four gates PASS).

    **J1-D13 thin-band right-edge `‖ffun‖` bound DONE 2026-12-26**
    (discovery 0569, unit 264, commit `928db8e`): same module (1671 → 1737 
    lines) — `norm_ffun_le_thin_band_right_edge` (`s ≠ 1`, `1 ≤ Re s ≤ 107/100`, 
    `|Im s| ≤ 6/100`, `‖ffun‖ ≤ 2`) closes the LAST `‖ffun‖` upper-bound gap: 
    the thin-band `Re s ∈ (1, 1.07)` edge near `s=1` that the D(1,1/10) disk 
    bounds (0558/0559, `Re s ≤ 1`) left uncovered.  Route: pole-term 
    cancellation — `Ap3.RvM.norm_riemannZeta_le_of_re_pos` gives 
    `‖ζ s‖ ≤ 1/2 + 1/‖1−s‖ + ‖s‖/Re s`; times `‖s−1‖` the `‖s−1‖/‖1−s‖ = 1` 
    cancels exactly, leaving an ABSOLUTE bound (`‖s−1‖ ≤ 93/1000`, 
    `‖s‖/Re s ≤ ‖s−1‖+1`).  The thin-band `Re s` case-split is now COMPLETE 
    (region 2 / sliver / thin / disk / right-edge / region 1).  Traps: `congr 1` 
    needed under `Real.sqrt` before `ring`; `field_simp` alone closed the 
    cancellation equality.  Scratch `/tmp/edge0569.lean`: clean (0 warnings). 
    Axiom probe clean; targeted + full build green (17424 jobs, 0 errors, four 
    gates PASS).

    **J1-D13 whole-annulus assembly prerequisites DONE 2026-12-26**
    (discovery 0570, unit 265, commit `2b5ad3f`): `OnlineZetaPoleRemoved`
    (148 → 153 lines) gains `ffun_zero : ffun 0 = 1/2` (the s=0 special
    point; `ffun_eq_off_one` + `riemannZeta_zero`), and
    `OnlineZetaAnnulusBound` (1737 → 1866 lines, +`import OnlineZetaJ1Band`,
    open `OnlineZetaDiskGeom OnlineZetaJ1Band`) gains the five assembly
    prerequisites: `norm_sub_one_le_of_norm_sub_C_le` (`‖s−C‖ ≤ R ⇒
    ‖s−1‖ ≤ R + √(1/4+T02²) ≈ 14.185`, the `‖s−1‖` factor), the GAP engine
    `abs_im_sub_T02_ge` (`0 < Re s ≤ 1`, `Rin ≤ ‖s−C‖ ⇒ √(Rin²−1/4) ≤
    |Im s − T02| ≈ 7.04995`), its two floor estimates
    `sqrt_gap_ge_tlo_sub_T02` (`√(Rin²−1/4) ≥ t_lo − T02`) and
    `T02_sub_sqrt_gap_le` (`T02 − √(Rin²−1/4) ≤ 6/100`), and the
    case-split `im_le_or_t_lo_le` (`Im s ≤ 6/100 ∨ t_lo ≤ Im s`).  The
    middle heights are EMPTY on the annulus, so a threshold in the GAP
    (0.02005, 14.11995) — e.g. 1411/100 — splits the `0 < Re s ≤ 1` slice
    into the thin band vs the J1-out high band.  THE TIGHT STEP: the margin
    `√(Rin²−1/4) − (t_lo−T02) ≈ 8.9e-11` is too small for decimal bounds;
    clear the nested radical exactly (`Rin = √(1/4+T02²) − 1/50`, expand
    `Rin²`, reduce to `1/4+T02² ≤ (25K)²`, `norm_num` margin 4.5e-7, then
    `Real.le_sqrt.mpr`).  Traps: `Real.le_sqrt` is an IFF (use `.mpr`);
    `mul_self_le_mul_self` needs `rw [pow_two, pow_two]` first;
    `abs_of_nonpos/nonneg` side goals via explicit `show ... by linarith`.
    Scratch `/tmp/asm0570.lean`: clean (0 warnings).  Axiom probe clean
    (all six); targeted (8777 jobs) + full build green (17454 jobs, 0
    errors, four gates PASS).

    D13 remaining: (3) thin-band region-3 — the `Re s ≤ 0` sliver (pole at
    s = 1 via 1−s; sine-bound prerequisite DONE 0555, cancellation factor DONE 0560, sliver prerequisites DONE 0561, `‖ζ‖` assembly DONE 0562) and the `D(1, 0.1)` integral-rep part (ratio bound DONE 0556, disk radius extended 7/100→1/10 DONE 0567,
    η-composition ingredient DONE 0557, final `‖ffun‖` assembly DONE 0558,
    `tiny`-explicit Γ composition DONE 0559);
    (4) upper branch: DONE — the high-band DENOMINATOR lower bound (0563, 
    `norm_one_sub_two_cpow_ge_im`), the tight-Γ sub-band `‖ζ‖` bound (0564, 
    `norm_zeta_le_high_band ≤ 76`), and the FULL J1-out high-band `‖ζ‖` bound 
    (0565, `norm_zeta_le_high_band_J1out ≤ 121` on `[t_lo, t_hi2]`, which 
    covers the α-annulus high band).  The Ffun-level region bound suite 
    is DONE 0566 (`norm_ffun_le_of_norm_zeta_le` + 5 region lifts, 
    `‖ffun‖ ≤ ‖s−1‖·M`).  Remaining for the annulus `‖ffun‖` UPPER bound: the high-band `Re s` EDGES are 
    DONE 0568 and the thin-band `Re s ∈ (1, 1.07)` edge near s=1 is DONE 0569 
    (pole-term cancellation via `norm_riemannZeta_le_of_re_pos`, `‖ffun‖ ≤ 2`). 
    EVERY annulus point now has an `‖ffun‖` upper bound.  The assembly
    PREREQUISITES are DONE 0570: `‖s−1‖ ≤ R + √(1/4+T02²)` on the annulus,
    `ffun(0)=1/2` (with `ffun(1)=1`), and the GAP case-split engine
    `im_le_or_t_lo_le`.

    **J1-D13 assembly prerequisites (II) DONE 2026-12-26**
    (discovery 0571, unit 266, commit `6a65996`): `OnlineZetaAnnulusBound`
    (1866 → 2027 lines) gains 15 lemmas closing the `Re s` cases the
    `0 < Re s ≤ 1` GAP engine does not reach: the shared geometry helpers
    `norm_sub_C_sq`/`sqrt_le`/`Rin_ge_57_100`; the annulus outer-disk
    coordinate bounds `im_le_T02_add_R`/`T02_sub_R_le_im`/`re_ge_half_sub_R`
    (from `‖s−C‖ ≤ R` via `abs_le_of_sq_le_sq`); the region-2 / high-band
    side conditions `neg_67_10_le_half_sub_R`/`T02_add_R_le_709_50`/
`T02_add_R_le_143_10`/`neg_6_100_le_T02_sub_R`; the WIDE GAP
    `abs_im_sub_T02_ge_wide` for `(Re s−1/2)² ≤ (57/100)²` (covers the
    sliver `−7/100 < Re s ≤ 0` AND the right-edge `1 ≤ Re s ≤ 107/100`
    slices), its bottom floor `T02_sub_wide_gap_le` (exact reduction
    `502349·16 ≤ 7703²`), the case-split `im_le_or_one_le`
    (`Im s ≤ 6/100 ∨ 1 ≤ Im s`), and the ffun lifts
`norm_ffun_le_high_band_left`/`_right` of the 0568 edge bounds.  Traps:
    `simp` cannot unfold `C.re` (supply `hCre`); the squared outer-disk
    bounds need `mul_self_le_mul_self (norm_nonneg _)`; `linarith` needs
    `T02 = 707/100` when `T02` sits outside the sqrt; the draft's
    `R ≤ 709/100` was FALSE (R ≈ 7.0977).  Scratch `/tmp/asm0571.lean`
    clean; targeted + full build green (17454 jobs); axiom probe clean
    (all 15); four gates PASS.

    **J1-D13 whole-annulus NUMERIC assembly DONE 2026-12-27**
    (discovery 0572, unit 267, commit `6bb5f05`): `OnlineZetaAnnulusBound`
    (2027 → 2248 lines) gains the uniform bound
    `norm_ffun_le_on_annulus : Rin ≤ ‖s−C‖ ≤ R → ‖ffun s‖ ≤ ffunAnnulusM`
    with `ffunAnnulusM = (R+√(1/4+T02²))·(2·5040·16·(e²²·867/500))`
    ≈ 14.185·1.0e15 ≈ 1.4e16.  Region-2's constant ≈1.0e15 dominates every
    slice constant; the new slice `norm_ffun_le_disk_edge`
    (93/100 < Re s ≤ 1, |Im s| ≤ 6/100, s≠1 → ‖ffun‖ ≤ 2) is the 0569
    pole cancellation adapted to the left-of-1 edge.  The `Re s` case-split
    (107/100, −7/100, 0, 1, 93/100) crossed with the `Im` GAP split
    (`im_le_or_one_le` on the sliver/right edge, `im_le_or_t_lo_le` on
    0<Re s≤1) covers every annulus point; special points s=0 (ffun=1/2),
    s=1 (ffun=1) and the absolute edges (≤2) are ≤ ffunAnnulusM via
    `two_le_ffunAnnulusM`.  Traps: `linter.style.whitespace` flags unspaced
    fractions in a signature BINDER only (space
    `(2.7182818286 : ℝ) ^ 22 * (867 / 500)`); `abs_le.mpr` wants `-(c) ≤ x`
    (prove components by `linarith`); `positivity` cannot see through the
    `R`/`Δ` defs; pass `C` explicitly to dodge a metavariable trap;
    `div_le_iff₀` (subscript) is the Real form.  Scratch `/tmp/asm0572.lean`
    clean; targeted + full build green (17454 jobs, 0 errors); axiom probe
    clean; four gates PASS.

    **J1-D13 LOWER bound DONE 2026-12-27**
    (discovery 0573, unit 268, commit `b44c09d`): `OnlineZetaAnnulusBound`
    (2248 → 2292 lines) gains `norm_ffun_bounded_below_on_annulus :
    ∃ m > 0, ∀ s, R − 3/100 ≤ ‖s−C‖ ≤ R + 3/100 → m ≤ ‖ffun s‖`, the lower
    companion to `norm_ffun_le_on_annulus`, COMPLETING the D13 two-sided
    annulus `‖ffun‖` estimate.  Method: `ffun` is entire
    (`OnlineZetaPoleRemoved.ffun_diffAt`) and nonzero on the closed annulus
    (D12 `ffun_nonzero_annulus`, now imported from `OnlineZetaJ1Annulus` —
    no cycle, both were leaves), so the continuous `‖ffun ·‖` attains a
    positive minimum: the annulus is a closed subset of the compact
    `closedBall C (R+3/100)` (Heine–Borel in the proper space ℂ), hence
    compact; `IsCompact.exists_isMinOn` + `Filter.eventually_principal`
    extract the minimum, and D12 at the minimizer gives positivity.  NOT via
    the eta engine (which is circular).  Traps: `open Filter` shadows the
    set `IsBounded` (avoided via the closed-subset-of-compact route);
    dist→norm via `Complex.dist_eq`; `‖(R:ℂ)‖ = R` via `Complex.norm_real` +
    `Real.norm_eq_abs` + `abs_of_pos`; `ffun_diffAt.continuous` dot-notation
    fails → `Differentiable.continuous ffun_diffAt`; `Set.mem_setOf_eq`
    deprecated → `Set.mem_ofPred_eq`.  Scratch `/tmp/lower0573b.lean` clean;
    targeted + full build green (17454 jobs, 0 errors); axiom probe clean
    `[propext, Classical.choice, Quot.sound]`; four gates PASS.

    **J3 QUADRATURE CORE PORTED into formal/ 2026-12-27**
    (discovery 0574, unit 269, commit `13bbd17`): the two self-contained,
    Mathlib-only validated J3 machinery files move from `scripts/rh/validated/`
    into the built `formal/` tree as the core D15 quadrature prerequisites
    (orphan leaves, the J1 pattern — built by targeted build, not yet imported):
    `RhAttack.J3Shift` (from `contour_shift_fourier_decay.lean`) hosts
    `J3Shift.strip` + `J3Shift.norm_integral_exp_mul_le` (contour-shift
    Fourier-coefficient decay ‖∫₀^{2π} g·e^{-ikt} dt‖ ≤ 2π·M·e^{-kα'} for a
    2π-periodic `g` analytic and ≤ M on |Im t| < α); `RhAttack.TrapzAliasing`
    (from `trapz_aliasing.lean`) hosts the roots-of-unity aliasing core
    (`trapz_eq_tsum_fourierCoeffOn`, `norm_trapz_sub_fourierCoeffOn_zero_le`).
    Both import only Mathlib; ported byte-for-byte except a header provenance
    note. Targeted build green (8707 jobs, 0 warnings); full lake build green
    (17454 jobs — orphan leaves verified by the targeted build); axiom probe
    clean `[propext, Classical.choice, Quot.sound]`; four gates PASS.  The
    other validated files (`etaEuler_bridge`, `etaEuler_upper_bound`,
    `main_module_mechanisms`, `center_eval_*`) still depend on formal/ modules
    or serve later steps.

    **D14 h MACHINERY algebraic core 2026-12-27**
    (discovery 0575, unit 270, commit `5af930f`): new module
    `RhAttack/OnlineZetaJ3H.lean` (orphan leaf, the J1 pattern) lays the
    algebraic foundation for the J3 analytic continuation
    `h(t) = ffun(z(t))·ffun(w(t))`, `z(t) = C + R·e^{it}` the circle and `w`
    its reflection.  `ffun_conj : ffun (starRingEnd ℂ s) = starRingEnd ℂ (ffun s)`
    (off `s = 1` via `ffun_eq_off_one` + `_root_.riemannZeta_conj`; no
    `Gammaℝ_conj`/Ap3Fold needed); defs `circleZ`/`circleW`/`hfun`;
    `hfun_periodic` (2π-periodicity via `Complex.exp_eq_one_iff`); the
    conjugation bridge `starRingEnd_eq_conj` (`conj` is a `ComplexConjugate`-
    scope notation, NOT the constant `Complex.conj`); and the crown
    `hfun_eq_norm_sq : hfun t = ‖ffun (circleZ t)‖²` on the real axis (via
    `circleW_eq_conj_circleZ` + `ffun_conj` + `Complex.mul_conj'`), tying `h`
    to the quadrature integrand `g = log‖ffun‖ = ½·log h`.  Targeted build
    green (8767 jobs, 0 warnings); full lake build green (17454 jobs); axiom
    probe clean `[propext, Classical.choice, Quot.sound]`; four gates PASS
    (14/0).  Remaining D14: analyticity (entireness) + zero-freeness on
    `|Im t| < α`.

    **D14 analyticity (hfun entire) 2026-12-27**
    (discovery 0576, unit 271, commit `82cce34`): `OnlineZetaJ3H` now proves `h`
    is ENTIRE.  `ffun_analyticAt` (ffun entire via `ffun_analyticOnNhd`);
    `analyticAt_cexp` (bridge `Complex.exp_eq_exp_ℂ : Complex.exp =
    NormedSpace.exp` + `NormedSpace.exp_analytic`);
    `circleZ_analyticAt`/`circleW_analyticAt` (`(analyticAt_const (v := I)).mul
    analyticAt_id` for the phase, `AnalyticAt.comp` against `exp_analytic`,
    then `.mul`/`.add`); and `hfun_analyticAt`/`hfun_analyticOnNhd`
    (`hfun = (ffun ∘ circleZ)·(ffun ∘ circleW)` via `AnalyticAt.comp` + `.mul`).
    Traps: `AnalyticOnNhd 𝕜 f s` is definitionally `∀ x ∈ s, AnalyticAt 𝕜 f x`
    (the `.analyticAt` field projection fails - apply the hypothesis directly);
    `Complex.exp` and `NormedSpace.exp` are not syntactically equal.  Targeted
    build green (0 warnings in the module); full lake build green (17454 jobs);
    axiom probe clean `[propext, Classical.choice, Quot.sound]`; four gates PASS
    (14/0).  Remaining D14: zero-freeness of `h` on `|Im t| < α`.

    **D14 strip zero-freeness (structural) 2026-12-27**
    (discovery 0577, unit 272, commit `5d78632`): `OnlineZetaJ3H` now proves the
    structural strip zero-freeness `hfun_ne_zero_of_mem_strip`: if the `circleZ`
    image of `|Im t| < α` lies in the D12/D13 annulus `R − 3/100 ≤ ‖·−C‖ ≤ R +
    3/100`, then `h ≠ 0` there.  First factor by `ffun_nonzero_annulus` (D12);
    second by conjugation — `circleW_eq_starRingEnd_circleZ : circleW t =
    starRingEnd ℂ (circleZ (starRingEnd ℂ t))` (starRingEnd ring-hom + the
    involution `starRingEnd_self_apply`) and `ffun_conj`, with `|Im (conj t)| =
    |Im t|`.  New import `OnlineZetaJ1Annulus` (no circular dep).  Traps:
    `conj` is the `star` operation (no `Complex.conj_add`/`conj_mul` — use
    `map_add`/`map_mul` on `starRingEnd ℂ`); a header doc-comment must close
    `-/` not `/-`.  Targeted build green (0 warnings in the module); full lake
    build green (17454 jobs); axiom probe clean `[propext, Classical.choice,
    Quot.sound]`; four gates PASS (14/0).

    **D14 numeric α-annulus containment 2026-12-27**
    (discovery 0578, unit 273, commit `732c895`): **D14 COMPLETE.**
    `OnlineZetaJ3H` supplies the numeric half that 0577 left parametric:
    `alphaStrip : ℝ := 1/250`, `norm_circleZ_sub_C : ‖circleZ t − C‖ =
    R · exp (−t.im)`, the geometric `circleZ_norm_mem_annulus_of_alpha`, the
    margins `alphaStrip_lo`/`alphaStrip_exp_neg`/`alphaStrip_exp`, and
    `hfun_ne_zero_on_strip : |t.im| < 1/250 → hfun t ≠ 0`.  Both exp margins
    are MATHLIB NATIVE — `Real.one_sub_le_exp_neg` (1 − α ≤ exp (−α)) and
    `Real.exp_bound_div_one_sub_of_interval` (exp α ≤ 1/(1−α) for 0 ≤ α < 1) —
    superseding the hand-rolled `OnlineZetaArcPieceBase.exp_le_one_div`, which
    sits behind the heavy `OnlineZetaEtaUpperBand` import.  Afterwards both
    margins are exact rational arithmetic from `R_lt_71 : R < 71/10` (lower
    needs R ≤ 7.5, upper R ≤ 7.47); no floating-point constant enters the
    proof.  α₀ = 1/250 is near-optimal: the annulus permits up to
    log(1 + 3/(100 R)) ≈ 0.004217838572, and the slacks are 1.609e−3
    (R·α₀ = 0.028390633) and 1.495e−3 (R/249 = 0.028504652) against 3/100;
    1/240 was rejected as tighter (4.264e−4 / 3.027e−4).  Traps: `div_le_iff`
    does not exist at this pin (use `div_le_iff₀`); `linarith` cannot chain
    the nonlinear R · (250/249) = R + R · (1/249) — `rw` it into the
    hypothesis first; `simp [circleZ]` already closes the `circleZ`
    subtraction, so a trailing `ring` finds no goals.  Gates: targeted build
    green (9397 jobs, 0 module messages); full build green (17454 jobs) with
    warnings IDENTICAL to the 0576/0577 baseline at 2054 (the earlier "~350"
    figure was mis-scoped to rebuilt deps only) and zero mentioning J3H;
    axiom probe clean for all SEVEN new lemmas; four gates 14 PASS / 0 FAIL.

    **D15a g′-route machinery 2026-12-27**
    (discovery 0579, unit 274, commit `80f3dd7`): new orphan-leaf module
    `OnlineZetaJ3G.lean` (127 lines) opens D15 on the **g′-route**, which is
    forced because Mathlib has NO "zero-free + simply connected ⇒ analytic
    log" theorem — the branch `L = (1/2)·log h` cannot be taken directly.
    Instead `g′ = (1/2)·h′/h` is analytic wherever `h` is analytic and nonzero,
    and D14 supplies exactly those facts.  New: `norm_starRingEnd` (isometry),
    `norm_hfun_ge_on_strip : ∃ m′ > 0, |Im t| < 1/250 → m′ ≤ ‖hfun t‖` (both
    factors of `h` are `‖ffun‖` at annulus points — the second via
    `circleW t = conj (circleZ (conj t))`, conjugation preserving |Im| — so the
    D13 compactness minimum gives `m²`), `gprime`, `gprime_analyticOnNhd`
    (from `AnalyticAt.deriv` + `AnalyticAt.div`), `deriv_hfun_periodic` /
    `gprime_periodic` (via `deriv_comp_add_const` + `funext hfun_periodic`),
    and `gprime_norm_le : ‖g′ t‖ ≤ D/(2·m′)` kept PARAMETRIC in the derivative
    bound `D`, which D15b supplies by a Cauchy estimate.  Traps:
    `analyticAt_const`'s implicit is `v` not `c`; `show` trips
    `linter.style.show` when restating a definitional unfolding (use a named
    `have` + `exact`); `gcongr` cannot chain the two division steps — clear
    denominators with `le_div_iff₀`/`div_le_one`.  Gates: targeted build green
    (9407 jobs, 0 module messages); full build green (17454 jobs, warnings
    identical to the 2080 baseline, zero mentioning J3G); axiom probe clean for
    all SIX lemmas; four gates 14 PASS / 0 FAIL.

    **D15b strip derivative bound 2026-12-27**
    (discovery 0580, unit 275, commit 477a9a8): `OnlineZetaJ3G` grows 127 → 212
    lines with `continuous_deriv_hfun`, `exists_deriv_hfun_norm_le : ∃ D,
    |Im t| < 1/250 → ‖deriv hfun t‖ ≤ D`, and `exists_gprime_norm_le : ∃ M′,
    ‖g′ t‖ ≤ M′`, the last discharging D15a's parametric `D`.  **A real gap was
    found and routed around**: the obvious Cauchy-estimate route needs `‖ffun‖`
    bounded on the FULL strip image, whose top radius is `R·e^{α₀} ≈ R + 0.028`,
    but `norm_ffun_le_on_annulus` is stated only for `Rin ≤ ‖s − C‖ ≤ R` (with
    `Rin = R − 3/100`) — its range STOPS AT R and does not cover the outer
    sliver `(R, R + 0.028]` the strip actually reaches.  Instead: `h` is entire
    and 2π-periodic, so `deriv hfun` is continuous and 2π-periodic in the real
    direction; `IsCompact.bddAbove_image` on `closedBall 0 (2π + α₀)` bounds it
    there, every strip point reduces into that ball via `n := ⌊t.re/(2π)⌋`,
    `w := t − n·(2π:ℂ)` (`w.im = t.im`, `0 ≤ w.re < 2π`, so `‖w‖ ≤ 2π + α₀`),
    and `Function.Periodic.sub_int_mul_eq` transports the bound back.  The
    bound is DELIBERATELY existential and costs nothing: `J3Shift` takes its `M`
    as a variable, and the certified magnitudes come from the Python layer.
    New traps: omitting `open OnlineZetaJ3H` surfaces as a STUCK
    `TopologicalSpace ?m` rather than an unknown identifier; an apostrophe in a
    `set … with` name breaks the parser; `Complex.re_add_im` is
    decomposition-on-the-LEFT so rewriting a bare `z` needs `.symm` (the wrong
    direction mangles nested `z.re`/`z.im`).  Gates: targeted build green (0
    module messages); full build green, warning SET byte-identical to baseline
    (and the baseline is 2080, not 2054 — the old figure was a narrower grep),
    zero `sorryAx`; axiom probe clean for all FIVE J3G lemmas; four gates
    14 PASS / 0 FAIL, signature identical to baseline.

    **D15c instantiated contour shift 2026-12-27**
    (discovery 0581, unit 276, commit 92dbe6a): `OnlineZetaJ3G` grows 212 → 260
    lines with `alphaShift := alphaStrip / 2` (plus `alphaStrip_pos`,
    `alphaShift_nonneg`, `alphaShift_lt`), `norm_integral_gprime_exp_mul_le :
    0 ≤ α' < alphaStrip → ‖∫₀^{2π} g′(x)·e^{-ikx} dx‖ ≤ 2π·M′·e^{-kα'}`,
    `exists_norm_integral_gprime_exp_mul_le` (existential in `M`, the shape
    `TrapzAliasing` consumes), and the concrete instance at `alphaShift =
    1/500`.  **D15a + D15b + D15c now discharge the contour shift's three
    hypotheses** — analyticity on the strip (`gprime_analyticOnNhd`),
    `2π`-periodicity (`gprime_periodic`), and a uniform strip bound
    (`exists_gprime_norm_le`) — so the exponential Fourier decay controlling
    the trapezoid-rule aliasing error is a theorem rather than a plan line.
    The only friction was a coercion: `J3Shift` states periodicity with a REAL
    period `(2 * π : ℝ)` while `gprime_periodic` is ℂ-native, and
    `exact_mod_cast gprime_periodic t` closes it.  `α'` stays PARAMETRIC so a
    later increment can retarget the depth by repoving only the three
    `alphaShift` lemmas.  Gates: scratch green first try (unlike D15b's four
    iterations — pure instantiation has no new estimate to get wrong);
    targeted build green (0 module messages); full build green, warning SET
    byte-identical to baseline, 0 `sorryAx`; axiom probe clean for all five
    lemmas; four gates 14 PASS / 0 FAIL, signature identical to baseline.

    **D15d branch-free real integrand 2026-12-27**
    (discovery 0582, unit 277, commit fb9a00f): the obstruction flagged at 0581
    is **DISSOLVED**.  The worry was that integration by parts `ĝ(k) = ĝ′(k)/(ik)`
    needs `g` itself as an actual function, and that building it would require
    the analytic log branch Mathlib does not have.  Resolution: the missing
    branch theorem obstructs only the continuation of `g` INTO THE STRIP.  On
    the real axis there is nothing to choose — `‖ffun(z(t))‖` is a positive
    REAL, so `Real.log` applies canonically.  The geometric fact that makes it
    work: the real circle sits at distance EXACTLY `R` from `C`
    (`norm_circleZ_sub_C` at `Im t = 0` gives `R·exp 0 = R`), so it never leaves
    the D13 annulus and BOTH D13 bounds apply on it — `m ≤ ‖ffun‖ ≤ ffunAnnulusM`
    — making `gCircle` total, continuous, 2π-periodic and bounded with no branch
    data.  `OnlineZetaJ3G` grows 260 → 347 lines; the key new fact is
    **`hfun_eq_exp_two_gCircle : hfun(t) = exp(2·g t)`**, the bridge tying the
    branch-free real `g` to the analytic `h`, which is the seam D16's Jensen
    wiring will need.  Two process notes recorded: (i) the standing genuine-error
    filter `grep -v '^[0-9]*:warning:'` is WRONG here because Lake prefixes lines
    with a file PATH, not a line number, so it reported 21 phantom errors — the
    correct filter is `grep 'error:' | grep -v 'warning:' | grep -v 'info:'`,
    giving 0 (baseline also 0); (ii) `Rin` must be unfolded before `linarith`
    sees `Rin ≤ R`.  Gates: scratch green in two iterations; targeted build green
    (0 module messages); full build green, warning SET byte-identical to
    baseline, 0 `sorryAx`; axiom probe clean for all seven lemmas; runtime gates
    14 PASS / 0 FAIL, signature identical to baseline.

    **D15e reflection identity 2026-12-27**
    (discovery 0583, unit 278, commit 1e2bd81): `OnlineZetaJ3G` grows 347 → 385
    lines with **`hfun_starRingEnd : hfun(conj t) = conj(hfun t)`**.  Conjugation
    SWAPS the two circles (`conj(w t) = z(conj t)`, and dually by
    `starRingEnd_self_apply` involutivity) and `ffun` already commutes with
    conjugation, so the product `f(z t)·f(w t)` is carried to itself.  This is
    the STRUCTURAL reason `h` is real on the real axis — independent of the
    analytic route through `hfun_eq_norm_sq` — and it is precisely the
    integration-by-parts hypothesis: `g′ = (1/2)h′/h` must be real on ℝ to serve
    as the real derivative of the real integrand `gCircle`.  Both routes to
    reality are now in the build as separate same-statement lemmas
    (`hfun_im_zero_of_real` / `hfun_im_zero_of_real_analytic`), so the redundancy
    is visible rather than asserted.  **Scope honestly bounded: this lands the
    identity, not the integration by parts.**  The remaining step — transporting
    `deriv hfun` to the REAL derivative of `t ↦ hfun(t)` — needs the real→ℂ
    derivative bridge, and a probe hit a scalar-tower mismatch
    (`NormedSpace ℂ ℝ` fails; `hasFDerivAt.comp` wants a `HasFDerivAt`, not a
    CLM).  That is an ordinary unresolved proof step, NOT a structural
    obstruction like the D15d branch question was.  Reuse note: both swap lemmas
    are derived from the EXISTING `circleW_eq_starRingEnd_circleZ` in two lines
    each instead of re-proving a `map_add/map_mul/exp` chain (the first attempt
    left an unreduced `(starRingEnd ℂ) ↑R`).  Gates: scratch green after one
    fix; targeted build green (0 module messages); full build green, warning SET
    byte-identical to baseline, 0 `sorryAx`, 0 genuine errors; axiom probe clean
    for all four lemmas; runtime gates 14 PASS / 0 FAIL, signature identical.

    **D15f real→ℂ derivative bridge 2026-12-27**
    (discovery 0584, unit 279, commit d8abd26): `OnlineZetaJ3G` grows 385 → 438
    lines with **`deriv_hfun_im_zero_of_real : (deriv hfun (t:ℂ)).im = 0`** —
    the real→ℂ derivative bridge that D15e left as the remaining ordinary step.
    The key is Mathlib's **`HasDerivAt.real_of_complex`** (a complex derivative
    restricts to the real derivative of the real part); there is no direct `.im`
    version, but `((-I)·z).re = z.im` (`neg_I_mul_re`) converts the imaginary
    part into a real part.  Applying it to the holomorphic −I·h (derivative
    −I·h′) shows the real derivative of `x ↦ (h x).im` equals `h′.im`; but `h`
    is real on ℝ (D15e), so that function is zero, its derivative is 0, and
    `HasDerivAt.unique` forces `h′.im = 0`.  Hence `deriv hfun` — and so
    `gprime = (1/2)h′/h` (`gprime_im_zero_of_real`) — is REAL on the real axis,
    exactly the hypothesis the integration by parts `ĝ(k) = ĝ′(k)/(ik)` needs.
    Supporting bridges: `hfun_re_pos` and `gCircle_eq_half_log : g(t) =
    (1/2)·log((h t).re)`.  The 0583 probe mismatch (`NormedSpace ℂ ℝ`,
    `hasFDerivAt.comp`) was the wrong API — the high-level `real_of_complex`
    needs no scalar-tower instance — confirming an ordinary step, not a
    structural obstruction.  Gates: scratch green after two fixes (both needed
    `← Complex.ofReal_pow` first, coercion-inside-power); targeted build green
    (0 module messages); full build green (17454 jobs), warning SET
    byte-identical to baseline (2080), 0 genuine errors; axiom probe clean for
    all four lemmas; runtime gates 14 PASS / 0 FAIL, CROSS-CHECK PASS, E7a
    replayed.

    **D15g real derivative of the integrand 2026-12-27**
    (discovery 0585, unit 280, commit 57cc3b9): `OnlineZetaJ3G` grows 438 → 475
    lines with **`gCircle_hasDerivAt : HasDerivAt gCircle ((gprime (t:ℂ)).re) t`**
    — the REAL derivative of the J3 quadrature integrand itself, the last
    analytic hypothesis the integration by parts needs.  D15f's
    `gCircle_eq_half_log` writes `g(t) = (1/2)·Real.log((h t).re)`; differentiate
    via `HasDerivAt.real_of_complex` (for `x ↦ (h x).re`) then `HasDerivAt.log`
    (valid since `(h t).re > 0`), then `.const_mul (1/2)`.  `gCircle_deriv_coe`
    records `((deriv gCircle t : ℝ) : ℂ) = gprime (t:ℂ)` — since `gprime` is real
    on ℝ, the real derivative of `g`, coerced, IS `gprime`, so the mode-`k`
    integral D15c bounded is exactly the Fourier integral of `g′`.  Trap: `(deriv
    gCircle t : ℂ)` mis-elaborates (expects `gCircle : ℝ → ℂ`); ascribe the inner
    derivative as ℝ first.  Gates: scratch green after two fixes; targeted build
    green (0 module messages); full build green (17454 jobs), warning SET
    byte-identical to baseline (2080), 0 genuine errors; axiom probe clean for
    all three lemmas; runtime gates 14 PASS / 0 FAIL, CROSS-CHECK PASS, E7a
    replayed.

    **D15h integration by parts 2026-12-27**
    (discovery 0586, unit 281, commit 02a8798): `OnlineZetaJ3G` grows 475 → 521
    lines with **`fourierCoeffOn_gCircle : ĝ(k) = ĝ′(k)/(k·I)`** for `k ≠ 0` —
    the integration by parts that transfers the D15c exponential Fourier decay
    from `g′` back to `g`.  Driven by Mathlib's `fourierCoeffOn_of_hasDerivAt`
    (Analysis/Fourier/AddCircle.lean): the boundary term `gCircle(2π) −
    gCircle(0)` vanishes by `gCircle_periodic`, leaving `ĝ(k) = ĝ′(k)/(k·I)`
    after `field_simp`/`ring`.  Two helpers: `hasDerivAt_gCircle_coe` (the
    ℂ-valued integrand differentiates to `gprime`, via `gCircle_hasDerivAt` +
    `HasDerivAt.ofReal_comp`) and `gprime_continuousOn_Icc` (analytic on the
    strip ⊇ ℝ, hence interval integrable).  `norm_fourierCoeffOn_gCircle :
    ‖ĝ(k)‖ = ‖ĝ′(k)‖/‖(k:ℂ)‖` is the bridge to the decay estimate.  Trap:
    `field_simp` leaves coercions `↑(π·2)`, `↑0` that `ring` cannot relate —
    `push_cast` first.  Gates: scratch green; targeted build green (0 module
    messages); full build green (17454 jobs), warning SET byte-identical to
    baseline (2080), 0 genuine errors; axiom probe clean for all four lemmas;
    runtime gates 14 PASS / 0 FAIL, CROSS-CHECK PASS, E7a replayed.

    **D15i-1 derivative Fourier decay 2026-12-27**
    (discovery 0587, unit 282, commit 86f8093): `OnlineZetaJ3G` grows 521 → 559
    lines with **`norm_fourierCoeffOn_gprime_coe_le : ‖ĝ′(k)‖ ≤ M′·e^{-kα'}`** for
    `0 ≤ α' < alphaStrip`, `k : ℕ` — the D15c contour-shift bound read as a
    Fourier-coefficient decay of the integrand derivative `g′`.  Foundation
    `fourier_neg_coe (private) : fourier(-k) x = exp(-k·x·I)` on the real 2π-circle
    (from `fourier_coe_apply`) matches D15c's integrand exactly.  Proof:
    `fourierCoeffOn_eq_integral` + `intervalIntegral.integral_congr` (after
    `beta_reduce`) + `norm_smul_of_nonneg` + the D15c bound.  Traps: `•` (prec 73)
    binds tighter than `/` (70) so the scalar needs parentheses; `integral_congr`
    leaves beta-redexes needing `beta_reduce`; the module opens only `Complex` (not
    `Real`), so `Real.pi`/`Real.exp` are explicit.  Gates: scratch green; targeted
    build green (0 module messages); full build green (17454 jobs), warning SET
    byte-identical to baseline (2080), 0 genuine errors; axiom probe clean; runtime
    gates 14 PASS / 0 FAIL, CROSS-CHECK PASS, E7a replayed.

    **D15i-2 conjugate symmetry + k:ℤ derivative Fourier decay 2026-12-27**
    (discovery 0588, unit 283, commit 249484b): `OnlineZetaJ3G` grows 559 → 612
    lines with **`norm_fourierCoeffOn_gprime_coe_le_int : ‖ĝ′(k)‖ ≤ M′·e^{-|k|α'}`**
    for ALL `k : ℤ` — the D15i-1 decay extended to negative modes.  Key identity
    **`fourierCoeffOn_gprime_coe_neg : ĝ′(-n) = conj(ĝ′(n))`** (since `g′` is real on
    ℝ, D15f): push `conj` through the `fourierCoeffOn` integral via `fourier_neg`,
    `intervalIntegral.intervalIntegral_conj`, and `intervalIntegral.integral_congr`
    (pointwise `fourier(n) x • g′(x) = conj(fourier(-n) x • g′(x))`, closed by `simp`
    with `gprime_coe_conj` + `map_mul` + `smul_eq_mul`).  The k:ℤ decay case-splits on
    the sign of k (`by_cases`), `omega` for the `natAbs` coercions, `norm_starRingEnd`
    (`‖conj z‖ = ‖z‖`) for negative modes.  Traps: `conj` is the scoped `ComplexConjugate`
    notation `starRingEnd _` (added `open scoped ComplexConjugate`); there is NO
    `Complex.conj` constant; `intervalIntegral_conj` needs the `intervalIntegral.` prefix;
    `rw [← h1]` rewrites inside `k.natAbs` — rewrite forward instead.  Gates: scratch
    green; targeted build green (0 module messages); full build green (17454 jobs),
    warning SET identical to baseline (2080), 0 genuine errors; axiom probe clean
    ([propext, Classical.choice, Quot.sound]); runtime gates 14 PASS / 0 FAIL,
    CROSS-CHECK PASS, E7a replayed.

    **D15i-3 integrand Fourier decay for all k : ℤ 2026-12-27**
    (discovery 0589, unit 284, commit 30555e5): `OnlineZetaJ3G` grows to 674
    lines with three lemmas landing the g-side Fourier decay for ALL `k : ℤ`.
    **`norm_fourierCoeffOn_gCircle_coe_le_int_of_ne_zero`** (k ≠ 0): the D15h IBP
    `‖ĝ(k)‖ = ‖ĝ′(k)‖/‖(k:ℂ)‖` transfers the D15i-2 derivative decay, and
    `‖(k:ℂ)‖ = |k| ≥ 1` makes `div_le_self` help.  **`norm_fourierCoeffOn_gCircle_coe_zero_le`**
    (k = 0): `ĝ(0) = (1/2π)∫ g` bounded by `sup_t ‖g(t)‖` via
    `intervalIntegral.norm_integral_le_of_norm_le_const`.  Capstone
    **`norm_fourierCoeffOn_gCircle_coe_le_int : ‖ĝ(k)‖ ≤ max(M′,C)·e^{-|k|α'}`** for every
    `0 ≤ α' < alphaStrip`, combining the two cases under `max M′ C`.  Traps:
    `mul_le_iff_le_div` does not exist (use `mul_le_mul_of_nonneg_left` + `field_simp`);
    `norm_integral_le_of_norm_le_const` concludes `C·|b−a|` with implicit endpoints;
    `rw [hk]` correctly replaces k inside `k.natAbs` (unlike D15i-2); `beta_reduce`
    after `integral_congr`.  Gates: scratch green; targeted build green (0 module
    messages); full build green (17434 jobs), warning SET identical to baseline
    (2080), 0 genuine errors; axiom probe clean ([propext, Classical.choice,
    Quot.sound]); runtime gates 14 PASS / 0 FAIL, CROSS-CHECK PASS, E7a replayed.

    **D15i-4 hdec assembly 2026-12-27**
    (discovery 0590, unit 285, commit 5e3b7ee): `OnlineZetaJ3G` grows to 704
    lines with **`exists_fourierCoeffOn_gCircle_coe_le : ∃ M α, 0 < α ∧ α < alphaStrip ∧
    ∀ k : ℤ, ‖ĝ(k)‖ ≤ M·e^{-|k|α}`** — the `hdec` hypothesis for the trapezoid/aliasing
    consumer.  Construction: obtain `M′` via `exists_gprime_norm_le` and `lo, hi` via
    `exists_gCircle_bdd`; set `M = max M′ (max |lo| |hi|)`, `α = alphaShift`; the integrand
    bound `|gCircle t| ≤ max |lo| |hi|` follows from `lo ≤ gCircle t ≤ hi` via `abs_le.mpr`;
    the D15i-3 capstone supplies the decay.  Helper `alphaShift_pos : 0 < alphaShift` added
    (the consumer needs strict positivity).  Gates: scratch green; targeted build green (0
    module messages); full build green (17434 jobs), warning SET identical to baseline (2080),
    0 genuine errors; axiom probe clean ([propext, Classical.choice, Quot.sound]); runtime
    gates 14 PASS / 0 FAIL, CROSS-CHECK PASS, E7a replayed.

    **D15i-5 hser 2026-12-28**
    (discovery 0591, unit 286, commit 1c053e6): `OnlineZetaJ3G` grows to 820
    lines with three lemmas completing the trapz `hser` hypothesis:
    **`liftIoc_periodic_coe`** (lift agreement `AddCircle.liftIoc (2π) 0 f x = f x`
    for 2π-periodic `f`), **`summable_fourierCoeffOn_gCircle`** (`Summable` from the
    D15i-4 decay via `Summable.of_nat_of_neg_add_one` + geometric majorant), and
    **`hser_gCircle`** (`HasSum (fun k => ĝ(k)·cexp(k·x·I)) (gCircle x)`).  The core
    bridge is `fourierCoeff_liftIoc_eq` (Mathlib AddCircle.lean:388), which normalizes
    the period and avoids the dependent-typeclass swamp around the internal `Fact`
    instance in `fourierCoeffOn`.  The pointwise sum needs `f` bundled as a
    `ContinuousMap` (`has_pointwise_sum_fourier_series_of_summable` expects
    `C(AddCircle T, ℂ)`); continuity comes from `AddCircle.liftIoc_zero_continuous`.
    Gates: scratch green; targeted build green (0 module messages); full build green
    (17454 jobs), warning SET identical to baseline (2080), 0 genuine errors; axiom
    probe clean ([propext, Classical.choice, Quot.sound]); runtime gates 14 PASS /
    0 FAIL, CROSS-CHECK PASS, E7a replayed.

    **D15i-6 trapz instantiation 2026-12-28**
    (discovery 0592, unit 287, commit b9d030d): `OnlineZetaJ3G` grows to 853
    lines with **`trapz_gCircle_error (N : ℕ) (hN : 1 ≤ N) : ∃ M α, 0 ≤ M ∧ 0 < α ∧
    ‖(N:ℂ)⁻¹·∑_{j<N} gCircle(2πj/N) − ĝ(0)‖ ≤ 2M·e^{-Nα}/(1−e^{-Nα})`** — the
    trapezoid quadrature error bound, instantiating
    `TrapzAliasing.norm_trapz_sub_fourierCoeffOn_zero_le` at
    `g := fun t => (gCircle t : ℂ)`.  `M, α` come from D15i-4; `0 ≤ M` from the
    decay at `k = 0`; `hser` from D15i-5.  The module now imports
    `RhAttack.TrapzAliasing` (no circularity).  Traps: the `Fact (0 < 2π)`
    instance is not global, so `hser_gCircle` is applied as `@hser_gCircle _ x`
    with a local `have hinst` (a `haveI` trips `linter.style.haveILetI`);
    `push_neg` is deprecated (use `not_le.mp`); the two `two_pi_pos` proofs are
    definitionally interchangeable in `fourierCoeffOn` (`rfl`).  Gates: scratch
    green; targeted build green (0 module messages); full build green (17454
    jobs), warning SET identical to baseline (2080), 0 genuine errors; axiom
    probe clean ([propext, Classical.choice, Quot.sound]); runtime gates 14 PASS /
    0 FAIL, CROSS-CHECK PASS, E7a replayed.

    **D16a Jensen wiring 2026-12-28**
    (discovery 0593, unit 288, commit 3dbf761): new module
    `OnlineZetaJensen.lean` (59 lines) lands **`circleAverage_log_norm_ffun :
    Real.circleAverage (fun s => Real.log ‖ffun s‖) C R = ∑ᶠ u, divisor ffun
    (closedBall C |R|) u * Real.log (R * ‖C - u‖⁻¹) + Real.log ‖ffun C‖`**
    (Mathlib `AnalyticOnNhd.circleAverage_log_norm`) plus the subtracted form
    `circleAverage_sub_log_norm_ffun` (A = divisor sum) and helpers `C_eq_C0`
    (DiskGeom centre = J2 point C0), `ffun_C_ne_zero`, `R_ne_zero`.  Traps:
    `circleAverage` is `Real.circleAverage`; `divisor` is `MeromorphicOn.divisor`;
    `apply Complex.ext <;> simp <;> norm_num` trips `unnecessarySeqFocus` (use
    per-goal bullets); a missing trailing newline trips `linter.style.whitespace`.
    Gates: scratch green; targeted build green (0 module messages); full build
    green (17454 jobs), warning SET identical to baseline (2080), 0 genuine
    errors; axiom probe clean ([propext, Classical.choice, Quot.sound]); runtime
    gates 14 PASS / 0 FAIL, CROSS-CHECK PASS, E7a replayed.

    What remains: the D13 two-sided annulus estimate is COMPLETE (upper 0572,
    lower 0573), the J3 quadrature core is ported (0574), **D14 is COMPLETE**
    (0575 algebraic core: conjugate symmetry, circle/h defs, 2π-periodicity,
    real-axis identity `h = ‖ffun‖²`; 0576 analyticity: `h` entire; 0577
    structural strip zero-freeness; 0578 numeric α-annulus containment — `h`
    zero-free on |Im t| < 1/250), **D15a** lands the g′-route machinery (0579),
    **D15b** supplies the strip derivative bound (0580), **D15c** instantiates
    the contour shift (0581), **D15d** supplies the integrand itself as a
    branch-free real function (0582), and **D15e** supplies the reflection
    identity making `h` manifestly real on ℝ (0583), and **D15f** lands the
    real→ℂ derivative bridge making `h′` and `g′` real on ℝ (0584), **D15g**
    supplies the real derivative of the integrand, `g′` itself (0585), and
    **D15h** lands the integration by parts `ĝ(k) = ĝ′(k)/(k·I)` (0586), and
    **D15i-1** begins the aliasing instantiation with the derivative Fourier decay
    `‖ĝ′(k)‖ ≤ M′·e^{-kα'}` (0587), and **D15i-2** extends it to all `k : ℤ` via the conjugate symmetry
    `ĝ′(-n) = conj(ĝ′(n))` (0588); **D15i-3** lands the g-side Fourier decay for all
    `k : ℤ` under the dominating constant `max(M′,C)` (0589), and **D15i-4** assembles the
    `hdec` hypothesis `∃ M α, 0 < α < alphaStrip, ∀ k, ‖ĝ(k)‖ ≤ M·e^{-|k|α}` (0590).  Every
    analytic hypothesis of the J3 pipeline is now discharged and the Fourier
    decay transfers from `g′` to `g` for all `k : ℤ`, with the decay hypothesis packaged as an
    existential.  **D15i-5** lands the aliasing/trapezoid `hser` hypothesis (0591): `Summable`
    from the decay, then pointwise `hser` via `has_pointwise_sum_fourier_series_of_summable`.
    **D15i-6** instantiates the trapezoid consumer, bounding the quadrature error for
    `gCircle` at every `N ≥ 1` (0592); **D16a** opens the disk-count phase with the
    Jensen wiring `circleAverage_log_norm_ffun` in the new module `OnlineZetaJensen`
    (0593).  **D16b** lands the zero-localization core (0594): zeros of `ffun` in
    `closedBall C |R|` lie strictly inside `Rin = R − 3/100` (the J1 annulus
    `R − 3/100 ≤ ‖z − C‖ ≤ R + 3/100` is zero-free), divisor support points are
    zeros, the divisor of the entire `ffun` is nonnegative, and the termwise Jensen
    comparison `divisor_mul_log_ge` gives every divisor term the `log(R/Rin)` weight.
    **D16c** completes the counting machinery (0595): `cast_zeroCount` and the
    weighted comparison `(zeroCount C R ffun : ℝ)·log(R/Rin) ≤ S` (the Jensen
    divisor sum), and the combination `zeroCount_eq_one_of_divisorSum_bounds`:
    `0 < S < 2·log(R/Rin)` forces `zeroCount C R ffun = 1`.  **D16d-step1** lands
    the Jensen↔Fourier bridge (0596): `circleAverage_log_norm_eq_fourierCoeffOn_zero`
    in `OnlineZetaJ3G` — `(circleAverage (log‖ffun‖) C R : ℂ) = fourierCoeffOn (2π) gCircle 0`
    — identifying the circle mean with the 0-th Fourier coefficient that the D15i-6
    trapz/aliasing error bound controls.  **D16d-step2** lands the
    trapz→circleAverage consolidation (0597):
    `norm_trapz_sub_circleAverage_le` in `OnlineZetaJ3G` — the trapezoid
    sum bounds the circle mean with the explicit aliasing error, the bridge
    rewriting the Fourier-0 coefficient into the circle mean.  Next: the
    **D16d-numeric-23 (0620, unit 315)** lands the twenty-third
    m-pinning piece: `OnlineZetaEta6Mid` proves the middle-right
    bound `‖ffun s‖ ≥ ‖s - 1‖ / 45` for `1 ≤ Re s ≤ 9/5`,
    `|Im s| ≤ 6/100` (K=4 eta engine, `OnlineZetaGammaMid`
    Part B widened to `σ ≤ 9/5`).
    **D16d-numeric-22 (0619, unit 314)** lands the twenty-second
    m-pinning piece: `OnlineZetaMpinThinBand3` widens the
    thin band to `|Im| ≤ 6/100` (`‖ζ s‖ ≥ 1/1000`,
    `‖ffun s‖ ≥ 7/100000`).
    **D16d-numeric-21 (0618, unit 313)** lands the twenty-first
    m-pinning piece: `OnlineZetaMpinHighBandHi2` proves the
    high-band absolute bound `‖ffun s‖ ≥ 1411/300000` at the
    GAP edge `1411/100 ≤ Im s`.
    **D16d-numeric-20 (0617, unit 312)** lands the twentieth
    m-pinning piece: `OnlineZetaMpinHighBandHi` widens the
    high-band arc bound to `1411/100 ≤ Im s` (the annulus GAP
    edge).
    **D16d-numeric-19 (0616, unit 311)** lands the nineteenth
    m-pinning piece: `OnlineZetaMpinGap` proves the annulus
    GAP case-split (`Im s ≤ 3/100` or `1411/100 ≤ Im s` for
    `0 < Re s ≤ 1`).
    **D16d-numeric-18 (0615, unit 310)** lands the eighteenth
    m-pinning piece: `OnlineZetaMpinLeftArc6` converts the
    pinned FE bound into the absolute far-left form
    `‖ffun s‖ ≥ 2·(1/5764801)·(18101/170000)·(4/25)·(9/5)`.
    **D16d-numeric-17 (0614, unit 309)** lands the seventeenth
    m-pinning piece: `OnlineZetaMpinHighBand2` converts the
    high-band relative bound into the absolute form
    `‖ffun s‖ ≥ 707/100000` on the sphere, `0 < Re s ≤ 1`,
    `T0 ≤ Im s`.
    **D16d-numeric-16 (0613, unit 308)** lands the sixteenth
    m-pinning piece: `OnlineZetaMpinThinBand2` converts the
    thin-band relative bound into the absolute form
    `‖ffun s‖ ≥ 7/100000` for `0 < Re s ≤ 93/100`, `|Im s| ≤ 3/100`.
    **D16d-numeric-15 (0612, unit 307)** lands the fifteenth
    m-pinning piece: `OnlineZetaMpinRightArc2` converts the
    right-arc relative bound into the absolute form
    `‖ffun s‖ ≥ (18101/170000)·(4/5)` for `9/5 ≤ Re s`.
    **D16d-numeric-14 (0611, unit 306)** lands the fourteenth
    m-pinning piece: `OnlineZetaMpinM` pins the trapz decay constant
    concretely given an explicit annulus lower bound `m` (`M_of_m`,
    `α = alphaShift = 1/500`).  Next: prove a concrete annulus lower
    bound `m` (m-pinning assembly) and certify `trapz_N`.
    **D16d-numeric-13 (0610, unit 305)** lands the thirteenth
    m-pinning piece: `OnlineZetaMpinD3` instantiates D-pinning with
    `B = ffunAnnulusM_142`, giving `‖deriv hfun t‖ ≤
    ffunAnnulusM_142² / alphaStrip` on the strip via sphere-image annulus
    membership at `R - 6/100 .. 71/5`.  Next: the certified trapezoid
    sum `trapz_N`.
    **D16d-numeric-12 (0609, unit 304)** lands the twelfth
    m-pinning piece: `OnlineZetaAnnulusBound` now proves the
    widened-annulus upper bound `norm_ffun_le_on_annulus_low` (inner
    radius `R - 6/100`, outer `71/5`, bound `ffunAnnulusM_142`); the
    sphere-image range dips below `Rin`, so the inner radius is widened.
    It also restores the D13 base upper bound `norm_ffun_le_on_annulus`
    (renamed away in 0608; needed by `OnlineZetaJ3G`).  Next: instantiate
    D-pinning with `B = ffunAnnulusM_142`.
    **D16d-numeric-11 (0608, unit 303)** lands the eleventh
    m-pinning piece: `OnlineZetaAnnulusBound` now proves the
    enlarged-annulus bound `norm_ffun_le_on_annulus_142` at
    radius `71/5` with all slice bounds re-proved at
    `|Im| ≤ 22`.  Next: instantiate D-pinning with
    `B = ffunAnnulusM_142`.
    **D16d-numeric-10 (0607, unit 302)** lands the tenth
    m-pinning piece: `OnlineZetaMpinD2` proves the
    sphere-image radius bounds `‖circleZ z − C‖ ≤ R·exp(2·alphaStrip)`
    (and the `circleW` analogue).  Next: extend the annulus
    upper bound to `R·exp(2·alphaStrip)`.
    **D16d-numeric-9 (0606, unit 301)** lands the ninth
    m-pinning piece: `OnlineZetaMpinD` proves the parametric
    D-pinning `‖deriv hfun t‖ ≤ B²/alphaStrip` via the Cauchy
    estimate (`norm_deriv_le_of_forall_mem_sphere_norm_le`).
    Next: pin `B = ffunAnnulusM` on the enlarged annulus.
    **D16d-numeric-8 (0605, unit 300)** lands the eighth
    m-pinning piece: `OnlineZetaMpinLeftArc5` proves
    `‖Γ(1−s)‖ ≥ 8/25` on the far-left thin band and the
    fully-pinned far-left ζ bound with all archfactors
    concrete.  Next: D-pinning via ζ′.
    **D16d-numeric-7 (0604, unit 299)** lands the seventh
    m-pinning piece: `OnlineZetaMpinLeftArc4` proves
    `‖cos(π(1−s)/2)‖ ≥ 1/2` on the far-left thin band
    (`−1 ≤ Re s ≤ −4/5`) and the far-left ζ bound with
    cos pinned.  Next: pin `‖Γ(1−s)‖ ≥ 1`, then D-pinning.
    **D16d-numeric-6 (0603, unit 298)** lands the sixth
    m-pinning piece: `OnlineZetaMpinLeftArc3` proves the
    far-left-arc bound `‖ζ s‖ ≥ 2·(2π)^{s.re−1}·(18101/170000)`
    for `Re s ≤ −4/5` (ζ(1−s) pinned by `zeta_norm_lower_re95`),
    with `OnlineZetaMpinLeftArc2` generalized to a `zlo`
    parameter.  Next: pin Γ/cos lower bounds, D-pinning.
    **D16d-numeric-5 (0602, unit 297)** lands the fifth
    m-pinning piece: `OnlineZetaMpinLeftArc2` proves the
    left-arc FE lower bound at `1−s`, `‖ζ s‖ ≥ 2·(2π)^{s.re−1}`
    (archfactor lower bounds as hypotheses) + the `ffun`
    conversion.  Next: pin archfactor constants, D-pinning.
    **D16d-numeric-4 (0601, unit 296)** lands the fourth
    m-pinning piece: `OnlineZetaMpinLeftArc` proves the
    parametric left-arc FE bound `‖ζ s‖ ≥ 1/(2·(2π)^{−s.re})`
    (archfactors as hypotheses) + the `ffun` conversion.
    Next: pin archfactor constants, then D-pinning via ζ′.
    **D16d-numeric-3 (0600, unit 295)** lands the third
    m-pinning piece: `OnlineZetaMpinRightArc` proves
    `‖ζ s‖ ≥ 18101/170000` for `9/5 ≤ Re s` (wrapper on
    `zeta_norm_lower_re95`) + the `ffun` conversion.  Next:
    left-arc FE bound, then D-pinning via ζ′.
    **D16d-numeric-2 (0599, unit 294)** lands the second
    m-pinning piece: `OnlineZetaMpinHighBand` proves
    `‖ζ s‖ ≥ 1/2000` on the sphere high band `T0 ≤ Im s` via the
    K=50 engine + `norm_etaEuler_arc` + `GammaUpperBand`, plus the
    `ffun` conversion.  Next: right-arc + left-arc bounds, then
    D-pinning via ζ′.
    **D16d-numeric-1 (0598, unit 293)** lands the first concrete
    m-pinning piece: `OnlineZetaMpinThinBand` proves
    `‖ζ s‖ ≥ 1/1000` on the thin band `0 < Re s ≤ 93/100,
    |Im s| ≤ 3/100` from the K=3 eta engine (`‖etaEuler s 3‖ ≥ 1/4`,
    `‖Γ s‖ > 2/5`, `‖1 − 2^{1−s}‖ ≤ 3`, `e⁻¹ ≤ 37/100`), plus the
    `ffun` conversion `‖ffun s‖ ≥ (1/1000)·‖s−1‖`.  Next: left-arc
    FE and right-arc bounds for the three-region m-pinning, then
    D-pinning via ζ′.
    D16d numeric phase — pin the
    concrete error constant `M` (`α = alphaShift = 1/500` is concrete), certify the
    trapezoid sum `trapz_N`, and combine via the bridge into the two numeric bounds
    `0 < S < 2·log(R/(R−3/100)) ≈ 0.0085` (true `S ≈ 0.0047`) — then bridge
    `zeroCount C R` to the repo's `zeroCount C |R|` (countZerosDisk) →
    D17 (N3 annulus) → D18 (assembly) → honline.

    **J1 TOOLKIT DONE 2026-12-14** (discovery 0533, unit 228): module
    `OnlineZetaJ1Base.lean` (commit `b010cfa`) — the hand-written pieces:
    `ffun_ne_zero_of_zeta_ne_zero` (ffun level ← ζ level via
    `ffun s = (s−1)·ζ s` off `{1}`, `ffun 1 = 1`), `triv_zero_dist_of_lt` +
    `zeta_nonzero_left_of_norm_le` (FE route to ANY radius `r` with
    `r² < 562349/10000`, headroom up to 7.499), `rOut_sq_lt`
    (`(R+3/100)² < 562349/10000` via `mul_self_lt_mul_self`), ffun-level
    left/right annulus pieces (`ffun_ne_zero_left_annulus_in/_out`,
    `ffun_ne_zero_right_of_one_le_re`).  **J1-in geometry audit**: with
    η = 3/100, `0 < Re ≤ 1` in the inner annulus forces
    `|Im − 707/100| ≥ √((R−η)² − 1/4) ≈ 7.04995`, i.e. `Im ≥ 14.11995`
    or `Im ≤ 0.02005` — the assembly case-split threshold must lie in that
    GAP (T0 = 14.14 does NOT; e.g. 1411/100 works), and the thin-band box
    is `t ∈ [−28/1000, 21/1000]`, which CONTAINS the pole (the inner
    boundary `|z−C| = R−Δ` passes exactly through `s = 1` since
    `R − 1/100 = ‖1−C‖`): state at the ffun level with the exception
    `ffun 1 = 1`, and re-certify the denominator with an extra `s.im = 0`
    case (z real ⇒ z = 1 by annulus geometry, else `2^{1−s} > 1`).
    **J1-out**: the circle-style gap survives (`|Im − 707/100| ≥
    √(R²−1/4) ≈ 7.08003` ⇒ `Im ≥ 14.15` or `Im ≤ −0.01`), so T0 = 14.14
    remains a valid split there and the thin band stays inside the
    already-certified `[-3/100, -1/100]`.
  - **(J2) `ffun C ≠ 0`** — engine bound at the center.  
    **Sub-increment 1 (Γ factor): DONE 2026-12-13** — module  
    `OnlineZetaFFunCBase.lean` (discovery 0528, unit 223):  
    `norm_Gamma_C0 : ‖Complex.Gamma C0‖ ≥ 1/10^6` at `C0 = 1/2 + (707/100)i`,  
    via Euler reflection `Gamma z · Gamma (1−z) = π / sin(π z)`  
    (`Complex.Gamma_mul_Gamma_one_sub`); since `C0.re = 1/2`, `1 − C0 = conj C0`  
    (`one_sub_C0`), so `‖Gamma C0‖² = π / Real.cosh(7.07 π)` (`normSq_Gamma_C0`,  
    with `sin(π C0) = cosh(7.07 π)` via `Complex.sin_add_mul_I`); the crude  
    `Real.cosh(7.07 π) ≤ (3^24+1)/2` (from `exp 1 < 3`, `7.07 π < 24`) gives  
    `‖Gamma C0‖ ≥ 10^{-6}`.  J2 needs only `> ~10^{-11}` (true `‖etaEuler C 50‖  
    = 1.744`, margin 1.9×10^{11}).  **`hden` DONE 2026-12-14** — `norm_cpow_one_sub_C0 : ‖(2:ℂ)^(1−C0)‖ = Real.exp(Real.log 2 / 2) = √2` and `hden : 1 − 2^{1−C0} ≠ 0` (via `Complex.cpow_def_of_ne_zero` + `Complex.norm_exp`; `exp(log 2/2) > 1` since `log 2 > 0`).  
    **J2 COMPLETE 2026-12-14** — three modules green (discovery 0529, unit 224): `OnlineZetaEtaC0Centers.lean` (49 center evaluations at the NEW centers `ĉ_j ≈ 7.07·log(j+1)` via the 355/226 quarter-reduction; generator `scripts/rh/cert5e3_j2.py`), `OnlineZetaEtaC0Eval.lean` (49 point `sreTerm` enclosures at `(σ,t) = (1/2, 707/100)` + `sum_re` + **`one_le_re : 1 ≤ (etaEuler C0 50).re`**, certified bracket `[1.313348, 1.314336]` around the true `1.313725` — only the real part is needed since `‖z‖ ≥ |z.re|`), and hand-written `OnlineZetaC0Nonzero.lean` (**`zeta_nonzero_C0 : riemannZeta C0 ≠ 0`**, **`ffun_C0_ne_zero`**): the `‖1 − 2^{1−C0}‖` denominator cancels in `etaEuler_engine_bound C0 hs0 hσ1 50 hden`, so only the numerator factor `(1/2)^50·(2/101 + e^−1)·10^6 ≈ 3.4×10^{-10} < 1` is needed (with `‖Gamma C0‖ ≥ 10^{-6}` and `1 ≤ ‖etaEuler C0 50‖` via `Complex.abs_re_le_norm`), and the reverse triangle inequality gives `‖ζ(C0)‖ ≥ (1 − BB)·‖D‖^{-1} > 0`.  
  - **(J3) certified quadrature of `circleAverage (log ‖ffun‖)`** —
    trapezoid rule, `N ≈ 1500–2560` samples; error = aliasing
    `Σ_{m≠0} ĝ(mN)` with `g(t) = log‖ffun(z(t))‖` extended analytically
    by `g = (1/2)·log(h)`, `h(t) = ffun(z(t))·ffun*(conj z(t))` (zero-free
    in the strip by J1 + Schwarz reflection of the zero set); coefficient
    decay `e^{−|k|α}` via contour shift (Cauchy rectangle); per-sample
    values from the K=50 engine (right arc) / K=3 (thin band) / FE-product
    (left arc) — only ζ values needed, NO ζ′ (this is why E2 beats E1).
    Precision needed: A to ±0.003 (true A ≈ 0.0047, threshold
    2·log(R/(R−η)) ≈ 0.0085), so aliasing/(2π) < 0.002 → N > 1500 at
    α = 0.0042; per-sample engine error 5e−6 ≪ 8e−5 budget.
    **Jensen formula CONFIRMED present at this pin**: Mathlib
    `AnalyticOnNhd.circleAverage_log_norm` (JensenFormula.lean:377):
    `circleAverage (Real.log ‖f ·‖) c R = ∑ᶠ u, divisor f (closedBall c |R|) u *
    Real.log (R * ‖c - u‖⁻¹) + Real.log ‖f c‖` for `f` analytic with
    `f c ≠ 0` — apply to `ffun` (entire, `ffun C ≠ 0` = J2). Also present:
    rectangle Cauchy `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`
    (CauchyIntegral.lean), `fourierCoeffOn`,
    `has_pointwise_sum_fourier_series_of_summable`, `Real.tsum_eq_tsum_fourier`
    — but NO ready-made analytic-Fourier-decay theorem (the contour shift
    is proved from scratch). **CONTOUR-SHIFT VALIDATED 2026-12-14** (discovery
    0530, unit 225): `J3Shift.norm_integral_exp_mul_le`
    (`scripts/rh/validated/contour_shift_fourier_decay.lean`) proves
    `‖∫₀^{2π} g(t)e^{-ikt} dt‖ ≤ 2π·M·e^{-kα'}` for a 2π-periodic `g` analytic and
    bounded by `M` on `|Im t| < α`, for every `0 ≤ α' < α` — Cauchy–Goursat on the
    rectangle `0 … 2π-α'I` (vertical sides cancel by periodicity, bottom edge picks
    up `e^{-kα'}`); `#print axioms` = `[propext, Classical.choice, Quot.sound]` only,
    standalone compile 0 errors / 0 warnings. (k ≥ 0 downward case; k < 0 follows
    from reality of `g` on ℝ, `ĝ(-k) = conj ĝ(k)` — a follow-up at instantiation.)
    **TRAPZOID ALIASING IDENTITY VALIDATED 2026-12-14** (discovery 0531, unit 226):
    `TrapzAliasing.trapz_eq_tsum_fourierCoeffOn`
    (`scripts/rh/validated/trapz_aliasing.lean`) proves
    `(N:ℂ)⁻¹ · ∑_{j<N} g(2πj/N) = ∑'_m ĝ(mN)` for pointwise-convergent Fourier
    series (ĝ = `fourierCoeffOn two_pi_pos g`): roots-of-unity geometric sum
    (`sum_range_cexp_sample`: `∑_j exp(k·2πj·I/N) = N` if `(N:ℤ) ∣ k` else 0) +
    `hasSum_sum` finite/infinite swap + reindexing equivalence
    `aliasEquiv : ℤ ≃ {k // (N:ℤ) ∣ k}` (`tsum_ite_dvd_eq_tsum_mul`).
    Standalone compile 0 errors / 0 warnings, axioms `[propext, Classical.choice,
    Quot.sound]` only.  **Next (error bound)**: `‖trapz − ĝ 0‖ ≤ 2·M·e^{−Nα}/(1−e^{−Nα})`
    from the contour-shift decay — all prerequisites located at this pin:
    `Summable.tsum_eq_add_tsum_ite` (m=0 extraction), `tsum_of_nat_of_neg_add_one`
    (ℤ split), `summable/tsum_geometric_of_lt_one`, `Real.exp_nat_mul`; the two-sided
    geometric majorant `Summable (fun m : ℤ => M·exp(−(m.natAbs:ℝ)·β))` via
    `Summable.of_nat_of_neg_add_one` (injectivity side-conditions by `omega`).
    **ERROR BOUND VALIDATED 2026-12-14** (discovery 0532, unit 227):
    `TrapzAliasing.norm_trapz_sub_fourierCoeffOn_zero_le` proves
    `‖trapz_N(g) − ĝ 0‖ ≤ 2·M·e^{−Nα}/(1−e^{−Nα})` — m=0 extraction by
    `Summable.tsum_eq_add_tsum_ite`, ℤ-split by `tsum_of_nat_of_neg_add_one`
    (EXPLICIT `f` — implicit higher-order unification deterministically times
    out at 200k heartbeats; `maxHeartbeats 1600000` with reason comment),
    halves `M/(1−Q) − M` and `M·Q/(1−Q)`, total `2·M·Q/(1−Q)` (Q = e^{−β}).
    Standalone 0 errors / 0 warnings / 0 notes, clean axioms.  **J3 machinery
    COMPLETE at mechanism level** (identity + bound); instantiation next.
    **Route decision E1 vs E2**: E1 = quadrature of `ζ′/ζ` via the existing
    repo equation `circleIntegral_logDeriv_ffun` (needs ζ′ per sample:
    engine-derivative + Cauchy error + left-arc digamma — heavy); E2 =
    Jensen quadrature of `log‖ffun‖` (only ζ per sample — light). **E2
    chosen** (lighter per sample, comparable N, Jensen confirmed present).
    **TWO-SIDED strip ⇒ J1-out required**: the Fourier shift for `k > 0`
    goes to the OUTER annulus `[R, Re^{α}]`, for `k < 0` to the inner
    `[Re^{−α}, R]`; both must be zero-free for `ffun`. So J1 = J1-in
    (`[R−η, R]`) **plus J1-out** (`[R, R+η']`, η' ≈ 0.03) — each splits
    into upper-arc (39-piece re-emit) + thin-band (2D K=3) + left (FE —
    free again: `‖−2k−C‖ ≥ 7.499 > R+η'`).
  - Order of work: J2 ✓ DONE 2026-12-14 → J3 machinery: contour-shift ✓ VALIDATED
    2026-12-14 → trapezoid aliasing identity ✓ VALIDATED 2026-12-14 (0531/226) →
    aliasing error bound ✓ VALIDATED 2026-12-14 (0532/227) → **J3 machinery
    COMPLETE** → remaining: instantiate at `g = (1/2)·log h` (M, α from the
    contour shift), per-sample engine eval, Jensen wiring → J1-in/J1-out
    (toolkit ✓ DONE 2026-12-14 (0533/228); **J1a/J1b eta-engine band route
    BLOCKED 2026-12-14 (0534/229)** — new route for the 2D band
    nonvanishing required, η ≈ 0.03 forced by the count) → sample
    certificates → `zeroCount = 1` → N3 band → assembly.
  NO RH CLAIM.
- **Phase 3 (disk count)** — after Phase 2: Jensen circular mean with a
  rigorous error band not crossing an integer, plus a bounded numerical
  sign-change assertion in `(14, 14.2)` from the Phase 2 engine.
- **Assembly** — after Phase 3: `#S(T0) = 1` and the orbit argument
  (`ZetaConcrete.zetaSliceSubsingletonOnLine`) discharge `honline`.

## Step 2: what the count needs, audited against pinned Mathlib v4.33.1

**Available in the pinned build (read-only infrastructure):**

- `MeromorphicOn.circleAverage_log_norm` (Jensen's formula,
  `Mathlib/Analysis/Complex/JensenFormula.lean`) — the circular mean of
  `log‖f‖` in terms of the zeros/poles inside the disk; the exact
  counting statement to be audited in Phase 0.
- `circleIntegral_sub_inv_smul_of_differentiable_on_off_countable` and
  `circleIntegral_div_sub_of_differentiable_on_off_countable`
  (`Mathlib/Analysis/Complex/CauchyIntegral.lean`) — circular-contour
  residue/winding counts; the circular argument principle is likely
  buildable from these in a few local lemmas.
- Full `Complex` contour-integration machinery, `Complex.Gamma`,
  `riemannZeta_eq_mul_completedRiemannZeta₀`,
  `completedRiemannZeta₀_one_sub`, `Complex.cpow_conj`,
  `Gamma_ne_zero`, Dirichlet-series convergence lemmas
  (`Mathlib/NumberTheory/LSeries/Dirichlet.lean`).

**NOT in the pinned build (grepped, empty):**

- No rectangular argument principle (no `argument_principle` at all).
- No Riemann-Siegel formula (no `riemannSiegel` / `Zfun` / theta
  function machinery in `Mathlib/Analysis/SpecialFunctions` or
  `NumberTheory`).
- No residue/meromorphic-zeros file of its own (Jensen is the
  counting home).

**Consequence — the count goes through a DISK, not a rectangle.**
The classical rectangle `[0,1] × [0,T0]` has no argument principle
available. Instead: center a disk on the critical line,
`D := disk (1/2 + (T0/2)·I) R` with `R := sqrt(1/4 + (T0/2)²) + δ`
(δ a small explicit slack). Then:

- `D` contains the whole strip slice `{0 < ρ.re < 1 ∧ |ρ.im| < T0}`
  (worst case: a corner of the strip rectangle, distance
  `sqrt(1/4 + (T0/2)²)` from the center).
- Every non-real zero with `|ρ.im| < T0` is in the strip by step 1,
  hence in `D`.
- The NEXT actual zero (the second critical-line zero,
  `1/2 + 21.0220i`) sits at distance `≈ 13.95` from the center while
  `R ≈ 7.09 + δ` — so the disk isolates the strip slice PROVIDED no
  hypothetical off-line zero with `T0 < ρ.im ≤ R_im_max` sneaks in;
  the boundary annulus `T0 < ρ.im ≤ R + something` is handled by an
  explicit zero-free-band assertion (below).

**The three numerical assertions (all bounded, all in exact/interval
arithmetic in Lean):**

- **(N1) Disk count.** The zero-count of `ζ` inside `D` (via Jensen or
  the circular argument principle) is EXACTLY 1. The circular mean of
  `log‖ζ‖` (or the winding of `ζ' / ζ`) is evaluated from an EXPLICIT
  formula for `ζ`: on the circle of radius `≈ 7.09` around
  `1/2 + 7.07·I`, every point has `Re s ∈ (-6.59, 7.59)` — the part
  with `Re s > 1` is evaluated by the absolutely convergent Dirichlet
  series with a tail bound; the part with `Re s < 1` is transported by
  the completed functional equation to `1 - s̄`-side points where the
  series converges; the Gamma/cpow factors are bounded by explicit
  Gamma estimates (to be derived locally — another local-lemma
  project, pattern of the ZetaConcrete Mellin work).
- **(N2) Boundary separation.** No zero on the circle `‖s - c‖ = R`
  (sharp `R`): an explicit `|ζ(s)| ≥ m > 0` on the circle.
- **(N3) Annulus nonvanishing.** No zero in
  `{s | 0 < s.re < 1 ∧ T0 < s.im ≤ R_im}` (the thin band above `T0`
  reached by the disk): explicit `|ζ(s)| ≥ m' > 0` there.
  (N1 + N2 + N3 together give `#S(T0) = 1`: every strip zero is in D;
  D contains exactly one zero; the band above T0 is empty; hence the
  single zero of D is the strip zero.)

**Work breakdown (phases, each ending in a green commit):**

- **Phase 0 — exact statement audit — DONE (discovery 0506).**
  Exact pinned statements read off the v4.33.1 sources:

  1. **Jensen** (`.lake/packages/mathlib/Mathlib/Analysis/Complex/JensenFormula.lean:309`):
     `MeromorphicOn.circleAverage_log_norm (hR : R ≠ 0)
      (h₁f : MeromorphicOn f (closedBall c |R|)) :
      circleAverage (log ‖f ·‖) c R =
      ∑ᴰ u, divisor f (closedBall c |R|) u * log (R * ‖c - u‖⁻¹)
      + divisor f (closedBall c |R|) c * log R +
      log ‖meromorphicTrailingCoeffAt f c‖`.
      Gives the log-averaged Jensen identity; the RHS coefficients are
      `log(R/‖c-u‖)`, so Jensen alone does NOT read off a bare
      integer count — the count comes from the argument principle.
  2. **Circle integral, Cauchy kernel** (`CauchyIntegral.lean:532`):
     `circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      {R c w} {f : ℝ → E} {s} (hs : s.Countable)
      (hw : w ∈ ball c R) (hc : ContinuousOn f (closedBall c R))
      (hd : ∀ x ∈ ball c R \ s, DifferentiableAt ℬ f x) :
      (∮ z in C(c, R), (z - w)⁻¹ • f z) = (2 * π * I : ℬ) • f w`.
      This is the residue unit: with `f := const m` it gives
      `∮ m/(z - w) = 2πi · m` for a multiplicity `m`.
  3. **Divided form** (`CauchyIntegral.lean:572`):
     `circleIntegral_div_sub_of_differentiable_on_off_countable ... :
      (∮ z in C(c, R), f z / (z - w)) = 2 * π * I * f w`.
  4. **Holomorphic ⇒ zero integral** (`CauchyIntegral.lean:440`):
     `circleIntegral_eq_zero_of_differentiable_on_off_countable
      (h0 : 0 ≤ R) {f : ℝ → E} {s} (hs : s.Countable)
      (hc : ContinuousOn f (closedBall c R))
      (hd : ∀ z ∈ ball c R \ s, DifferentiableAt ℬ f z) :
      (∮ z in C(c, R), f z) = 0`.
      Kills the non-singular part `g'/g` of the logarithmic derivative.
  5. **Zero/pole extraction** (`Meromorphic/FactorizedRational.lean:296`):
     `MeromorphicOn.extract_zeros_poles (h₁f : MeromorphicOn f U)
      (h₂f : ∀ u : U, meromorphicOrderAt f u ≠ ⊥)
      (h₃f : (divisor f U).support.Finite) :
      ∃ g, AnalyticOnNhd ℬ g U ∧ (∀ u : U, g u ≠ 0) ∧
      f =ᵠ[codiscreteWithin U] (∏ᴰ u, (· - u) ^ divisor f U u) • g`.
      With the finite support on the compact ball (Jensen's
      `locallyFinsuppWithin.finiteSupport (isCompact_closedBall ..)`),
      the finprod is a genuine finite product — the local factor
      `φ(z) = ∏_{u ∈ F} (z - u)^{D u}`.
  6. **Confirmed absent** (grepped, empty): no argument principle of any
     shape, no `windingNumber`, no zero-order API for holomorphic
     functions in the pinned build. `meromorphicOrderAt` / `divisor`
     (`Mathlib/Analysis/Meromorphic/Order.lean`,
     `ValueDistribution`) are available and used by Jensen.

  **Local `countZerosDisk` statement** (to be proved in
  `formal/RhAttack/OnlineZetaDisk.lean`, Phase 0.5):

      `theorem countZerosDisk {R : ℝ} (hR : 0 < R) {c : ℬ} {f : ℬ → ℬ}
        (hcont : ContinuousOn f (closedBall c R))
        (hdif : ∀ z ∈ ball c R, DifferentiableAt ℬ f z)
        (hnozero : ∀ z ∫ circle c R, f z ≠ 0) :
        (∮ z in C(c, R), deriv f z / f z) =
          2 * π * I * (zeroCount f (closedBall c R) : ℬ)`

  where `zeroCount f U := ∑ᴰ u, divisor f U u` is a well-defined
  integer (locally finite support on a compact set). Proof route
  (fixed from the ledger above): entire-on-disk ⇒
  `MeromorphicOn` with no poles ⇒ `extract_zeros_poles` gives
  `f = φ · g` (`g` analytic, `g ≠ 0`); on the circle
  `f'/f = g'/g + ∑_{u ∈ F} D u / (z - u)`; the `g'/g` part
  integrates to 0 by (4); each residue term integrates to
  `2πi · D u` by (2) with `f := const (D u : ℬ)`; sum.
  For ζ the hypotheses are: entire (Mathlib), no zero on the
  explicit circle (assertion N2 of the plan).
- **Phase 0.5 — `countZerosDisk` (circular argument principle) — DONE
  (discovery 0507).**
  `formal/RhAttack/OnlineZetaDisk.lean` (843 lines, 15 theorems/defs,
  green, 0 warnings):
  - **Main theorem** `countZerosDisk (hR : 0 < R)`
    `(hA : AnalyticOnNhd ℂ f (closedBall c |R|))`
    `(hnozero : ∀ z ∈ sphere c |R|, f z ≠ 0)`
    `(hnotop : ∀ u ∈ closedBall c |R|, meromorphicOrderAt f u ≠ ⊤) :
    (∮ z in C(c, |R|), deriv f z / f z) =
    (2 * Real.pi * Complex.I : ℂ) * (zeroCount c |R| f : ℂ)` — the N1
    engine: for entire `f` (hence ζ) this is `2πi` times the zero count
    with multiplicity.
  - `phiDisk` / `phiDisk_eq_finset` — the local factor
    `φ(z) = ∏_{u ∈ F} (z - u)^{D u}` as a finprod, equal to the finite
    product over the finite support `F` (`finprod_eq_finsetProd_of_mulSupport_subset`).
  - `finset_prod_differentiableAt` / `finset_prod_analyticAt` — Finset
    induction with `HasDerivAt.mul` / `AnalyticAt.zpow` (no
    `Finset.hasDerivAt_prod` exists in the pinned build).
  - `finset_prod_logDeriv` — the derivative-of-product computation
    `(∏(w-u)^{d u})'/∏(w-u)^{d u} = ∑ d u / (z - u)`, via the product
    rule, `HasDerivAt.comp_sub_const` for the shifted zpow derivative,
    and field/ring normalization.
  - `accPt_closedBall` — every point of a positive-radius closed ball
    is an accumulation point (explicit stepping; the
    `min(ε, 4R)/4` overshoot case needs the exact collinear distance
    computation `dist(c, w) = |‖c - z‖ - t|` and the `4R` slack).
  - Proof route as audited in Phase 0: `extract_zeros_poles` +
    `eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin` (the
    meromorphic `codiscreteWithin` bridge, requiring `AccPt z (𝓟 U)`)
    + `HasDerivAt.congr_of_eventuallyEq` +
    `circleIntegral.integral_congr` / `integral_add` /
    `integral_fun_sum` + `circleIntegral_eq_zero_of_differentiable_on_off_countable`
    (kills `∮ g'/g`) + `circleIntegral_div_sub_of_differentiable_on_off_countable`
    (each residue term `= 2πi · D u`) + `finsum_eq_finsetSum_of_support_subset`
    for the `zeroCount` bridge.
  House rules held: `lake build RhAttack.OnlineZetaDisk` 0 errors / 0
  warnings (8706 jobs), full `lake build` green (17454 jobs),
  `sorry`/`admit`/axioms = 0.
- **Phase 1 — explicit ζ evaluation engine.** Local lemmas:
  `zetaDirichletTail (s, N) : |ζ s - Σ_{n≤N} n^{-s}| ≤ B(s,N)` with
  `B` an explicit closed-form bound for `Re s ≥ 1 + ε`; the
  functional-equation transport lemma (value at `s` from value-side at
  `1-s` with the completed factors); explicit bounds for
  `|Complex.Gamma (s/2 + 1)|` and `|π ^ (-s/2)|` on the explicit
  compact region (log-Gamma bounds derived locally).
- **Phase 2 — the count (N1) + boundary (N2).** Assembled from Phase 0
  + Phase 1; the circular-mean integral computed as a finite
  sum-of-arcs with each arc bounded by the Phase 1 engine; all
  constants exact rationals / `norm_num`.
- **Phase 3 — the band (N3).** `|ζ(s)| ≥ m'` on the thin band by the
  same engine (the band has `Re s ∈ (0,1)`, so the functional-equation
  side is used throughout; a finite arc decomposition again).
- **Phase 4 — assembly.** `zetaSliceOneT0 : #S(T0) = 1`; the orbit
  argument; `honlineT0 : ∀ ρ ∈ qz.Z, 0 < |ρ.im| ∧ |ρ.im| < T0 → ρ.re = 1/2`;
  plug into `ZetaConcrete.rh_program78_qz_continuumAnchor_PT2`,
  removing `honline` from the named inputs. Residual gap: three named
  components (`hzF`, `hPT2`, `hOffC`).

**Honest risk assessment.**

- The count is a DISK count via Jensen/circular argument principle, NOT
  the textbook rectangle — the annulus separation (N3) is the price and
  is a genuine (but bounded) numerical assertion.
- If `circleAverage_log_norm` in the pinned build does NOT yield an
  exact integer (e.g. it is stated with a limit, or requires the
  function to be nonvanishing on the boundary up to an `ae` clause that
  the numerical bounds do not satisfy), Phase 0 may force building the
  circular argument principle locally from
  `circleIntegral_sub_inv_smul_of_differentiable_on_off_countable` —
  estimated local-lemma cost: modest (the heavy analytic work is in
  Phase 1 anyway).
- Phases 1–3 are bounded but real: expect on the order of 500–1500
  lines of Lean across a handful of modules. No new axioms; no RH
  claim at any phase; every phase commits green or not at all.
- Nothing in this project touches the terminal face (`hOffC`) — that
  remains the named open research object.

## Phase 0 — exact statement audit (DONE, ledger below)

**A1. Jensen's formula (exact, usable).** Pinned
`Mathlib/Analysis/Complex/JensenFormula.lean`,
`MeromorphicOn.circleAverage_log_norm {c} {R} {f}` (`hR : R ≠ 0`,
`h₁f : MeromorphicOn f (closedBall c |R|)`):
```
circleAverage (log ‖f ·‖) c R
  = ∑ᶠ u, divisor f (closedBall c |R|) u * log (R * ‖c - u‖⁻¹)
    + divisor f (closedBall c |R|) c * log R
    + log ‖meromorphicTrailingCoeffAt f c‖
```
For `f = riemannZeta` (entire; `ζ c ≠ 0` at the center — a Phase 1
numerical assertion) this is exactly
circular mean of `log ‖ζ ·‖` = `log ‖ζ c‖` + Σ over zeros `u` in the
closed disk of `order(u) · log(R / ‖c - u‖)`. Since every zero in the
disk satisfies `‖c - u‖ ≤ R`, every summand is `≥ 0`, so
`A := circleAverage (log ‖ζ ·‖) c R - log ‖ζ c‖` upper-bounds the
total zero order inside the disk: **total order ≤ ⌊A⌋ whenever A is
computed rigorously with an error band not crossing an integer**.
Combined with a separate existence assertion (one zero inside, via a
rigorous sign change of the Z-function in `(14, 14.2)` — a bounded
numerical assertion of the Phase 1 engine), the count is exactly one.
The analytic specialization `AnalyticOnNhd.circleAverage_log_norm`
(`h₂f : f c ≠ 0`) is also available.

**A2. Circular Cauchy integral formula (exact, usable).** Pinned
`Mathlib/Analysis/Complex/CauchyIntegral.lean`,
`circleIntegral_div_sub_of_differentiable_on_off_countable` (`s`
countable, `w ∈ ball c R`, `f` continuous on the closed ball,
differentiable on the open ball off `s`):
```
(∮ z in C(c, R), f z / (z - w)) = 2 * π * I * f w
```
The circular argument principle (winding of `ζ'/ζ` over the circle =
total zero order inside, when ζ is zero-free on the circle) is a
LOCAL derivation from this plus the local logarithmic-derivative
residue fact `ζ'/ζ ~ order/(s - u)` near a zero of given order
(standard, short, to be written as a local lemma). Estimated local
lemma cost: modest.

**A3. Euler–Maclaurin: NOT in the pinned build** (grep across
`Mathlib/` empty). If the Riemann–Siegel engine is chosen for the
`0 < Re s ≤ 1` band, an explicit-remainder Euler–Maclaurin must be
derived locally (Bernoulli-polynomial form, classical).

**A4. Riemann–Siegel: NOT in the pinned build** (no
`riemannSiegel` / `Zfun` / theta machinery anywhere in `Mathlib`).

**Engine decision (input to Phase 2).** Two self-contained
candidates for rigorous ζ-evaluation in the band `0 < Re s ≤ 1`,
`t ∈ (0, 30)`:
- **(E-1) Euler-transformed eta series:** `ζ(s) = η(s) / (1 - 2^{1-s})`
  with `η(s) = Σ (-1)^{n-1} n^{-s}` (convergent for `Re s > 0`,
  alternating with decreasing magnitudes) pushed through Euler's
  series transformation — the difference terms `Δ^k (n ↦ n^{-s})` are
  explicit finite sums and decay geometrically; the remainder is a
  classical explicit bound. Uniform estimates, no asymptotics.
- **(E-2) Riemann–Siegel formula:** derived locally from the
  functional equation + truncated Dirichlet sum + local Euler–Maclaurin
  (A3); at `t ≤ 30` the main sum has ≤ ~16 terms; the remainder
  estimate is delicate but classical.
Leaning (E-1) for formalizability (uniform, non-asymptotic bounds,
no special-function estimates); (E-2) as fallback if (E-1)'s
difference-term control proves awkward. Both are classical
mathematics; neither imports any external proof artifact.

## Independence-protocol note

Small-height zero counting (Riemann 1859; modern rigorous small-T
computations) is classical mathematics. This project derives its own
explicit bounds and constants from the pinned Mathlib infrastructure;
no external proof artifact, constant, or record is used as input, per
the standing protocol (day-024 adjudication).
