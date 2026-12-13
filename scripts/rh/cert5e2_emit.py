#!/usr/bin/env python3
"""emit5e2.py — emit Lean certificate modules for ‖etaEuler s 50‖ ≥ 1/100 on
the disk-circle upper arc.  Python emits every constant; Lean replays with
norm_num.  NO RH CLAIM.

Slice 1: BASE module shared bridges + the 50 log bounds m ∈ [2,51], stated with
EXACT gen5e2 LB Fractions (composite bounds are exact sums of prime bounds, so
the factorization chain closes with rlo/rhi as equalities).
"""
from fractions import Fraction as F
from mpmath import mp
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cert5e2_gen as G
from cert5e2_gen import K, LB

mp.dps = 60

def lit(fr):
    return f"({fr.numerator}/{fr.denominator}:ℝ)"

PRIMES_SERIES = (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
MATHLIB_LOGS = {2: 'log_two_near_10', 3: 'log_three_near_10', 5: 'log_five_near_10'}

def factorize(m):
    fac = {}
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        e = 0
        while m % p == 0:
            m //= p; e += 1
        if e:
            fac[p] = e
    assert m == 1
    return fac

def log_series_data(p):
    m0 = G.smooth_m0(p)
    xp = F(m0 - p, m0)
    ax = abs(xp)
    n = 1
    while ax ** (n + 1) / (1 - ax) > F(1, 10 ** 11):
        n += 1
    S = sum((xp ** (i + 1) / (i + 1) for i in range(n)), F(0))
    Rb = ax ** (n + 1) / (1 - ax)
    return m0, xp, n, S, Rb

def emit_bound_chain(W, m, fac, name):
    """`theorem name : log m ∈ Icc LB[m][0] LB[m][1]` by peeling prime powers.
    Uses EXACT prime bounds log_bound_q (q | m, q < m, already emitted)."""
    lo, hi = LB[m]
    items = sorted(fac.items())
    W(f"theorem {name} : log ({m}:ℝ) ∈ Set.Icc {lit(lo)} {lit(hi)} := by")
    for q, e in items:
        W(f"  have hq{q} := log_bound_{q}")
    r = m
    steps = []
    for idx, (q, e) in enumerate(items):
        r_next = r // q ** e
        if idx < len(items) - 1:
            W(f"  have st{idx} : log ({r}:ℝ) = {e} * log ({q}:ℝ) + log ({r_next}:ℝ) := by")
            W(f"    have : ({r}:ℝ) = ({q}:ℝ)^{e} * ({r_next}:ℝ) := by norm_num")
            W(f"    rw [this, log_mul (by norm_num) (by norm_num), log_pow]")
            W("    norm_num")
        else:
            W(f"  have st{idx} : log ({r}:ℝ) = {e} * log ({q}:ℝ) := by")
            W(f"    have : ({r}:ℝ) = ({q}:ℝ)^{e} := by norm_num")
            W(f"    rw [this, log_pow]")
            W("    norm_num")
        steps.append((q, e, idx))
        r = r_next
    rhs = " + ".join(f"{e} * log ({q}:ℝ)" for q, e, _ in steps)
    W(f"  have hsum : log ({m}:ℝ) = {rhs} := by linarith")
    W("  rw [Set.mem_Icc, hsum]")
    lo_terms = " + ".join(f"{e} * {lit(LB[q][0])}" for q, e, _ in steps)
    hi_terms = " + ".join(f"{e} * {lit(LB[q][1])}" for q, e, _ in steps)
    for q, e, idx in steps:
        W(f"  have b{idx} : {e} * {lit(LB[q][0])} ≤ {e} * log ({q}:ℝ) := "
          f"mul_le_mul_of_nonneg_left hq{q}.1 (by norm_num)")
        W(f"  have b'{idx} : {e} * log ({q}:ℝ) ≤ {e} * {lit(LB[q][1])} := "
          f"mul_le_mul_of_nonneg_left hq{q}.2 (by norm_num)")
    W(f"  have rlo : {lit(lo)} ≤ {lo_terms} := by norm_num")
    W(f"  have rhi : {hi_terms} ≤ {lit(hi)} := by norm_num")
    W("  constructor <;> linarith")
    W("")

def emit_log_bounds(W):
    W("-- ─── Log bounds: log m ∈ Icc (exact LB Fractions) for m ∈ [2,51] ───")
    aux_emitted = set()
    for m in range(2, 52):
        lo, hi = LB[m]
        if m in MATHLIB_LOGS:
            src = MATHLIB_LOGS[m]
            W(f"/-- log {m} via Mathlib `{src}`. -/")
            W(f"theorem log_bound_{m} : log ({m}:ℝ) ∈ Set.Icc {lit(lo)} {lit(hi)} := by")
            W(f"  have h := {src}")
            W("  rw [abs_le] at h")
            W("  rw [Set.mem_Icc]")
            W("  constructor <;> linarith")
            W("")
        elif m in PRIMES_SERIES:
            m0, xp, n, S, Rb = log_series_data(m)
            fac0 = factorize(m0)
            lo0 = sum(e * LB[q][0] for q, e in fac0.items())
            hi0 = sum(e * LB[q][1] for q, e in fac0.items())
            one_minus = F(1) - xp   # = m/m0
            # emit the m0 auxiliary as a TOP-LEVEL theorem first (references only
            # earlier prime bounds q ≤ 7 < m), then log_bound_m references it.
            # Dedup: distinct primes may share an m0 (e.g. 41,43 → 42).
            if m0 not in aux_emitted:
                emit_bound_chain(W, m0, fac0, name=f"log_bound_{m0}_aux")
                aux_emitted.add(m0)
            W(f"/-- log {m}: m0={m0}, series x'={xp.numerator}/{xp.denominator}, n={n}. -/")
            W(f"theorem log_bound_{m} : log ({m}:ℝ) ∈ Set.Icc {lit(lo)} {lit(hi)} := by")
            W(f"  have hm0 := log_bound_{m0}_aux")
            W(f"  have h := abs_log_sub_add_sum_range_le (x := ({xp.numerator}/{xp.denominator}:ℝ))")
            W(f"    (by norm_num) {n}")
            W(f"  have hsum : (∑ i ∈ range {n}, (({xp.numerator}/{xp.denominator}:ℝ))^(i+1)/(i+1))")
            W(f"      = ({S.numerator}/{S.denominator}:ℝ) := by")
            W("    norm_num [Finset.sum_range_succ]")
            W("  rw [hsum] at h")
            W(f"  have h1 : (1:ℝ) - ({xp.numerator}/{xp.denominator}:ℝ) = ({one_minus.numerator}/{one_minus.denominator}:ℝ) := by norm_num")
            W("  rw [h1] at h")
            W(f"  have h2 : log ({one_minus.numerator}/{one_minus.denominator}:ℝ) = log ({m}:ℝ) - log ({m0}:ℝ) := by")
            W(f"    rw [log_div (by norm_num) (by norm_num)]")
            W("  rw [h2] at h")
            W("  rw [abs_le] at h")
            W("  rw [Set.mem_Icc] at hm0")
            W("  rw [Set.mem_Icc]")
            W("  constructor <;> linarith")
            W("")
        else:
            fac = factorize(m)
            W(f"/-- log {m} via factorization. -/")
            emit_bound_chain(W, m, fac, name=f"log_bound_{m}")

if __name__ == '__main__':
    import sys as _sys
    dest = _sys.argv[1] if len(_sys.argv) > 1 else '/tmp/logbounds.lean'
    out = []
    W = out.append
    W("import Mathlib")
    W("")
    W("/-!")
    W("# OnlineZetaArcCertBase — Phase 1 increment 5e (part 2), foundation layer")
    W("")
    W("Certified rational arithmetic grounding the numerical certificate of")
    W("`‖etaEuler s 50‖ ≥ 1/100` on the disk circle's upper band.  This module" )
    W("establishes the LOG layer: two-sided rational bounds `log m ∈ [lo, hi]` for" )
    W("every integer `m ∈ [2, 51]`, as exact `Set.Icc` memberships that downstream" )
    W("per-term interval certificates consume via `linarith`.")
    W("")
    W("## Method (generator-script discipline)")
    W("")
    W("Every constant and every tactic script is EMITTED by a Python generator")
    W("(`scripts/rh/cert5e2_*.py`); Lean only REPLAYS the certificates with")
    W("`norm_num`/`linarith` over exact rationals.  Nothing is proved by float")
    W("arithmetic.  Three sources of bounds:")
    W("")
    W("* `m ∈ {2,3,5}`: Mathlib's `log_two_near_10` / `log_three_near_10` /")
    W("  `log_five_near_10` (absolute error ≤ 1e-10), split with `abs_le`.")
    W("* `m` prime, `7 ≤ m ≤ 47`: the Mercator series `Real.abs_log_sub_add_sum_range_le`")
    W("  at a 7-smooth `m0` with `|m/m0 - 1| ≤ 1/3` (so `|1 - m0/m| ≤ 1/3`), combined")
    W("  with the factorization bound for `log m0`.  The remainder")
    W("  `|x|^(n+1)/(1-|x|)` is normalized by `linarith`'s `norm_num` preprocessing.")
    W("* `m` composite: prime factorization, peeling one prime power at a time with")
    W("  `log_mul`/`log_pow` and bounding each prime power from the (earlier) prime" )
    W("  bounds; the final `rlo`/`rhi` comparisons are exact-rational `norm_num`.")
    W("")
    W("All bounds are EXACT `gen5e2` rationals (composite bounds are exact sums of the" )
    W("prime bounds), so no rounding-direction loss is introduced.")
    W("")
    W("NO RH CLAIM: this is certified real-analysis bookkeeping on exact rational" )
    W("constants — logarithm bounds only.  It asserts nothing about the zeros of the" )
    W("Riemann zeta function.")
    W("-/")
    W("")
    W("set_option linter.style.longLine false")
    W("open Real Finset BigOperators")
    W("")
    W("noncomputable section")
    W("namespace OnlineZetaArcCert")
    W("")
    emit_log_bounds(W)
    W("end OnlineZetaArcCert")
    txt = '\n'.join(out) + '\n'
    open(dest, 'w').write(txt)
    print(f"emitted {dest}: {len(out)} lines")
