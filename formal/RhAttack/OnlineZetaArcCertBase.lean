import Mathlib

/-!
# OnlineZetaArcCertBase — Phase 1 increment 5e (part 2), foundation layer

Certified rational arithmetic grounding the numerical certificate of
`‖etaEuler s 50‖ ≥ 1/100` on the disk circle's upper band.  This module
establishes the LOG layer: two-sided rational bounds `log m ∈ [lo, hi]` for
every integer `m ∈ [2, 51]`, as exact `Set.Icc` memberships that downstream
per-term interval certificates consume via `linarith`.

## Method (generator-script discipline)

Every constant and every tactic script is EMITTED by a Python generator
(`scripts/rh/cert5e2_*.py`); Lean only REPLAYS the certificates with
`norm_num`/`linarith` over exact rationals.  Nothing is proved by float
arithmetic.  Three sources of bounds:

* `m ∈ {2,3,5}`: Mathlib's `log_two_near_10` / `log_three_near_10` /
  `log_five_near_10` (absolute error ≤ 1e-10), split with `abs_le`.
* `m` prime, `7 ≤ m ≤ 47`: the Mercator series `Real.abs_log_sub_add_sum_range_le`
  at a 7-smooth `m0` with `|m/m0 - 1| ≤ 1/3` (so `|1 - m0/m| ≤ 1/3`), combined
  with the factorization bound for `log m0`.  The remainder
  `|x|^(n+1)/(1-|x|)` is normalized by `linarith`'s `norm_num` preprocessing.
* `m` composite: prime factorization, peeling one prime power at a time with
  `log_mul`/`log_pow` and bounding each prime power from the (earlier) prime
  bounds; the final `rlo`/`rhi` comparisons are exact-rational `norm_num`.

All bounds are EXACT `gen5e2` rationals (composite bounds are exact sums of the
prime bounds), so no rounding-direction loss is introduced.

NO RH CLAIM: this is certified real-analysis bookkeeping on exact rational
constants — logarithm bounds only.  It asserts nothing about the zeros of the
Riemann zeta function.
-/

set_option linter.style.longLine false
open Real Finset BigOperators

noncomputable section
namespace OnlineZetaArcCert

-- ─── Log bounds: log m ∈ Icc (exact LB Fractions) for m ∈ [2,51] ───
/-- log 2 via Mathlib `log_two_near_10`. -/
theorem log_bound_2 : log (2:ℝ) ∈ Set.Icc (574417999917129/828710000000000:ℝ) (574418000082871/828710000000000:ℝ) := by
  have h := log_two_near_10
  rw [abs_le] at h
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- log 3 via Mathlib `log_three_near_10`. -/
theorem log_bound_3 : log (3:ℝ) ∈ Set.Icc (109861228857/100000000000:ℝ) (109861228877/100000000000:ℝ) := by
  have h := log_three_near_10
  rw [abs_le] at h
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- log 4 via factorization. -/
theorem log_bound_4 : log (4:ℝ) ∈ Set.Icc (574417999917129/414355000000000:ℝ) (574418000082871/414355000000000:ℝ) := by
  have hq2 := log_bound_2
  have st0 : log (4:ℝ) = 2 * log (2:ℝ) := by
    have : (4:ℝ) = (2:ℝ)^2 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (4:ℝ) = 2 * log (2:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 2 * (574417999917129/828710000000000:ℝ) ≤ 2 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 2 * log (2:ℝ) ≤ 2 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have rlo : (574417999917129/414355000000000:ℝ) ≤ 2 * (574417999917129/828710000000000:ℝ) := by norm_num
  have rhi : 2 * (574418000082871/828710000000000:ℝ) ≤ (574418000082871/414355000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 5 via Mathlib `log_five_near_10`. -/
theorem log_bound_5 : log (5:ℝ) ∈ Set.Icc (160943791233/100000000000:ℝ) (160943791253/100000000000:ℝ) := by
  have h := log_five_near_10
  rw [abs_le] at h
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- log 6 via factorization. -/
theorem log_bound_6 : log (6:ℝ) ∈ Set.Icc (14848489895779737/8287100000000000:ℝ) (14848489899094577/8287100000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq3 := log_bound_3
  have st0 : log (6:ℝ) = 1 * log (2:ℝ) + log (3:ℝ) := by
    have : (6:ℝ) = (2:ℝ)^1 * (3:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (3:ℝ) = 1 * log (3:ℝ) := by
    have : (3:ℝ) = (3:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (6:ℝ) = 1 * log (2:ℝ) + 1 * log (3:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'1 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have rlo : (14848489895779737/8287100000000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 1 * (109861228857/100000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 1 * (109861228877/100000000000:ℝ) ≤ (14848489899094577/8287100000000000:ℝ) := by norm_num
  constructor <;> linarith

theorem log_bound_8_aux : log (8:ℝ) ∈ Set.Icc (1723253999751387/828710000000000:ℝ) (1723254000248613/828710000000000:ℝ) := by
  have hq2 := log_bound_2
  have st0 : log (8:ℝ) = 3 * log (2:ℝ) := by
    have : (8:ℝ) = (2:ℝ)^3 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (8:ℝ) = 3 * log (2:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 3 * (574417999917129/828710000000000:ℝ) ≤ 3 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 3 * log (2:ℝ) ≤ 3 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have rlo : (1723253999751387/828710000000000:ℝ) ≤ 3 * (574417999917129/828710000000000:ℝ) := by norm_num
  have rhi : 3 * (574418000082871/828710000000000:ℝ) ≤ (1723254000248613/828710000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 7: m0=8, series x'=1/8, n=12. -/
theorem log_bound_7 : log (7:ℝ) ∈ Set.Icc (299984265286218148412309971/154161416692039680000000000:ℝ) (42854895054193707688308397/22023059527434240000000000:ℝ) := by
  have hm0 := log_bound_8_aux
  have h := abs_log_sub_add_sum_range_le (x := (1/8:ℝ))
    (by norm_num) 12
  have hsum : (∑ i ∈ range 12, ((1/8:ℝ))^(i+1)/(i+1))
      = (127182234965603/952451947560960:ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have h1 : (1:ℝ) - (1/8:ℝ) = (7/8:ℝ) := by norm_num
  rw [h1] at h
  have h2 : log (7/8:ℝ) = log (7:ℝ) - log (8:ℝ) := by
    rw [log_div (by norm_num) (by norm_num)]
  rw [h2] at h
  rw [abs_le] at h
  rw [Set.mem_Icc] at hm0
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- log 8 via factorization. -/
theorem log_bound_8 : log (8:ℝ) ∈ Set.Icc (1723253999751387/828710000000000:ℝ) (1723254000248613/828710000000000:ℝ) := by
  have hq2 := log_bound_2
  have st0 : log (8:ℝ) = 3 * log (2:ℝ) := by
    have : (8:ℝ) = (2:ℝ)^3 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (8:ℝ) = 3 * log (2:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 3 * (574417999917129/828710000000000:ℝ) ≤ 3 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 3 * log (2:ℝ) ≤ 3 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have rlo : (1723253999751387/828710000000000:ℝ) ≤ 3 * (574417999917129/828710000000000:ℝ) := by norm_num
  have rhi : 3 * (574418000082871/828710000000000:ℝ) ≤ (1723254000248613/828710000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 9 via factorization. -/
theorem log_bound_9 : log (9:ℝ) ∈ Set.Icc (109861228857/50000000000:ℝ) (109861228877/50000000000:ℝ) := by
  have hq3 := log_bound_3
  have st0 : log (9:ℝ) = 2 * log (3:ℝ) := by
    have : (9:ℝ) = (3:ℝ)^2 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (9:ℝ) = 2 * log (3:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 2 * (109861228857/100000000000:ℝ) ≤ 2 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'0 : 2 * log (3:ℝ) ≤ 2 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have rlo : (109861228857/50000000000:ℝ) ≤ 2 * (109861228857/100000000000:ℝ) := by norm_num
  have rhi : 2 * (109861228877/100000000000:ℝ) ≤ (109861228877/50000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 10 via factorization. -/
theorem log_bound_10 : log (10:ℝ) ∈ Set.Icc (19081752922441233/8287100000000000:ℝ) (19081752925756073/8287100000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq5 := log_bound_5
  have st0 : log (10:ℝ) = 1 * log (2:ℝ) + log (5:ℝ) := by
    have : (10:ℝ) = (2:ℝ)^1 * (5:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (5:ℝ) = 1 * log (5:ℝ) := by
    have : (5:ℝ) = (5:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (10:ℝ) = 1 * log (2:ℝ) + 1 * log (5:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (160943791233/100000000000:ℝ) ≤ 1 * log (5:ℝ) := mul_le_mul_of_nonneg_left hq5.1 (by norm_num)
  have b'1 : 1 * log (5:ℝ) ≤ 1 * (160943791253/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq5.2 (by norm_num)
  have rlo : (19081752922441233/8287100000000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 1 * (160943791233/100000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 1 * (160943791253/100000000000:ℝ) ≤ (19081752925756073/8287100000000000:ℝ) := by norm_num
  constructor <;> linarith

theorem log_bound_12_aux : log (12:ℝ) ∈ Set.Icc (20592669894951027/8287100000000000:ℝ) (20592669899923287/8287100000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq3 := log_bound_3
  have st0 : log (12:ℝ) = 2 * log (2:ℝ) + log (3:ℝ) := by
    have : (12:ℝ) = (2:ℝ)^2 * (3:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (3:ℝ) = 1 * log (3:ℝ) := by
    have : (3:ℝ) = (3:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (12:ℝ) = 2 * log (2:ℝ) + 1 * log (3:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 2 * (574417999917129/828710000000000:ℝ) ≤ 2 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 2 * log (2:ℝ) ≤ 2 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'1 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have rlo : (20592669894951027/8287100000000000:ℝ) ≤ 2 * (574417999917129/828710000000000:ℝ) + 1 * (109861228857/100000000000:ℝ) := by norm_num
  have rhi : 2 * (574418000082871/828710000000000:ℝ) + 1 * (109861228877/100000000000:ℝ) ≤ (20592669899923287/8287100000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 11: m0=12, series x'=1/12, n=10. -/
theorem log_bound_11 : log (11:ℝ) ∈ Set.Icc (277560252998466344931473837/115751616086937600000000000:ℝ) (277560253068257215169573897/115751616086937600000000000:ℝ) := by
  have hm0 := log_bound_12_aux
  have h := abs_log_sub_add_sum_range_le (x := (1/12:ℝ))
    (by norm_num) 10
  have hsum : (∑ i ∈ range 10, ((1/12:ℝ))^(i+1)/(i+1))
      = (226275635069/2600529297408:ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have h1 : (1:ℝ) - (1/12:ℝ) = (11/12:ℝ) := by norm_num
  rw [h1] at h
  have h2 : log (11/12:ℝ) = log (11:ℝ) - log (12:ℝ) := by
    rw [log_div (by norm_num) (by norm_num)]
  rw [h2] at h
  rw [abs_le] at h
  rw [Set.mem_Icc] at hm0
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- log 12 via factorization. -/
theorem log_bound_12 : log (12:ℝ) ∈ Set.Icc (20592669894951027/8287100000000000:ℝ) (20592669899923287/8287100000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq3 := log_bound_3
  have st0 : log (12:ℝ) = 2 * log (2:ℝ) + log (3:ℝ) := by
    have : (12:ℝ) = (2:ℝ)^2 * (3:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (3:ℝ) = 1 * log (3:ℝ) := by
    have : (3:ℝ) = (3:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (12:ℝ) = 2 * log (2:ℝ) + 1 * log (3:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 2 * (574417999917129/828710000000000:ℝ) ≤ 2 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 2 * log (2:ℝ) ≤ 2 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'1 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have rlo : (20592669894951027/8287100000000000:ℝ) ≤ 2 * (574417999917129/828710000000000:ℝ) + 1 * (109861228857/100000000000:ℝ) := by norm_num
  have rhi : 2 * (574418000082871/828710000000000:ℝ) + 1 * (109861228877/100000000000:ℝ) ≤ (20592669899923287/8287100000000000:ℝ) := by norm_num
  constructor <;> linarith

theorem log_bound_14_aux : log (14:ℝ) ∈ Set.Icc (406840816601675350743106003/154161416692039680000000000:ℝ) (58120116675092205641051821/22023059527434240000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq7 := log_bound_7
  have st0 : log (14:ℝ) = 1 * log (2:ℝ) + log (7:ℝ) := by
    have : (14:ℝ) = (2:ℝ)^1 * (7:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (7:ℝ) = 1 * log (7:ℝ) := by
    have : (7:ℝ) = (7:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (14:ℝ) = 1 * log (2:ℝ) + 1 * log (7:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (299984265286218148412309971/154161416692039680000000000:ℝ) ≤ 1 * log (7:ℝ) := mul_le_mul_of_nonneg_left hq7.1 (by norm_num)
  have b'1 : 1 * log (7:ℝ) ≤ 1 * (42854895054193707688308397/22023059527434240000000000:ℝ) := mul_le_mul_of_nonneg_left hq7.2 (by norm_num)
  have rlo : (406840816601675350743106003/154161416692039680000000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 1 * (299984265286218148412309971/154161416692039680000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 1 * (42854895054193707688308397/22023059527434240000000000:ℝ) ≤ (58120116675092205641051821/22023059527434240000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 13: m0=14, series x'=1/14, n=9. -/
theorem log_bound_13 : log (13:ℝ) ∈ Set.Icc (29633446162689782031753354979605239/11553228558399931510947840000000000:ℝ) (29633446172066427198351135266488511/11553228558399931510947840000000000:ℝ) := by
  have hm0 := log_bound_14_aux
  have h := abs_log_sub_add_sum_range_le (x := (1/14:ℝ))
    (by norm_num) 9
  have hsum : (∑ i ∈ range 9, ((1/14:ℝ))^(i+1)/(i+1))
      = (275606690351/3718988421120:ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have h1 : (1:ℝ) - (1/14:ℝ) = (13/14:ℝ) := by norm_num
  rw [h1] at h
  have h2 : log (13/14:ℝ) = log (13:ℝ) - log (14:ℝ) := by
    rw [log_div (by norm_num) (by norm_num)]
  rw [h2] at h
  rw [abs_le] at h
  rw [Set.mem_Icc] at hm0
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- log 14 via factorization. -/
theorem log_bound_14 : log (14:ℝ) ∈ Set.Icc (406840816601675350743106003/154161416692039680000000000:ℝ) (58120116675092205641051821/22023059527434240000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq7 := log_bound_7
  have st0 : log (14:ℝ) = 1 * log (2:ℝ) + log (7:ℝ) := by
    have : (14:ℝ) = (2:ℝ)^1 * (7:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (7:ℝ) = 1 * log (7:ℝ) := by
    have : (7:ℝ) = (7:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (14:ℝ) = 1 * log (2:ℝ) + 1 * log (7:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (299984265286218148412309971/154161416692039680000000000:ℝ) ≤ 1 * log (7:ℝ) := mul_le_mul_of_nonneg_left hq7.1 (by norm_num)
  have b'1 : 1 * log (7:ℝ) ≤ 1 * (42854895054193707688308397/22023059527434240000000000:ℝ) := mul_le_mul_of_nonneg_left hq7.2 (by norm_num)
  have rlo : (406840816601675350743106003/154161416692039680000000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 1 * (299984265286218148412309971/154161416692039680000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 1 * (42854895054193707688308397/22023059527434240000000000:ℝ) ≤ (58120116675092205641051821/22023059527434240000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 15 via factorization. -/
theorem log_bound_15 : log (15:ℝ) ∈ Set.Icc (27080502009/10000000000:ℝ) (27080502013/10000000000:ℝ) := by
  have hq3 := log_bound_3
  have hq5 := log_bound_5
  have st0 : log (15:ℝ) = 1 * log (3:ℝ) + log (5:ℝ) := by
    have : (15:ℝ) = (3:ℝ)^1 * (5:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (5:ℝ) = 1 * log (5:ℝ) := by
    have : (5:ℝ) = (5:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (15:ℝ) = 1 * log (3:ℝ) + 1 * log (5:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'0 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have b1 : 1 * (160943791233/100000000000:ℝ) ≤ 1 * log (5:ℝ) := mul_le_mul_of_nonneg_left hq5.1 (by norm_num)
  have b'1 : 1 * log (5:ℝ) ≤ 1 * (160943791253/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq5.2 (by norm_num)
  have rlo : (27080502009/10000000000:ℝ) ≤ 1 * (109861228857/100000000000:ℝ) + 1 * (160943791233/100000000000:ℝ) := by norm_num
  have rhi : 1 * (109861228877/100000000000:ℝ) + 1 * (160943791253/100000000000:ℝ) ≤ (27080502013/10000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 16 via factorization. -/
theorem log_bound_16 : log (16:ℝ) ∈ Set.Icc (574417999917129/207177500000000:ℝ) (574418000082871/207177500000000:ℝ) := by
  have hq2 := log_bound_2
  have st0 : log (16:ℝ) = 4 * log (2:ℝ) := by
    have : (16:ℝ) = (2:ℝ)^4 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (16:ℝ) = 4 * log (2:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 4 * (574417999917129/828710000000000:ℝ) ≤ 4 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 4 * log (2:ℝ) ≤ 4 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have rlo : (574417999917129/207177500000000:ℝ) ≤ 4 * (574417999917129/828710000000000:ℝ) := by norm_num
  have rhi : 4 * (574418000082871/828710000000000:ℝ) ≤ (574418000082871/207177500000000:ℝ) := by norm_num
  constructor <;> linarith

theorem log_bound_18_aux : log (18:ℝ) ∈ Set.Icc (2994099974048523/1035887500000000:ℝ) (5988199949340111/2071775000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq3 := log_bound_3
  have st0 : log (18:ℝ) = 1 * log (2:ℝ) + log (9:ℝ) := by
    have : (18:ℝ) = (2:ℝ)^1 * (9:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (9:ℝ) = 2 * log (3:ℝ) := by
    have : (9:ℝ) = (3:ℝ)^2 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (18:ℝ) = 1 * log (2:ℝ) + 2 * log (3:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 2 * (109861228857/100000000000:ℝ) ≤ 2 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'1 : 2 * log (3:ℝ) ≤ 2 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have rlo : (2994099974048523/1035887500000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 2 * (109861228857/100000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 2 * (109861228877/100000000000:ℝ) ≤ (5988199949340111/2071775000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 17: m0=18, series x'=1/18, n=8. -/
theorem log_bound_17 : log (17:ℝ) ∈ Set.Icc (120273208014987896340311891/42451165310292900000000000:ℝ) (4454563260774510974360653/1572265381862700000000000:ℝ) := by
  have hm0 := log_bound_18_aux
  have h := abs_log_sub_add_sum_range_le (x := (1/18:ℝ))
    (by norm_num) 8
  have hsum : (∑ i ∈ range 8, ((1/18:ℝ))^(i+1)/(i+1))
      = (176367370787/3085588961280:ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have h1 : (1:ℝ) - (1/18:ℝ) = (17/18:ℝ) := by norm_num
  rw [h1] at h
  have h2 : log (17/18:ℝ) = log (17:ℝ) - log (18:ℝ) := by
    rw [log_div (by norm_num) (by norm_num)]
  rw [h2] at h
  rw [abs_le] at h
  rw [Set.mem_Icc] at hm0
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- log 18 via factorization. -/
theorem log_bound_18 : log (18:ℝ) ∈ Set.Icc (2994099974048523/1035887500000000:ℝ) (5988199949340111/2071775000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq3 := log_bound_3
  have st0 : log (18:ℝ) = 1 * log (2:ℝ) + log (9:ℝ) := by
    have : (18:ℝ) = (2:ℝ)^1 * (9:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (9:ℝ) = 2 * log (3:ℝ) := by
    have : (9:ℝ) = (3:ℝ)^2 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (18:ℝ) = 1 * log (2:ℝ) + 2 * log (3:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 2 * (109861228857/100000000000:ℝ) ≤ 2 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'1 : 2 * log (3:ℝ) ≤ 2 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have rlo : (2994099974048523/1035887500000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 2 * (109861228857/100000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 2 * (109861228877/100000000000:ℝ) ≤ (5988199949340111/2071775000000000:ℝ) := by norm_num
  constructor <;> linarith

theorem log_bound_20_aux : log (20:ℝ) ∈ Set.Icc (24825932921612523/8287100000000000:ℝ) (24825932926584783/8287100000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq5 := log_bound_5
  have st0 : log (20:ℝ) = 2 * log (2:ℝ) + log (5:ℝ) := by
    have : (20:ℝ) = (2:ℝ)^2 * (5:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (5:ℝ) = 1 * log (5:ℝ) := by
    have : (5:ℝ) = (5:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (20:ℝ) = 2 * log (2:ℝ) + 1 * log (5:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 2 * (574417999917129/828710000000000:ℝ) ≤ 2 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 2 * log (2:ℝ) ≤ 2 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (160943791233/100000000000:ℝ) ≤ 1 * log (5:ℝ) := mul_le_mul_of_nonneg_left hq5.1 (by norm_num)
  have b'1 : 1 * log (5:ℝ) ≤ 1 * (160943791253/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq5.2 (by norm_num)
  have rlo : (24825932921612523/8287100000000000:ℝ) ≤ 2 * (574417999917129/828710000000000:ℝ) + 1 * (160943791233/100000000000:ℝ) := by norm_num
  have rhi : 2 * (574418000082871/828710000000000:ℝ) + 1 * (160943791253/100000000000:ℝ) ≤ (24825932926584783/8287100000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 19: m0=20, series x'=1/20, n=8. -/
theorem log_bound_19 : log (19:ℝ) ∈ Set.Icc (2492401470568868127187/846477542400000000000:ℝ) (2492401471080235234627/846477542400000000000:ℝ) := by
  have hm0 := log_bound_20_aux
  have h := abs_log_sub_add_sum_range_le (x := (1/20:ℝ))
    (by norm_num) 8
  have hsum : (∑ i ∈ range 8, ((1/20:ℝ))^(i+1)/(i+1))
      = (220602200501/4300800000000:ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have h1 : (1:ℝ) - (1/20:ℝ) = (19/20:ℝ) := by norm_num
  rw [h1] at h
  have h2 : log (19/20:ℝ) = log (19:ℝ) - log (20:ℝ) := by
    rw [log_div (by norm_num) (by norm_num)]
  rw [h2] at h
  rw [abs_le] at h
  rw [Set.mem_Icc] at hm0
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- log 20 via factorization. -/
theorem log_bound_20 : log (20:ℝ) ∈ Set.Icc (24825932921612523/8287100000000000:ℝ) (24825932926584783/8287100000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq5 := log_bound_5
  have st0 : log (20:ℝ) = 2 * log (2:ℝ) + log (5:ℝ) := by
    have : (20:ℝ) = (2:ℝ)^2 * (5:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (5:ℝ) = 1 * log (5:ℝ) := by
    have : (5:ℝ) = (5:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (20:ℝ) = 2 * log (2:ℝ) + 1 * log (5:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 2 * (574417999917129/828710000000000:ℝ) ≤ 2 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 2 * log (2:ℝ) ≤ 2 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (160943791233/100000000000:ℝ) ≤ 1 * log (5:ℝ) := mul_le_mul_of_nonneg_left hq5.1 (by norm_num)
  have b'1 : 1 * log (5:ℝ) ≤ 1 * (160943791253/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq5.2 (by norm_num)
  have rlo : (24825932921612523/8287100000000000:ℝ) ≤ 2 * (574417999917129/828710000000000:ℝ) + 1 * (160943791233/100000000000:ℝ) := by norm_num
  have rhi : 2 * (574418000082871/828710000000000:ℝ) + 1 * (160943791253/100000000000:ℝ) ≤ (24825932926584783/8287100000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 21 via factorization. -/
theorem log_bound_21 : log (21:ℝ) ∈ Set.Icc (2346739460437266300791802143/770807083460198400000000000:ℝ) (335248494436730963501869409/110115297637171200000000000:ℝ) := by
  have hq3 := log_bound_3
  have hq7 := log_bound_7
  have st0 : log (21:ℝ) = 1 * log (3:ℝ) + log (7:ℝ) := by
    have : (21:ℝ) = (3:ℝ)^1 * (7:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (7:ℝ) = 1 * log (7:ℝ) := by
    have : (7:ℝ) = (7:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (21:ℝ) = 1 * log (3:ℝ) + 1 * log (7:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'0 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have b1 : 1 * (299984265286218148412309971/154161416692039680000000000:ℝ) ≤ 1 * log (7:ℝ) := mul_le_mul_of_nonneg_left hq7.1 (by norm_num)
  have b'1 : 1 * log (7:ℝ) ≤ 1 * (42854895054193707688308397/22023059527434240000000000:ℝ) := mul_le_mul_of_nonneg_left hq7.2 (by norm_num)
  have rlo : (2346739460437266300791802143/770807083460198400000000000:ℝ) ≤ 1 * (109861228857/100000000000:ℝ) + 1 * (299984265286218148412309971/154161416692039680000000000:ℝ) := by norm_num
  have rhi : 1 * (109861228877/100000000000:ℝ) + 1 * (42854895054193707688308397/22023059527434240000000000:ℝ) ≤ (335248494436730963501869409/110115297637171200000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 22 via factorization. -/
theorem log_bound_22 : log (22:ℝ) ∈ Set.Icc (357793159322553263322780077/115751616086937600000000000:ℝ) (357793159415494456778267657/115751616086937600000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq11 := log_bound_11
  have st0 : log (22:ℝ) = 1 * log (2:ℝ) + log (11:ℝ) := by
    have : (22:ℝ) = (2:ℝ)^1 * (11:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (11:ℝ) = 1 * log (11:ℝ) := by
    have : (11:ℝ) = (11:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (22:ℝ) = 1 * log (2:ℝ) + 1 * log (11:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (277560252998466344931473837/115751616086937600000000000:ℝ) ≤ 1 * log (11:ℝ) := mul_le_mul_of_nonneg_left hq11.1 (by norm_num)
  have b'1 : 1 * log (11:ℝ) ≤ 1 * (277560253068257215169573897/115751616086937600000000000:ℝ) := mul_le_mul_of_nonneg_left hq11.2 (by norm_num)
  have rlo : (357793159322553263322780077/115751616086937600000000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 1 * (277560252998466344931473837/115751616086937600000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 1 * (277560253068257215169573897/115751616086937600000000000:ℝ) ≤ (357793159415494456778267657/115751616086937600000000000:ℝ) := by norm_num
  constructor <;> linarith

theorem log_bound_24_aux : log (24:ℝ) ∈ Set.Icc (26336849894122317/8287100000000000:ℝ) (26336849900751997/8287100000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq3 := log_bound_3
  have st0 : log (24:ℝ) = 3 * log (2:ℝ) + log (3:ℝ) := by
    have : (24:ℝ) = (2:ℝ)^3 * (3:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (3:ℝ) = 1 * log (3:ℝ) := by
    have : (3:ℝ) = (3:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (24:ℝ) = 3 * log (2:ℝ) + 1 * log (3:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 3 * (574417999917129/828710000000000:ℝ) ≤ 3 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 3 * log (2:ℝ) ≤ 3 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'1 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have rlo : (26336849894122317/8287100000000000:ℝ) ≤ 3 * (574417999917129/828710000000000:ℝ) + 1 * (109861228857/100000000000:ℝ) := by norm_num
  have rhi : 3 * (574418000082871/828710000000000:ℝ) + 1 * (109861228877/100000000000:ℝ) ≤ (26336849900751997/8287100000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 23: m0=24, series x'=1/24, n=7. -/
theorem log_bound_23 : log (23:ℝ) ∈ Set.Icc (4684391706832985964225653/1493988310886400000000000:ℝ) (780731951342750276960483/248998051814400000000000:ℝ) := by
  have hm0 := log_bound_24_aux
  have h := abs_log_sub_add_sum_range_le (x := (1/24:ℝ))
    (by norm_num) 7
  have hsum : (∑ i ∈ range 7, ((1/24:ℝ))^(i+1)/(i+1))
      = (6831945937/160526499840:ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have h1 : (1:ℝ) - (1/24:ℝ) = (23/24:ℝ) := by norm_num
  rw [h1] at h
  have h2 : log (23/24:ℝ) = log (23:ℝ) - log (24:ℝ) := by
    rw [log_div (by norm_num) (by norm_num)]
  rw [h2] at h
  rw [abs_le] at h
  rw [Set.mem_Icc] at hm0
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- log 24 via factorization. -/
theorem log_bound_24 : log (24:ℝ) ∈ Set.Icc (26336849894122317/8287100000000000:ℝ) (26336849900751997/8287100000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq3 := log_bound_3
  have st0 : log (24:ℝ) = 3 * log (2:ℝ) + log (3:ℝ) := by
    have : (24:ℝ) = (2:ℝ)^3 * (3:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (3:ℝ) = 1 * log (3:ℝ) := by
    have : (3:ℝ) = (3:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (24:ℝ) = 3 * log (2:ℝ) + 1 * log (3:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 3 * (574417999917129/828710000000000:ℝ) ≤ 3 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 3 * log (2:ℝ) ≤ 3 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'1 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have rlo : (26336849894122317/8287100000000000:ℝ) ≤ 3 * (574417999917129/828710000000000:ℝ) + 1 * (109861228857/100000000000:ℝ) := by norm_num
  have rhi : 3 * (574418000082871/828710000000000:ℝ) + 1 * (109861228877/100000000000:ℝ) ≤ (26336849900751997/8287100000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 25 via factorization. -/
theorem log_bound_25 : log (25:ℝ) ∈ Set.Icc (160943791233/50000000000:ℝ) (160943791253/50000000000:ℝ) := by
  have hq5 := log_bound_5
  have st0 : log (25:ℝ) = 2 * log (5:ℝ) := by
    have : (25:ℝ) = (5:ℝ)^2 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (25:ℝ) = 2 * log (5:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 2 * (160943791233/100000000000:ℝ) ≤ 2 * log (5:ℝ) := mul_le_mul_of_nonneg_left hq5.1 (by norm_num)
  have b'0 : 2 * log (5:ℝ) ≤ 2 * (160943791253/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq5.2 (by norm_num)
  have rlo : (160943791233/50000000000:ℝ) ≤ 2 * (160943791233/100000000000:ℝ) := by norm_num
  have rhi : 2 * (160943791253/100000000000:ℝ) ≤ (160943791253/50000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 26 via factorization. -/
theorem log_bound_26 : log (26:ℝ) ∈ Set.Icc (7528306792625693794530486765702091/2310645711679986302189568000000000:ℝ) (7528306794963151970186040083516659/2310645711679986302189568000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq13 := log_bound_13
  have st0 : log (26:ℝ) = 1 * log (2:ℝ) + log (13:ℝ) := by
    have : (26:ℝ) = (2:ℝ)^1 * (13:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (13:ℝ) = 1 * log (13:ℝ) := by
    have : (13:ℝ) = (13:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (26:ℝ) = 1 * log (2:ℝ) + 1 * log (13:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (29633446162689782031753354979605239/11553228558399931510947840000000000:ℝ) ≤ 1 * log (13:ℝ) := mul_le_mul_of_nonneg_left hq13.1 (by norm_num)
  have b'1 : 1 * log (13:ℝ) ≤ 1 * (29633446172066427198351135266488511/11553228558399931510947840000000000:ℝ) := mul_le_mul_of_nonneg_left hq13.2 (by norm_num)
  have rlo : (7528306792625693794530486765702091/2310645711679986302189568000000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 1 * (29633446162689782031753354979605239/11553228558399931510947840000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 1 * (29633446172066427198351135266488511/11553228558399931510947840000000000:ℝ) ≤ (7528306794963151970186040083516659/2310645711679986302189568000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 27 via factorization. -/
theorem log_bound_27 : log (27:ℝ) ∈ Set.Icc (329583686571/100000000000:ℝ) (329583686631/100000000000:ℝ) := by
  have hq3 := log_bound_3
  have st0 : log (27:ℝ) = 3 * log (3:ℝ) := by
    have : (27:ℝ) = (3:ℝ)^3 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (27:ℝ) = 3 * log (3:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 3 * (109861228857/100000000000:ℝ) ≤ 3 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'0 : 3 * log (3:ℝ) ≤ 3 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have rlo : (329583686571/100000000000:ℝ) ≤ 3 * (109861228857/100000000000:ℝ) := by norm_num
  have rhi : 3 * (109861228877/100000000000:ℝ) ≤ (329583686631/100000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 28 via factorization. -/
theorem log_bound_28 : log (28:ℝ) ∈ Set.Icc (102739473583426510614780407/30832283338407936000000000:ℝ) (14677067659198140718759049/4404611905486848000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq7 := log_bound_7
  have st0 : log (28:ℝ) = 2 * log (2:ℝ) + log (7:ℝ) := by
    have : (28:ℝ) = (2:ℝ)^2 * (7:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (7:ℝ) = 1 * log (7:ℝ) := by
    have : (7:ℝ) = (7:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (28:ℝ) = 2 * log (2:ℝ) + 1 * log (7:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 2 * (574417999917129/828710000000000:ℝ) ≤ 2 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 2 * log (2:ℝ) ≤ 2 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (299984265286218148412309971/154161416692039680000000000:ℝ) ≤ 1 * log (7:ℝ) := mul_le_mul_of_nonneg_left hq7.1 (by norm_num)
  have b'1 : 1 * log (7:ℝ) ≤ 1 * (42854895054193707688308397/22023059527434240000000000:ℝ) := mul_le_mul_of_nonneg_left hq7.2 (by norm_num)
  have rlo : (102739473583426510614780407/30832283338407936000000000:ℝ) ≤ 2 * (574417999917129/828710000000000:ℝ) + 1 * (299984265286218148412309971/154161416692039680000000000:ℝ) := by norm_num
  have rhi : 2 * (574418000082871/828710000000000:ℝ) + 1 * (42854895054193707688308397/22023059527434240000000000:ℝ) ≤ (14677067659198140718759049/4404611905486848000000000:ℝ) := by norm_num
  constructor <;> linarith

theorem log_bound_30_aux : log (30:ℝ) ∈ Set.Icc (352325785238121/103588750000000:ℝ) (1409303141201097/414355000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq3 := log_bound_3
  have hq5 := log_bound_5
  have st0 : log (30:ℝ) = 1 * log (2:ℝ) + log (15:ℝ) := by
    have : (30:ℝ) = (2:ℝ)^1 * (15:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (15:ℝ) = 1 * log (3:ℝ) + log (5:ℝ) := by
    have : (15:ℝ) = (3:ℝ)^1 * (5:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st2 : log (5:ℝ) = 1 * log (5:ℝ) := by
    have : (5:ℝ) = (5:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (30:ℝ) = 1 * log (2:ℝ) + 1 * log (3:ℝ) + 1 * log (5:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'1 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have b2 : 1 * (160943791233/100000000000:ℝ) ≤ 1 * log (5:ℝ) := mul_le_mul_of_nonneg_left hq5.1 (by norm_num)
  have b'2 : 1 * log (5:ℝ) ≤ 1 * (160943791253/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq5.2 (by norm_num)
  have rlo : (352325785238121/103588750000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 1 * (109861228857/100000000000:ℝ) + 1 * (160943791233/100000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 1 * (109861228877/100000000000:ℝ) + 1 * (160943791253/100000000000:ℝ) ≤ (1409303141201097/414355000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 29: m0=30, series x'=1/30, n=7. -/
theorem log_bound_29 : log (29:ℝ) ∈ Set.Icc (77429898552322499203/22994682519375000000:ℝ) (619439188529534566717/183957460155000000000:ℝ) := by
  have hm0 := log_bound_30_aux
  have h := abs_log_sub_add_sum_range_le (x := (1/30:ℝ))
    (by norm_num) 7
  have hsum : (∑ i ∈ range 7, ((1/30:ℝ))^(i+1)/(i+1))
      = (96110899/2835000000:ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have h1 : (1:ℝ) - (1/30:ℝ) = (29/30:ℝ) := by norm_num
  rw [h1] at h
  have h2 : log (29/30:ℝ) = log (29:ℝ) - log (30:ℝ) := by
    rw [log_div (by norm_num) (by norm_num)]
  rw [h2] at h
  rw [abs_le] at h
  rw [Set.mem_Icc] at hm0
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- log 30 via factorization. -/
theorem log_bound_30 : log (30:ℝ) ∈ Set.Icc (352325785238121/103588750000000:ℝ) (1409303141201097/414355000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq3 := log_bound_3
  have hq5 := log_bound_5
  have st0 : log (30:ℝ) = 1 * log (2:ℝ) + log (15:ℝ) := by
    have : (30:ℝ) = (2:ℝ)^1 * (15:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (15:ℝ) = 1 * log (3:ℝ) + log (5:ℝ) := by
    have : (15:ℝ) = (3:ℝ)^1 * (5:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st2 : log (5:ℝ) = 1 * log (5:ℝ) := by
    have : (5:ℝ) = (5:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (30:ℝ) = 1 * log (2:ℝ) + 1 * log (3:ℝ) + 1 * log (5:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'1 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have b2 : 1 * (160943791233/100000000000:ℝ) ≤ 1 * log (5:ℝ) := mul_le_mul_of_nonneg_left hq5.1 (by norm_num)
  have b'2 : 1 * log (5:ℝ) ≤ 1 * (160943791253/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq5.2 (by norm_num)
  have rlo : (352325785238121/103588750000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 1 * (109861228857/100000000000:ℝ) + 1 * (160943791233/100000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 1 * (109861228877/100000000000:ℝ) + 1 * (160943791253/100000000000:ℝ) ≤ (1409303141201097/414355000000000:ℝ) := by norm_num
  constructor <;> linarith

theorem log_bound_32_aux : log (32:ℝ) ∈ Set.Icc (574417999917129/165742000000000:ℝ) (574418000082871/165742000000000:ℝ) := by
  have hq2 := log_bound_2
  have st0 : log (32:ℝ) = 5 * log (2:ℝ) := by
    have : (32:ℝ) = (2:ℝ)^5 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (32:ℝ) = 5 * log (2:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 5 * (574417999917129/828710000000000:ℝ) ≤ 5 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 5 * log (2:ℝ) ≤ 5 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have rlo : (574417999917129/165742000000000:ℝ) ≤ 5 * (574417999917129/828710000000000:ℝ) := by norm_num
  have rhi : 5 * (574418000082871/828710000000000:ℝ) ≤ (574418000082871/165742000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 31: m0=32, series x'=1/32, n=7. -/
theorem log_bound_31 : log (31:ℝ) ∈ Set.Icc (6216302386466863064272589/1810228756611072000000000:ℝ) (1554075597070122706685759/452557189152768000000000:ℝ) := by
  have hm0 := log_bound_32_aux
  have h := abs_log_sub_add_sum_range_le (x := (1/32:ℝ))
    (by norm_num) 7
  have hsum : (∑ i ∈ range 7, ((1/32:ℝ))^(i+1)/(i+1))
      = (114542081599/3607772528640:ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have h1 : (1:ℝ) - (1/32:ℝ) = (31/32:ℝ) := by norm_num
  rw [h1] at h
  have h2 : log (31/32:ℝ) = log (31:ℝ) - log (32:ℝ) := by
    rw [log_div (by norm_num) (by norm_num)]
  rw [h2] at h
  rw [abs_le] at h
  rw [Set.mem_Icc] at hm0
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- log 32 via factorization. -/
theorem log_bound_32 : log (32:ℝ) ∈ Set.Icc (574417999917129/165742000000000:ℝ) (574418000082871/165742000000000:ℝ) := by
  have hq2 := log_bound_2
  have st0 : log (32:ℝ) = 5 * log (2:ℝ) := by
    have : (32:ℝ) = (2:ℝ)^5 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (32:ℝ) = 5 * log (2:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 5 * (574417999917129/828710000000000:ℝ) ≤ 5 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 5 * log (2:ℝ) ≤ 5 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have rlo : (574417999917129/165742000000000:ℝ) ≤ 5 * (574417999917129/828710000000000:ℝ) := by norm_num
  have rhi : 5 * (574418000082871/828710000000000:ℝ) ≤ (574418000082871/165742000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 33 via factorization. -/
theorem log_bound_33 : log (33:ℝ) ∈ Set.Icc (404726400853412889750257069/115751616086937600000000000:ℝ) (404726400946354083205744649/115751616086937600000000000:ℝ) := by
  have hq3 := log_bound_3
  have hq11 := log_bound_11
  have st0 : log (33:ℝ) = 1 * log (3:ℝ) + log (11:ℝ) := by
    have : (33:ℝ) = (3:ℝ)^1 * (11:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (11:ℝ) = 1 * log (11:ℝ) := by
    have : (11:ℝ) = (11:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (33:ℝ) = 1 * log (3:ℝ) + 1 * log (11:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'0 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have b1 : 1 * (277560252998466344931473837/115751616086937600000000000:ℝ) ≤ 1 * log (11:ℝ) := mul_le_mul_of_nonneg_left hq11.1 (by norm_num)
  have b'1 : 1 * log (11:ℝ) ≤ 1 * (277560253068257215169573897/115751616086937600000000000:ℝ) := mul_le_mul_of_nonneg_left hq11.2 (by norm_num)
  have rlo : (404726400853412889750257069/115751616086937600000000000:ℝ) ≤ 1 * (109861228857/100000000000:ℝ) + 1 * (277560252998466344931473837/115751616086937600000000000:ℝ) := by norm_num
  have rhi : 1 * (109861228877/100000000000:ℝ) + 1 * (277560253068257215169573897/115751616086937600000000000:ℝ) ≤ (404726400946354083205744649/115751616086937600000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 34 via factorization. -/
theorem log_bound_34 : log (34:ℝ) ∈ Set.Icc (149698113556962599809282601/42451165310292900000000000:ℝ) (5544374577458397512546923/1572265381862700000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq17 := log_bound_17
  have st0 : log (34:ℝ) = 1 * log (2:ℝ) + log (17:ℝ) := by
    have : (34:ℝ) = (2:ℝ)^1 * (17:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (17:ℝ) = 1 * log (17:ℝ) := by
    have : (17:ℝ) = (17:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (34:ℝ) = 1 * log (2:ℝ) + 1 * log (17:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (120273208014987896340311891/42451165310292900000000000:ℝ) ≤ 1 * log (17:ℝ) := mul_le_mul_of_nonneg_left hq17.1 (by norm_num)
  have b'1 : 1 * log (17:ℝ) ≤ 1 * (4454563260774510974360653/1572265381862700000000000:ℝ) := mul_le_mul_of_nonneg_left hq17.2 (by norm_num)
  have rlo : (149698113556962599809282601/42451165310292900000000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 1 * (120273208014987896340311891/42451165310292900000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 1 * (4454563260774510974360653/1572265381862700000000000:ℝ) ≤ (5544374577458397512546923/1572265381862700000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 35 via factorization. -/
theorem log_bound_35 : log (35:ℝ) ∈ Set.Icc (2740487469644448527605156127/770807083460198400000000000:ℝ) (391498210037756995903777121/110115297637171200000000000:ℝ) := by
  have hq5 := log_bound_5
  have hq7 := log_bound_7
  have st0 : log (35:ℝ) = 1 * log (5:ℝ) + log (7:ℝ) := by
    have : (35:ℝ) = (5:ℝ)^1 * (7:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (7:ℝ) = 1 * log (7:ℝ) := by
    have : (7:ℝ) = (7:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (35:ℝ) = 1 * log (5:ℝ) + 1 * log (7:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (160943791233/100000000000:ℝ) ≤ 1 * log (5:ℝ) := mul_le_mul_of_nonneg_left hq5.1 (by norm_num)
  have b'0 : 1 * log (5:ℝ) ≤ 1 * (160943791253/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq5.2 (by norm_num)
  have b1 : 1 * (299984265286218148412309971/154161416692039680000000000:ℝ) ≤ 1 * log (7:ℝ) := mul_le_mul_of_nonneg_left hq7.1 (by norm_num)
  have b'1 : 1 * log (7:ℝ) ≤ 1 * (42854895054193707688308397/22023059527434240000000000:ℝ) := mul_le_mul_of_nonneg_left hq7.2 (by norm_num)
  have rlo : (2740487469644448527605156127/770807083460198400000000000:ℝ) ≤ 1 * (160943791233/100000000000:ℝ) + 1 * (299984265286218148412309971/154161416692039680000000000:ℝ) := by norm_num
  have rhi : 1 * (160943791253/100000000000:ℝ) + 1 * (42854895054193707688308397/22023059527434240000000000:ℝ) ≤ (391498210037756995903777121/110115297637171200000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 36 via factorization. -/
theorem log_bound_36 : log (36:ℝ) ∈ Set.Icc (14848489895779737/4143550000000000:ℝ) (14848489899094577/4143550000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq3 := log_bound_3
  have st0 : log (36:ℝ) = 2 * log (2:ℝ) + log (9:ℝ) := by
    have : (36:ℝ) = (2:ℝ)^2 * (9:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (9:ℝ) = 2 * log (3:ℝ) := by
    have : (9:ℝ) = (3:ℝ)^2 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (36:ℝ) = 2 * log (2:ℝ) + 2 * log (3:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 2 * (574417999917129/828710000000000:ℝ) ≤ 2 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 2 * log (2:ℝ) ≤ 2 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 2 * (109861228857/100000000000:ℝ) ≤ 2 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'1 : 2 * log (3:ℝ) ≤ 2 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have rlo : (14848489895779737/4143550000000000:ℝ) ≤ 2 * (574417999917129/828710000000000:ℝ) + 2 * (109861228857/100000000000:ℝ) := by norm_num
  have rhi : 2 * (574418000082871/828710000000000:ℝ) + 2 * (109861228877/100000000000:ℝ) ≤ (14848489899094577/4143550000000000:ℝ) := by norm_num
  constructor <;> linarith

theorem log_bound_36_aux : log (36:ℝ) ∈ Set.Icc (14848489895779737/4143550000000000:ℝ) (14848489899094577/4143550000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq3 := log_bound_3
  have st0 : log (36:ℝ) = 2 * log (2:ℝ) + log (9:ℝ) := by
    have : (36:ℝ) = (2:ℝ)^2 * (9:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (9:ℝ) = 2 * log (3:ℝ) := by
    have : (9:ℝ) = (3:ℝ)^2 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (36:ℝ) = 2 * log (2:ℝ) + 2 * log (3:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 2 * (574417999917129/828710000000000:ℝ) ≤ 2 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 2 * log (2:ℝ) ≤ 2 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 2 * (109861228857/100000000000:ℝ) ≤ 2 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'1 : 2 * log (3:ℝ) ≤ 2 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have rlo : (14848489895779737/4143550000000000:ℝ) ≤ 2 * (574417999917129/828710000000000:ℝ) + 2 * (109861228857/100000000000:ℝ) := by norm_num
  have rhi : 2 * (574418000082871/828710000000000:ℝ) + 2 * (109861228877/100000000000:ℝ) ≤ (14848489899094577/4143550000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 37: m0=36, series x'=-1/36, n=7. -/
theorem log_bound_37 : log (37:ℝ) ∈ Set.Icc (4007520868353893162586943/1109834387197200000000000:ℝ) (667920144873761659909013/184972397866200000000000:ℝ) := by
  have hm0 := log_bound_36_aux
  have h := abs_log_sub_add_sum_range_le (x := (-1/36:ℝ))
    (by norm_num) 7
  have hsum : (∑ i ∈ range 7, ((-1/36:ℝ))^(i+1)/(i+1))
      = (-75148419827/2742745743360:ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have h1 : (1:ℝ) - (-1/36:ℝ) = (37/36:ℝ) := by norm_num
  rw [h1] at h
  have h2 : log (37/36:ℝ) = log (37:ℝ) - log (36:ℝ) := by
    rw [log_div (by norm_num) (by norm_num)]
  rw [h2] at h
  rw [abs_le] at h
  rw [Set.mem_Icc] at hm0
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- log 38 via factorization. -/
theorem log_bound_38 : log (38:ℝ) ∈ Set.Icc (3079134992404220372947/846477542400000000000:ℝ) (3079134993084882988867/846477542400000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq19 := log_bound_19
  have st0 : log (38:ℝ) = 1 * log (2:ℝ) + log (19:ℝ) := by
    have : (38:ℝ) = (2:ℝ)^1 * (19:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (19:ℝ) = 1 * log (19:ℝ) := by
    have : (19:ℝ) = (19:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (38:ℝ) = 1 * log (2:ℝ) + 1 * log (19:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (2492401470568868127187/846477542400000000000:ℝ) ≤ 1 * log (19:ℝ) := mul_le_mul_of_nonneg_left hq19.1 (by norm_num)
  have b'1 : 1 * log (19:ℝ) ≤ 1 * (2492401471080235234627/846477542400000000000:ℝ) := mul_le_mul_of_nonneg_left hq19.2 (by norm_num)
  have rlo : (3079134992404220372947/846477542400000000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 1 * (2492401470568868127187/846477542400000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 1 * (2492401471080235234627/846477542400000000000:ℝ) ≤ (3079134993084882988867/846477542400000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 39 via factorization. -/
theorem log_bound_39 : log (39:ℝ) ∈ Set.Icc (211629825148029063431635097459517139/57766142791999657554739200000000000:ℝ) (211629825206465517823023930404881339/57766142791999657554739200000000000:ℝ) := by
  have hq3 := log_bound_3
  have hq13 := log_bound_13
  have st0 : log (39:ℝ) = 1 * log (3:ℝ) + log (13:ℝ) := by
    have : (39:ℝ) = (3:ℝ)^1 * (13:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (13:ℝ) = 1 * log (13:ℝ) := by
    have : (13:ℝ) = (13:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (39:ℝ) = 1 * log (3:ℝ) + 1 * log (13:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'0 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have b1 : 1 * (29633446162689782031753354979605239/11553228558399931510947840000000000:ℝ) ≤ 1 * log (13:ℝ) := mul_le_mul_of_nonneg_left hq13.1 (by norm_num)
  have b'1 : 1 * log (13:ℝ) ≤ 1 * (29633446172066427198351135266488511/11553228558399931510947840000000000:ℝ) := mul_le_mul_of_nonneg_left hq13.2 (by norm_num)
  have rlo : (211629825148029063431635097459517139/57766142791999657554739200000000000:ℝ) ≤ 1 * (109861228857/100000000000:ℝ) + 1 * (29633446162689782031753354979605239/11553228558399931510947840000000000:ℝ) := by norm_num
  have rhi : 1 * (109861228877/100000000000:ℝ) + 1 * (29633446172066427198351135266488511/11553228558399931510947840000000000:ℝ) ≤ (211629825206465517823023930404881339/57766142791999657554739200000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 40 via factorization. -/
theorem log_bound_40 : log (40:ℝ) ∈ Set.Icc (30570112920783813/8287100000000000:ℝ) (30570112927413493/8287100000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq5 := log_bound_5
  have st0 : log (40:ℝ) = 3 * log (2:ℝ) + log (5:ℝ) := by
    have : (40:ℝ) = (2:ℝ)^3 * (5:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (5:ℝ) = 1 * log (5:ℝ) := by
    have : (5:ℝ) = (5:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (40:ℝ) = 3 * log (2:ℝ) + 1 * log (5:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 3 * (574417999917129/828710000000000:ℝ) ≤ 3 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 3 * log (2:ℝ) ≤ 3 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (160943791233/100000000000:ℝ) ≤ 1 * log (5:ℝ) := mul_le_mul_of_nonneg_left hq5.1 (by norm_num)
  have b'1 : 1 * log (5:ℝ) ≤ 1 * (160943791253/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq5.2 (by norm_num)
  have rlo : (30570112920783813/8287100000000000:ℝ) ≤ 3 * (574417999917129/828710000000000:ℝ) + 1 * (160943791233/100000000000:ℝ) := by norm_num
  have rhi : 3 * (574418000082871/828710000000000:ℝ) + 1 * (160943791253/100000000000:ℝ) ≤ (30570112927413493/8287100000000000:ℝ) := by norm_num
  constructor <;> linarith

theorem log_bound_42_aux : log (42:ℝ) ∈ Set.Icc (2881022217014552312445782303/770807083460198400000000000:ℝ) (411574602541223453265586529/110115297637171200000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq3 := log_bound_3
  have hq7 := log_bound_7
  have st0 : log (42:ℝ) = 1 * log (2:ℝ) + log (21:ℝ) := by
    have : (42:ℝ) = (2:ℝ)^1 * (21:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (21:ℝ) = 1 * log (3:ℝ) + log (7:ℝ) := by
    have : (21:ℝ) = (3:ℝ)^1 * (7:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st2 : log (7:ℝ) = 1 * log (7:ℝ) := by
    have : (7:ℝ) = (7:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (42:ℝ) = 1 * log (2:ℝ) + 1 * log (3:ℝ) + 1 * log (7:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'1 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have b2 : 1 * (299984265286218148412309971/154161416692039680000000000:ℝ) ≤ 1 * log (7:ℝ) := mul_le_mul_of_nonneg_left hq7.1 (by norm_num)
  have b'2 : 1 * log (7:ℝ) ≤ 1 * (42854895054193707688308397/22023059527434240000000000:ℝ) := mul_le_mul_of_nonneg_left hq7.2 (by norm_num)
  have rlo : (2881022217014552312445782303/770807083460198400000000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 1 * (109861228857/100000000000:ℝ) + 1 * (299984265286218148412309971/154161416692039680000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 1 * (109861228877/100000000000:ℝ) + 1 * (42854895054193707688308397/22023059527434240000000000:ℝ) ≤ (411574602541223453265586529/110115297637171200000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 41: m0=42, series x'=1/42, n=6. -/
theorem log_bound_41 : log (41:ℝ) ∈ Set.Icc (479311538298505658399279169928048723/129070213195042069571174400000000000:ℝ) (68473076918465648555404123555692589/18438601885006009938739200000000000:ℝ) := by
  have hm0 := log_bound_42_aux
  have h := abs_log_sub_add_sum_range_le (x := (1/42:ℝ))
    (by norm_num) 6
  have hsum : (∑ i ∈ range 6, ((1/42:ℝ))^(i+1)/(i+1))
      = (3968166767/164670952320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have h1 : (1:ℝ) - (1/42:ℝ) = (41/42:ℝ) := by norm_num
  rw [h1] at h
  have h2 : log (41/42:ℝ) = log (41:ℝ) - log (42:ℝ) := by
    rw [log_div (by norm_num) (by norm_num)]
  rw [h2] at h
  rw [abs_le] at h
  rw [Set.mem_Icc] at hm0
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- log 42 via factorization. -/
theorem log_bound_42 : log (42:ℝ) ∈ Set.Icc (2881022217014552312445782303/770807083460198400000000000:ℝ) (411574602541223453265586529/110115297637171200000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq3 := log_bound_3
  have hq7 := log_bound_7
  have st0 : log (42:ℝ) = 1 * log (2:ℝ) + log (21:ℝ) := by
    have : (42:ℝ) = (2:ℝ)^1 * (21:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (21:ℝ) = 1 * log (3:ℝ) + log (7:ℝ) := by
    have : (21:ℝ) = (3:ℝ)^1 * (7:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st2 : log (7:ℝ) = 1 * log (7:ℝ) := by
    have : (7:ℝ) = (7:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (42:ℝ) = 1 * log (2:ℝ) + 1 * log (3:ℝ) + 1 * log (7:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'1 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have b2 : 1 * (299984265286218148412309971/154161416692039680000000000:ℝ) ≤ 1 * log (7:ℝ) := mul_le_mul_of_nonneg_left hq7.1 (by norm_num)
  have b'2 : 1 * log (7:ℝ) ≤ 1 * (42854895054193707688308397/22023059527434240000000000:ℝ) := mul_le_mul_of_nonneg_left hq7.2 (by norm_num)
  have rlo : (2881022217014552312445782303/770807083460198400000000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 1 * (109861228857/100000000000:ℝ) + 1 * (299984265286218148412309971/154161416692039680000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 1 * (109861228877/100000000000:ℝ) + 1 * (42854895054193707688308397/22023059527434240000000000:ℝ) ≤ (411574602541223453265586529/110115297637171200000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 43: m0=42, series x'=-1/42, n=6. -/
theorem log_bound_43 : log (43:ℝ) ∈ Set.Icc (485458900735452628972816449928048723/129070213195042069571174400000000000:ℝ) (69351271552315215780195163555692589/18438601885006009938739200000000000:ℝ) := by
  have hm0 := log_bound_42_aux
  have h := abs_log_sub_add_sum_range_le (x := (-1/42:ℝ))
    (by norm_num) 6
  have hsum : (∑ i ∈ range 6, ((-1/42:ℝ))^(i+1)/(i+1))
      = (-3874789417/164670952320:ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have h1 : (1:ℝ) - (-1/42:ℝ) = (43/42:ℝ) := by norm_num
  rw [h1] at h
  have h2 : log (43/42:ℝ) = log (43:ℝ) - log (42:ℝ) := by
    rw [log_div (by norm_num) (by norm_num)]
  rw [h2] at h
  rw [abs_le] at h
  rw [Set.mem_Icc] at hm0
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- log 44 via factorization. -/
theorem log_bound_44 : log (44:ℝ) ∈ Set.Icc (438026065646640181714086317/115751616086937600000000000:ℝ) (438026065762731698386961417/115751616086937600000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq11 := log_bound_11
  have st0 : log (44:ℝ) = 2 * log (2:ℝ) + log (11:ℝ) := by
    have : (44:ℝ) = (2:ℝ)^2 * (11:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (11:ℝ) = 1 * log (11:ℝ) := by
    have : (11:ℝ) = (11:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (44:ℝ) = 2 * log (2:ℝ) + 1 * log (11:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 2 * (574417999917129/828710000000000:ℝ) ≤ 2 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 2 * log (2:ℝ) ≤ 2 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (277560252998466344931473837/115751616086937600000000000:ℝ) ≤ 1 * log (11:ℝ) := mul_le_mul_of_nonneg_left hq11.1 (by norm_num)
  have b'1 : 1 * log (11:ℝ) ≤ 1 * (277560253068257215169573897/115751616086937600000000000:ℝ) := mul_le_mul_of_nonneg_left hq11.2 (by norm_num)
  have rlo : (438026065646640181714086317/115751616086937600000000000:ℝ) ≤ 2 * (574417999917129/828710000000000:ℝ) + 1 * (277560252998466344931473837/115751616086937600000000000:ℝ) := by norm_num
  have rhi : 2 * (574418000082871/828710000000000:ℝ) + 1 * (277560253068257215169573897/115751616086937600000000000:ℝ) ≤ (438026065762731698386961417/115751616086937600000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 45 via factorization. -/
theorem log_bound_45 : log (45:ℝ) ∈ Set.Icc (380666248947/100000000000:ℝ) (380666249007/100000000000:ℝ) := by
  have hq3 := log_bound_3
  have hq5 := log_bound_5
  have st0 : log (45:ℝ) = 2 * log (3:ℝ) + log (5:ℝ) := by
    have : (45:ℝ) = (3:ℝ)^2 * (5:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (5:ℝ) = 1 * log (5:ℝ) := by
    have : (5:ℝ) = (5:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (45:ℝ) = 2 * log (3:ℝ) + 1 * log (5:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 2 * (109861228857/100000000000:ℝ) ≤ 2 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'0 : 2 * log (3:ℝ) ≤ 2 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have b1 : 1 * (160943791233/100000000000:ℝ) ≤ 1 * log (5:ℝ) := mul_le_mul_of_nonneg_left hq5.1 (by norm_num)
  have b'1 : 1 * log (5:ℝ) ≤ 1 * (160943791253/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq5.2 (by norm_num)
  have rlo : (380666248947/100000000000:ℝ) ≤ 2 * (109861228857/100000000000:ℝ) + 1 * (160943791233/100000000000:ℝ) := by norm_num
  have rhi : 2 * (109861228877/100000000000:ℝ) + 1 * (160943791253/100000000000:ℝ) ≤ (380666249007/100000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 46 via factorization. -/
theorem log_bound_46 : log (46:ℝ) ∈ Set.Icc (5719945492160707133137013/1493988310886400000000000:ℝ) (953324248947170082141923/248998051814400000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq23 := log_bound_23
  have st0 : log (46:ℝ) = 1 * log (2:ℝ) + log (23:ℝ) := by
    have : (46:ℝ) = (2:ℝ)^1 * (23:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (23:ℝ) = 1 * log (23:ℝ) := by
    have : (23:ℝ) = (23:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (46:ℝ) = 1 * log (2:ℝ) + 1 * log (23:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (4684391706832985964225653/1493988310886400000000000:ℝ) ≤ 1 * log (23:ℝ) := mul_le_mul_of_nonneg_left hq23.1 (by norm_num)
  have b'1 : 1 * log (23:ℝ) ≤ 1 * (780731951342750276960483/248998051814400000000000:ℝ) := mul_le_mul_of_nonneg_left hq23.2 (by norm_num)
  have rlo : (5719945492160707133137013/1493988310886400000000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 1 * (4684391706832985964225653/1493988310886400000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 1 * (780731951342750276960483/248998051814400000000000:ℝ) ≤ (953324248947170082141923/248998051814400000000000:ℝ) := by norm_num
  constructor <;> linarith

theorem log_bound_48_aux : log (48:ℝ) ∈ Set.Icc (32081029893293607/8287100000000000:ℝ) (32081029901580707/8287100000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq3 := log_bound_3
  have st0 : log (48:ℝ) = 4 * log (2:ℝ) + log (3:ℝ) := by
    have : (48:ℝ) = (2:ℝ)^4 * (3:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (3:ℝ) = 1 * log (3:ℝ) := by
    have : (3:ℝ) = (3:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (48:ℝ) = 4 * log (2:ℝ) + 1 * log (3:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 4 * (574417999917129/828710000000000:ℝ) ≤ 4 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 4 * log (2:ℝ) ≤ 4 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'1 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have rlo : (32081029893293607/8287100000000000:ℝ) ≤ 4 * (574417999917129/828710000000000:ℝ) + 1 * (109861228857/100000000000:ℝ) := by norm_num
  have rhi : 4 * (574418000082871/828710000000000:ℝ) + 1 * (109861228877/100000000000:ℝ) ≤ (32081029901580707/8287100000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 47: m0=48, series x'=1/48, n=6. -/
theorem log_bound_47 : log (47:ℝ) ∈ Set.Icc (53733674342355989495134057/13956263475609600000000000:ℝ) (53733674356360810197306157/13956263475609600000000000:ℝ) := by
  have hm0 := log_bound_48_aux
  have h := abs_log_sub_add_sum_range_le (x := (1/48:ℝ))
    (by norm_num) 6
  have hsum : (∑ i ∈ range 6, ((1/48:ℝ))^(i+1)/(i+1))
      = (7724868773/366917713920:ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have h1 : (1:ℝ) - (1/48:ℝ) = (47/48:ℝ) := by norm_num
  rw [h1] at h
  have h2 : log (47/48:ℝ) = log (47:ℝ) - log (48:ℝ) := by
    rw [log_div (by norm_num) (by norm_num)]
  rw [h2] at h
  rw [abs_le] at h
  rw [Set.mem_Icc] at hm0
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- log 48 via factorization. -/
theorem log_bound_48 : log (48:ℝ) ∈ Set.Icc (32081029893293607/8287100000000000:ℝ) (32081029901580707/8287100000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq3 := log_bound_3
  have st0 : log (48:ℝ) = 4 * log (2:ℝ) + log (3:ℝ) := by
    have : (48:ℝ) = (2:ℝ)^4 * (3:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (3:ℝ) = 1 * log (3:ℝ) := by
    have : (3:ℝ) = (3:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (48:ℝ) = 4 * log (2:ℝ) + 1 * log (3:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 4 * (574417999917129/828710000000000:ℝ) ≤ 4 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 4 * log (2:ℝ) ≤ 4 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'1 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have rlo : (32081029893293607/8287100000000000:ℝ) ≤ 4 * (574417999917129/828710000000000:ℝ) + 1 * (109861228857/100000000000:ℝ) := by norm_num
  have rhi : 4 * (574418000082871/828710000000000:ℝ) + 1 * (109861228877/100000000000:ℝ) ≤ (32081029901580707/8287100000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 49 via factorization. -/
theorem log_bound_49 : log (49:ℝ) ∈ Set.Icc (299984265286218148412309971/77080708346019840000000000:ℝ) (42854895054193707688308397/11011529763717120000000000:ℝ) := by
  have hq7 := log_bound_7
  have st0 : log (49:ℝ) = 2 * log (7:ℝ) := by
    have : (49:ℝ) = (7:ℝ)^2 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (49:ℝ) = 2 * log (7:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 2 * (299984265286218148412309971/154161416692039680000000000:ℝ) ≤ 2 * log (7:ℝ) := mul_le_mul_of_nonneg_left hq7.1 (by norm_num)
  have b'0 : 2 * log (7:ℝ) ≤ 2 * (42854895054193707688308397/22023059527434240000000000:ℝ) := mul_le_mul_of_nonneg_left hq7.2 (by norm_num)
  have rlo : (299984265286218148412309971/77080708346019840000000000:ℝ) ≤ 2 * (299984265286218148412309971/154161416692039680000000000:ℝ) := by norm_num
  have rhi : 2 * (42854895054193707688308397/22023059527434240000000000:ℝ) ≤ (42854895054193707688308397/11011529763717120000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 50 via factorization. -/
theorem log_bound_50 : log (50:ℝ) ∈ Set.Icc (4052415730713897/1035887500000000:ℝ) (8104831462670859/2071775000000000:ℝ) := by
  have hq2 := log_bound_2
  have hq5 := log_bound_5
  have st0 : log (50:ℝ) = 1 * log (2:ℝ) + log (25:ℝ) := by
    have : (50:ℝ) = (2:ℝ)^1 * (25:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (25:ℝ) = 2 * log (5:ℝ) := by
    have : (25:ℝ) = (5:ℝ)^2 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (50:ℝ) = 1 * log (2:ℝ) + 2 * log (5:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (574417999917129/828710000000000:ℝ) ≤ 1 * log (2:ℝ) := mul_le_mul_of_nonneg_left hq2.1 (by norm_num)
  have b'0 : 1 * log (2:ℝ) ≤ 1 * (574418000082871/828710000000000:ℝ) := mul_le_mul_of_nonneg_left hq2.2 (by norm_num)
  have b1 : 2 * (160943791233/100000000000:ℝ) ≤ 2 * log (5:ℝ) := mul_le_mul_of_nonneg_left hq5.1 (by norm_num)
  have b'1 : 2 * log (5:ℝ) ≤ 2 * (160943791253/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq5.2 (by norm_num)
  have rlo : (4052415730713897/1035887500000000:ℝ) ≤ 1 * (574417999917129/828710000000000:ℝ) + 2 * (160943791233/100000000000:ℝ) := by norm_num
  have rhi : 1 * (574418000082871/828710000000000:ℝ) + 2 * (160943791253/100000000000:ℝ) ≤ (8104831462670859/2071775000000000:ℝ) := by norm_num
  constructor <;> linarith

/-- log 51 via factorization. -/
theorem log_bound_51 : log (51:ℝ) ∈ Set.Icc (41727644972248043346583511/10612791327573225000000000:ℝ) (1545468332624132466813133/393066345465675000000000:ℝ) := by
  have hq3 := log_bound_3
  have hq17 := log_bound_17
  have st0 : log (51:ℝ) = 1 * log (3:ℝ) + log (17:ℝ) := by
    have : (51:ℝ) = (3:ℝ)^1 * (17:ℝ) := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have st1 : log (17:ℝ) = 1 * log (17:ℝ) := by
    have : (17:ℝ) = (17:ℝ)^1 := by norm_num
    rw [this, log_pow]
    norm_num
  have hsum : log (51:ℝ) = 1 * log (3:ℝ) + 1 * log (17:ℝ) := by linarith
  rw [Set.mem_Icc, hsum]
  have b0 : 1 * (109861228857/100000000000:ℝ) ≤ 1 * log (3:ℝ) := mul_le_mul_of_nonneg_left hq3.1 (by norm_num)
  have b'0 : 1 * log (3:ℝ) ≤ 1 * (109861228877/100000000000:ℝ) := mul_le_mul_of_nonneg_left hq3.2 (by norm_num)
  have b1 : 1 * (120273208014987896340311891/42451165310292900000000000:ℝ) ≤ 1 * log (17:ℝ) := mul_le_mul_of_nonneg_left hq17.1 (by norm_num)
  have b'1 : 1 * log (17:ℝ) ≤ 1 * (4454563260774510974360653/1572265381862700000000000:ℝ) := mul_le_mul_of_nonneg_left hq17.2 (by norm_num)
  have rlo : (41727644972248043346583511/10612791327573225000000000:ℝ) ≤ 1 * (109861228857/100000000000:ℝ) + 1 * (120273208014987896340311891/42451165310292900000000000:ℝ) := by norm_num
  have rhi : 1 * (109861228877/100000000000:ℝ) + 1 * (4454563260774510974360653/1572265381862700000000000:ℝ) ≤ (1545468332624132466813133/393066345465675000000000:ℝ) := by norm_num
  constructor <;> linarith

end OnlineZetaArcCert
