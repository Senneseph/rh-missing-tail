import Mathlib
import RhAttack.OnlineZetaEta6

/-!
# OnlineZetaEtaUpperBand — Phase 1 increment 5e (part 1)

The BINOMIAL (collapsed-Euler) form of the eta engine's evaluator
`OnlineZetaEta6.etaEuler`, the structural key to a rigorous numerical
certification of `etaEuler s 50` on the disk circle's upper band.

## The identity

`OnlineZetaEta6.etaEuler s K = ∑_{k<K} 2^{-(k+1)} · deltaEta s k` with
`deltaEta s k = ∑_{j≤k} (-1)^j C(k,j) (j+1)^{-s}` is a double sum whose raw
terms reach `2^K`-scale alternating binomials — hopeless to certify
numerically at `K = 50`. Swapping the summation order collapses it:

    etaEuler s K = ∑_{j<K} (-1)^j · c_j(K) · (j+1)^{-s},
    c_j(K) = ∑_{k=j}^{K-1} C(k,j) · 2^{-(k+1)}  (`etaBinomCoeff j K`).

Every `c_j(K)` lies in `[0,1]` (a partial sum of the positive binomial
series `∑_{k≥j} C(k,j)·x^{k+1}` at `x = 1/2`, whose full value is `1`), and
each `c_j(K)` is an explicit dyadic rational. The collapsed form therefore
has O(1) coefficients: certification needs only ~4 digits of precision per
term instead of ~17, which is what makes the upper-band etaEuler lower bound
(increment 5e part 2) feasible inside Lean.

## What part 2 will add

A lower bound `‖etaEuler s 50‖ ≥ 1/100` on the box `0 < Re s ≤ 1`,
`1415/100 ≤ Im s ≤ 1417/100`, via: (i) the component decomposition
`cpow_neg_re`/`cpow_neg_im` below; (ii) eight σ-slices of the box on each of
which `Re (etaEuler s 50)` or `Im (etaEuler s 50)` is sign-definite with
magnitude ≥ 1/50 (numerically verified); (iii) per-term interval bounds for
`cos/sin (t · log (j+1))` from certified rational log bounds and Taylor
expansions after range reduction mod 2π. Combined with the proved Gamma lower
bound (`OnlineZetaGammaUpperBand.norm_Gamma_upper_band`, `41/10^15`) this
feeds `OnlineZetaEtaSeparation.zeta_nonzero_of_eta_separation_div` at `K = 50`:
`2^50 · (1/100) · 41/10^15 > 1/50 + e^{-1}` (exact rationals, 19% margin).

NO RH CLAIM: this module is an algebraic re-association of a finite sum plus
real/imaginary decomposition identities — no nonvanishing statement.
-/

open Complex Real Finset BigOperators

noncomputable section

namespace OnlineZetaEtaUpperBand

/-- The exact dyadic Euler coefficient `c_j(K) = ∑_{k=j}^{K-1} C(k,j)·2^{-(k+1)}`.

Each value lies in `[0,1]` and is a dyadic rational; in the binomial form of
`etaEuler s K` the term `(j+1)^{-s}` carries weight `(-1)^j · c_j(K)`. -/
def etaBinomCoeff (j K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico j K, (k.choose j : ℝ) * (1 / 2 : ℝ) ^ (k + 1)

/-- The binomial (collapsed-Euler) form of the eta engine's evaluator:
`etaEuler s K = ∑_{j<K} (-1)^j · c_j(K) · (j+1)^{-s}`, with the powers written
as `1/(j+1)^s` to match `OnlineZetaEta6.deltaEta` syntactically. -/
theorem etaEuler_eq_sum_binom (s : ℂ) (K : ℕ) :
    OnlineZetaEta6.etaEuler s K =
      ∑ j ∈ Finset.range K,
        (-1 : ℂ) ^ j * (etaBinomCoeff j K : ℂ) * (1 / ((((j + 1 : ℝ) : ℂ) ^ s))) := by
  simp only [OnlineZetaEta6.etaEuler, OnlineZetaEta6.deltaEta, etaBinomCoeff]
  -- push the damping factor `2^{-(k+1)}` into the inner sum
  simp only [Finset.mul_sum]
  -- swap the sums over `{(k,j) : j ≤ k < K}` (reindexed as `j < K`, `k ∈ Ico j K`)
  rw [Finset.sum_comm' (t' := Finset.range K) (s' := fun j => Finset.Ico j K)
    (h := by
      intro k j
      simp only [Finset.mem_range, Finset.mem_Ico]
      omega)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  calc
    ∑ k ∈ Finset.Ico j K, (1 / 2 : ℂ) ^ (k + 1) *
        ((-1 : ℂ) ^ j * (k.choose j : ℂ) * (1 / (((j + 1 : ℝ) : ℂ) ^ s)))
    _ = ∑ k ∈ Finset.Ico j K, (-1 : ℂ) ^ j * (1 / (((j + 1 : ℝ) : ℂ) ^ s)) *
          ((k.choose j : ℂ) * (1 / 2 : ℂ) ^ (k + 1)) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = (-1 : ℂ) ^ j * (1 / (((j + 1 : ℝ) : ℂ) ^ s)) *
          ∑ k ∈ Finset.Ico j K, (k.choose j : ℂ) * (1 / 2 : ℂ) ^ (k + 1) := by
          simp only [← Finset.mul_sum]
    _ = (-1 : ℂ) ^ j *
          (↑(∑ k ∈ Finset.Ico j K, (k.choose j : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) : ℂ) *
          (1 / (((j + 1 : ℝ) : ℂ) ^ s)) := by
          have hcast : (∑ k ∈ Finset.Ico j K, (k.choose j : ℂ) * (1 / 2 : ℂ) ^ (k + 1))
              = (↑(∑ k ∈ Finset.Ico j K, (k.choose j : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) : ℂ) := by
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            push_cast
            ring
          rw [hcast]
          simp only [mul_assoc, mul_comm, mul_left_comm]

/-- Real part of `((n:ℝ):ℂ)^(-s)` for `0 < n`:
`Re = exp(-Re s · log n) · cos (Im s · log n)`. -/
theorem cpow_neg_re (n : ℕ) (hn : 0 < n) (s : ℂ) :
    ((((n : ℝ) : ℂ) ^ (-s)).re
        = Real.exp (-s.re * Real.log n) * Real.cos (s.im * Real.log n)) := by
  have hne : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Nat.cast_nonneg _),
    Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im]
  have h1 : Real.log (n : ℝ) * -s.re - 0 * -s.im = -s.re * Real.log n := by ring
  have h2 : Real.log (n : ℝ) * -s.im + 0 * -s.re = -(s.im * Real.log n) := by ring
  rw [h1, h2, Real.cos_neg]

/-- Imaginary part of `((n:ℝ):ℂ)^(-s)` for `0 < n`:
`Im = -exp(-Re s · log n) · sin (Im s · log n)`. -/
theorem cpow_neg_im (n : ℕ) (hn : 0 < n) (s : ℂ) :
    ((((n : ℝ) : ℂ) ^ (-s)).im
        = -(Real.exp (-s.re * Real.log n) * Real.sin (s.im * Real.log n))) := by
  have hne : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Nat.cast_nonneg _),
    Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im]
  have h1 : Real.log (n : ℝ) * -s.re - 0 * -s.im = -s.re * Real.log n := by ring
  have h2 : Real.log (n : ℝ) * -s.im + 0 * -s.re = -(s.im * Real.log n) := by ring
  rw [h1, h2, Real.sin_neg]
  ring

end OnlineZetaEtaUpperBand
end
