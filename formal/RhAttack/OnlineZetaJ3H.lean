/-
OnlineZetaJ3H — D14: the J3 analytic-continuation `h` machinery.

Part of the J3 quadrature pipeline (docs/ONLINE-FORMALIZATION-SCOPE.md,
"J3 instantiation plan").  The quadrature integrand is `g(t) = log‖ffun(z(t))‖`
on the real circle `z(t) = C + R·e^{it}`; its analytic continuation is
`h(t) = ffun(z(t))·ffun(w(t))`, where the reflected circle `w` satisfies
`w(t) = conj(z(t))` on the real axis.  This module establishes the
algebraic foundation of `h`:

  * `ffun_conj`       — conjugate symmetry `ffun (s̄) = conj (ffun s)`;
  * `circleZ`, `circleW`, `hfun` — circle, reflection, and `h`;
  * `circleZ_periodic`, `circleW_periodic`, `hfun_periodic` — 2π-periodicity;
  * `circleW_eq_conj_circleZ`, `hfun_eq_norm_sq` — on the real axis
    `w = conj z` and `h = ‖ffun‖²`.

Analyticity (entireness) and zero-freeness on the strip `|Im t| < α` are the
remaining D14 steps.  No `sorry`, no new axioms.
-/
import RhAttack.OnlineZetaPoleRemoved
import RhAttack.OnlineZetaDiskGeom

open Complex OnlineZetaPoleRemoved OnlineZetaDiskGeom
open scoped ComplexConjugate

namespace OnlineZetaJ3H

/-- Conjugate symmetry of `ffun`: `ffun (s̄) = conj (ffun s)`.  Off `s = 1` use
`ffun s = (s-1)·ζ s` and `riemannZeta_conj`; at `s = 1` use `ffun 1 = 1`. -/
lemma ffun_conj (s : ℂ) : ffun (starRingEnd ℂ s) = starRingEnd ℂ (ffun s) := by
  by_cases hs : s = 1
  · subst hs; simp [ffun_one]
  · have hs' : starRingEnd ℂ s ≠ 1 := by
      intro h
      apply hs
      have := congrArg (starRingEnd ℂ) h
      simpa using this
    rw [ffun_eq_off_one hs', ffun_eq_off_one hs, map_mul, map_sub, map_one,
      _root_.riemannZeta_conj]

/-- The circle parametrization `z(t) = C + R·e^{it}`. -/
noncomputable def circleZ (t : ℂ) : ℂ := C + (R : ℂ) * exp (I * t)

/-- The reflected circle `w(t) = C̄ + R·e^{-it}`; on the real axis `w t = conj (z t)`. -/
noncomputable def circleW (t : ℂ) : ℂ := starRingEnd ℂ C + (R : ℂ) * exp (-I * t)

/-- The J3 analytic continuation `h(t) = ffun(z(t))·ffun(w(t))`. -/
noncomputable def hfun (t : ℂ) : ℂ := ffun (circleZ t) * ffun (circleW t)

lemma circleZ_periodic (t : ℂ) : circleZ (t + (2 * Real.pi : ℂ)) = circleZ t := by
  simp only [circleZ]
  have hexp : exp (I * (t + (2 * Real.pi : ℂ))) = exp (I * t) := by
    rw [show (I : ℂ) * (t + (2 * Real.pi : ℂ)) = I * t + (2 * Real.pi : ℂ) * I by ring]
    rw [exp_add]
    have hone : exp ((2 * Real.pi : ℂ) * I) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨1, ?_⟩
      push_cast
      ring
    rw [hone, mul_one]
  rw [hexp]

lemma circleW_periodic (t : ℂ) : circleW (t + (2 * Real.pi : ℂ)) = circleW t := by
  simp only [circleW]
  have hexp : exp (-I * (t + (2 * Real.pi : ℂ))) = exp (-I * t) := by
    rw [show (-I : ℂ) * (t + (2 * Real.pi : ℂ)) = -I * t + (2 * Real.pi : ℂ) * (-I) by ring]
    rw [exp_add]
    have hone : exp ((2 * Real.pi : ℂ) * (-I)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨-1, ?_⟩
      push_cast
      ring
    rw [hone, mul_one]
  rw [hexp]

lemma hfun_periodic (t : ℂ) : hfun (t + (2 * Real.pi : ℂ)) = hfun t := by
  simp only [hfun, circleZ_periodic, circleW_periodic]

/-- `starRingEnd ℂ` is complex conjugation. -/
lemma starRingEnd_eq_conj (x : ℂ) : starRingEnd ℂ x = conj x := by
  rw [starRingEnd_apply, Complex.star_def]

lemma starRingEnd_ofReal (r : ℝ) : starRingEnd ℂ (r : ℂ) = (r : ℂ) := by
  rw [starRingEnd_eq_conj, Complex.conj_ofReal]

lemma starRingEnd_I : starRingEnd ℂ I = -I := by
  rw [starRingEnd_eq_conj, Complex.conj_I]

lemma starRingEnd_exp (z : ℂ) : starRingEnd ℂ (exp z) = exp (starRingEnd ℂ z) := by
  have h1 : starRingEnd ℂ (exp z) = conj (exp z) := starRingEnd_eq_conj _
  have h2 : exp (starRingEnd ℂ z) = exp (conj z) := by rw [starRingEnd_eq_conj]
  rw [h1, h2]
  exact (Complex.exp_conj z).symm

/-- On the real axis the reflected circle is the conjugate of the original. -/
lemma circleW_eq_conj_circleZ (t : ℝ) : circleW (t : ℂ) = starRingEnd ℂ (circleZ (t : ℂ)) := by
  simp only [circleW, circleZ]
  rw [map_add, map_mul, starRingEnd_ofReal, starRingEnd_exp, map_mul, starRingEnd_I,
    starRingEnd_ofReal]

/-- The real-axis identity: `h(t) = ‖ffun(z(t))‖²` for real `t`. -/
lemma hfun_eq_norm_sq (t : ℝ) : hfun (t : ℂ) = (‖ffun (circleZ (t : ℂ))‖ ^ 2 : ℂ) := by
  simp only [hfun]
  rw [circleW_eq_conj_circleZ, ffun_conj, starRingEnd_eq_conj, Complex.mul_conj']

end OnlineZetaJ3H
