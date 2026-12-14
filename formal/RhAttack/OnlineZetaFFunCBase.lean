/- NO RH CLAIM. Phase N1 increment J2 (sub-increment 1): a crude lower bound on
   the Gamma factor at the disk centre C0 = 1/2 + (707/100) i.

   Route: Euler's reflection formula `Gamma z * Gamma (1 - z) = π / sin (π z)`
   (Mathlib `Complex.Gamma_mul_Gamma_one_sub`).  Since `C0.re = 1/2` we have
   `1 - C0 = conj C0`, hence `Gamma C0 * conj (Gamma C0) = ‖Gamma C0‖^2`, and
   `sin (π C0) = cosh (7.07 π)` via `Complex.sin_add_mul_I`.  Therefore
   `‖Gamma C0‖^2 = π / Real.cosh (7.07 π)`.  The crude bound
   `Real.cosh (7.07 π) ≤ (3^24 + 1)/2` (from `exp 1 < 3` and `7.07 π < 24`)
   gives `‖Gamma C0‖ ≥ 1/10^6`.  J2 in fact only needs `> ~10^{-11}`.

   No generator: every numeric bound is an exact rational replayed by
   norm_num/nlinarith/positivity.  NO RH CLAIM.
-/
import Mathlib

open Complex Real
open scoped ComplexConjugate

namespace OnlineZetaFFunCBase

/-- The disk centre as a bare complex number (matches `OnlineZetaDiskGeom.C`). -/
noncomputable def C0 : ℂ := ((1 / 2 : ℝ) : ℂ) + ((707 / 100 : ℝ) : ℂ) * I

@[simp] lemma C0_re : C0.re = 1 / 2 := by simp [C0]
@[simp] lemma C0_im : C0.im = 707 / 100 := by simp [C0]

/-- Because `C0.re = 1/2`, `1 - C0 = conj C0`. -/
lemma one_sub_C0 : (1 : ℂ) - C0 = conj C0 := by
  apply Complex.ext
  · rw [Complex.sub_re, Complex.one_re, Complex.conj_re, C0_re]
    norm_num
  · rw [Complex.sub_im, Complex.one_im, Complex.conj_im, C0_im]
    norm_num

/-- `sin (π * C0) = ↑(Real.cosh (707/100 * π))`. -/
lemma sin_pi_C0 :
    sin ((Real.pi : ℂ) * C0) = ((Real.cosh (707 / 100 * Real.pi) : ℝ) : ℂ) := by
  have h1 : (Real.pi : ℂ) * C0
      = (↑(Real.pi / 2) : ℂ) + (↑(707 / 100 * Real.pi) : ℂ) * I := by
    rw [C0]; push_cast; ring
  rw [h1, sin_add_mul_I]
  have hs : sin (↑(Real.pi / 2) : ℂ) = 1 := by
    rw [(Complex.ofReal_sin _).symm, Real.sin_pi_div_two, Complex.ofReal_one]
  have hc : cos (↑(Real.pi / 2) : ℂ) = 0 := by
    rw [(Complex.ofReal_cos _).symm, Real.cos_pi_div_two, Complex.ofReal_zero]
  rw [hs, hc]
  simp only [one_mul, zero_mul, add_zero]
  exact (Complex.ofReal_cosh _).symm

/-- Reflection at `C0`: `‖Gamma C0‖^2 = π / Real.cosh (707/100 * π)`. -/
lemma normSq_Gamma_C0 :
    (‖Gamma C0‖ ^ 2 : ℝ) = Real.pi / Real.cosh (707 / 100 * Real.pi) := by
  have hfe := Gamma_mul_Gamma_one_sub C0
  rw [one_sub_C0, Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hfe
  rw [sin_pi_C0] at hfe
  rw [show (π : ℂ) / ((Real.cosh (707 / 100 * Real.pi) : ℝ) : ℂ)
      = ((Real.pi / Real.cosh (707 / 100 * Real.pi) : ℝ) : ℂ) by
        rw [Complex.ofReal_div]] at hfe
  exact Complex.ofReal_inj.mp hfe

/-- Crude bound `Real.cosh (7.07 π) ≤ (3^24 + 1)/2`. -/
lemma cosh_bound : Real.cosh (707 / 100 * Real.pi) ≤ ((3 : ℝ)^24 + 1) / 2 := by
  rw [Real.cosh_eq]
  have h1 : Real.exp (707 / 100 * Real.pi) < Real.exp 24 := by
    rw [Real.exp_lt_exp]; nlinarith [Real.pi_lt_d20]
  have h2 : Real.exp 24 = Real.exp 1 ^ 24 := by
    have h := Real.exp_nat_mul (1 : ℝ) 24
    rw [mul_one] at h; exact h
  have h3 : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h4 : Real.exp 1 ^ 24 < (3 : ℝ)^24 :=
    pow_lt_pow_left₀ h3 (Real.exp_pos 1).le (by norm_num)
  have h5 : Real.exp (-(707 / 100 * Real.pi)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  linarith

/-- The crude J2 bound `‖Gamma C0‖ ≥ 1/10^6`. -/
lemma norm_Gamma_C0 : ‖Gamma C0‖ ≥ 1 / 1000000 := by
  have hnn : (0 : ℝ) ≤ ‖Gamma C0‖ := norm_nonneg _
  have key : (1 / 1000000 : ℝ)^2 ≤ Real.pi / Real.cosh (707 / 100 * Real.pi) := by
    rw [le_div_iff₀ (Real.cosh_pos _)]
    have hmul : (1 / 1000000 : ℝ)^2 * Real.cosh (707 / 100 * Real.pi)
        ≤ (1 / 1000000 : ℝ)^2 * (((3 : ℝ)^24 + 1) / 2) :=
      mul_le_mul_of_nonneg_left cosh_bound (by positivity)
    have hrat : (1 / 1000000 : ℝ)^2 * (((3 : ℝ)^24 + 1) / 2)
        = (141214768241 : ℝ) / 10^12 := by
      have h324 : (3 : ℝ)^24 = 282429536481 := by norm_num
      rw [h324]; norm_num
    linarith [Real.pi_gt_d20]
  have hsq : (‖Gamma C0‖)^2 ≥ (1 / 1000000 : ℝ)^2 := by
    rw [normSq_Gamma_C0]; exact key
  calc ‖Gamma C0‖ = Real.sqrt (‖Gamma C0‖ ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≥ Real.sqrt ((1 / 1000000 : ℝ)^2) := Real.sqrt_le_sqrt hsq
    _ = 1 / 1000000 := Real.sqrt_sq (by norm_num)


/-- `Complex.log (2 : ℂ) = ↑(Real.log 2)` since 2 is a positive real. -/
lemma log_two_C : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
  norm_cast

/-- `‖(2 : ℂ) ^ (1 - C0)‖ = Real.exp (Real.log 2 / 2)`. -/
lemma norm_cpow_one_sub_C0 : ‖(2 : ℂ) ^ (1 - C0)‖ = Real.exp (Real.log 2 / 2) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), Complex.norm_exp]
  congr 1
  rw [log_two_C, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.one_re, C0_re, Complex.sub_im, Complex.one_im, C0_im]
  ring

/-- The engine bound's nonvanishing hypothesis at the centre: `1 - 2^(1 - C0) ≠ 0`. -/
lemma hden : (1 : ℂ) - (2 : ℂ) ^ (1 - C0) ≠ 0 := by
  intro h
  have h1 : (2 : ℂ) ^ (1 - C0) = 1 := by
    linear_combination -h
  have hn : ‖(2 : ℂ) ^ (1 - C0)‖ = ‖(1 : ℂ)‖ := by rw [h1]
  rw [norm_cpow_one_sub_C0, norm_one] at hn
  have hpos : (0 : ℝ) < Real.log 2 / 2 :=
    div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hgt : Real.exp (Real.log 2 / 2) > 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hpos
  linarith

end OnlineZetaFFunCBase
