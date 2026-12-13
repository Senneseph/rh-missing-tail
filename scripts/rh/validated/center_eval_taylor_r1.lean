import Mathlib
open Real
noncomputable section
set_option linter.style.longLine false

-- j=3: ĉ = 2219/113, q=13, m=3, r=1, t = -177/226
-- re = 11035857515298317930553624151/15572645792615997138160844800
-- im = -27314018779303535897622906546807/38713597440443368885467860172800
-- rem = 16861453932656051557881237/139988368344643221889851782384844800

-- STEP 2: Taylor bound |cos t − re| ≤ rem  (clean .trans, norm_num reads exp_bound RHS)
example : |cos ((-177/226 : ℝ)) - 11035857515298317930553624151/15572645792615997138160844800|
    ≤ 16861453932656051557881237/139988368344643221889851782384844800 := by
  have hbridge : cos ((-177/226 : ℝ)) = (Complex.exp (((-177/226 : ℝ) : ℂ) * Complex.I)).re := by
    rw [Complex.exp_re]
    have hre : (((-177/226 : ℝ) : ℂ) * Complex.I).re = 0 := by simp
    have him : (((-177/226 : ℝ) : ℂ) * Complex.I).im = (-177/226 : ℝ) := by simp
    rw [hre, him, Real.exp_zero, one_mul]
  have hsum : (∑ m ∈ Finset.range 12, (((-177/226 : ℝ) : ℂ) * Complex.I) ^ m / m.factorial).re
      = 11035857515298317930553624151/15572645792615997138160844800 := by
    norm_num [Finset.sum_range_succ, Complex.ext_iff, pow_succ]
  have hnorm : ‖(((-177/226 : ℝ) : ℂ) * Complex.I)‖ = (177/226 : ℝ) := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
  rw [hbridge, ← hsum, ← Complex.sub_re]
  have hb := Complex.exp_bound (x := (((-177/226 : ℝ) : ℂ) * Complex.I)) (n := 12)
    (by rw [hnorm]; norm_num) (by norm_num)
  rw [hnorm] at hb
  exact (Complex.abs_re_le_norm _).trans (hb.trans (by norm_num))

-- STEP 2b: sin analog
example : |sin ((-177/226 : ℝ)) - (-27314018779303535897622906546807/38713597440443368885467860172800)|
    ≤ 16861453932656051557881237/139988368344643221889851782384844800 := by
  have hbridge : sin ((-177/226 : ℝ)) = (Complex.exp (((-177/226 : ℝ) : ℂ) * Complex.I)).im := by
    rw [Complex.exp_im]
    have hre : (((-177/226 : ℝ) : ℂ) * Complex.I).re = 0 := by simp
    have him : (((-177/226 : ℝ) : ℂ) * Complex.I).im = (-177/226 : ℝ) := by simp
    rw [hre, him, Real.exp_zero, one_mul]
  have hsum : (∑ m ∈ Finset.range 12, (((-177/226 : ℝ) : ℂ) * Complex.I) ^ m / m.factorial).im
      = -27314018779303535897622906546807/38713597440443368885467860172800 := by
    norm_num [Finset.sum_range_succ, Complex.ext_iff, pow_succ]
  have hnorm : ‖(((-177/226 : ℝ) : ℂ) * Complex.I)‖ = (177/226 : ℝ) := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
  rw [hbridge, ← hsum, ← Complex.sub_im]
  have hb := Complex.exp_bound (x := (((-177/226 : ℝ) : ℂ) * Complex.I)) (n := 12)
    (by rw [hnorm]; norm_num) (by norm_num)
  rw [hnorm] at hb
  exact (Complex.abs_im_le_norm _).trans (hb.trans (by norm_num))

-- STEP 3: π/2 reduction (q=13, m=3, r=1) — Int cast for the 2π multiplier
example : cos ((-177/226 : ℝ) + 13*(π/2)) = -sin ((-177/226 : ℝ)) := by
  have hq : ((-177/226:ℝ) + 13*(π/2)) = (((-177/226:ℝ) + π/2) + (3:ℤ)*(2*π)) := by push_cast; ring
  rw [hq, cos_add_int_mul_two_pi, cos_add_pi_div_two]

example : sin ((-177/226 : ℝ) + 13*(π/2)) = cos ((-177/226 : ℝ)) := by
  have hq : ((-177/226:ℝ) + 13*(π/2)) = (((-177/226:ℝ) + π/2) + (3:ℤ)*(2*π)) := by push_cast; ring
  rw [hq, sin_add_int_mul_two_pi, sin_add_pi_div_two]