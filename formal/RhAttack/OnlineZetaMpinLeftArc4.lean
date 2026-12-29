/- D16d-numeric-7: `‖cos(π(1−s)/2)‖ ≥ 1/2` on the far-left thin band
   `Re s ≤ -4/5`, `|Im s| ≤ 3/100`, via `cos(x+iy) = cos x·cosh y − i·sin x·sinh y`
   and `cos(π(1−σ)/2) ≤ −1/2` for `σ ∈ [−1, −4/5]`. -/
import RhAttack.OnlineZetaPoleRemoved
import RhAttack.OnlineZetaMpinLeftArc3

open Complex

namespace OnlineZetaMpinLeftArc4

/-- **Cos lower bound on the far-left thin band.**  For `-1 ≤ Re s ≤ -4/5`
and `|Im s| ≤ 3/100`, `‖cos(π(1−s)/2)‖ ≥ 1/2`. -/
lemma norm_cos_one_sub_ge {s : ℂ} (hlo : -(1 : ℝ) ≤ s.re) (hσ : s.re ≤ -(4 : ℝ) / 5)
    (_ht : |s.im| ≤ 3 / 100) :
    (1 : ℝ) / 2 ≤ ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ := by
  have hre : ((Real.pi : ℂ) * (1 - s) / 2).re = Real.pi * (1 - s.re) / 2 := by simp
  have him : ((Real.pi : ℂ) * (1 - s) / 2).im = -Real.pi * s.im / 2 := by simp
  have hreal : (Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)).re
      = Real.cos (Real.pi * (1 - s.re) / 2) * Real.cosh (-Real.pi * s.im / 2) := by
    rw [Complex.cos_eq]
    simp only [hre, him, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.cosh_ofReal_re, Complex.cosh_ofReal_im,
      Complex.sinh_ofReal_re, Complex.sinh_ofReal_im]
    ring
  have hcos1 : Real.cos (Real.pi * (1 - s.re) / 2) ≤ -(1 : ℝ) / 2 := by
    have hangle1 : (9 : ℝ) * Real.pi / 10 ≤ Real.pi * (1 - s.re) / 2 := by
      have h3 : (1 : ℝ) - s.re ≥ 9 / 5 := by linarith
      have h4 : Real.pi * (9 / 5 : ℝ) ≤ Real.pi * (1 - s.re) :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt Real.pi_pos)
      linarith
    have hangle2 : Real.pi * (1 - s.re) / 2 ≤ Real.pi := by
      have h3 : (1 : ℝ) - s.re ≤ 2 := by linarith
      have h4 : Real.pi * (1 - s.re) ≤ Real.pi * 2 :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt Real.pi_pos)
      linarith
    have hcos3 : Real.cos (Real.pi * (1 - s.re) / 2) ≤ Real.cos ((9 : ℝ) * Real.pi / 10) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hangle1
    have hnum : Real.cos ((9 : ℝ) * Real.pi / 10) ≤ -(1 : ℝ) / 2 := by
      have h1 : (9 : ℝ) * Real.pi / 10 = Real.pi - Real.pi / 10 := by ring
      rw [h1, Real.cos_pi_sub]
      have h2 : Real.pi / 10 ≤ Real.pi / 6 := by
        have h3 : (0 : ℝ) < Real.pi := Real.pi_pos
        linarith
      have h3 : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi / 10) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) h2
      rw [Real.cos_pi_div_six] at h3
      have h4 : Real.sqrt 3 / 2 ≥ (1 : ℝ) / 2 := by
        have h5 : (1 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
        linarith
      linarith
    linarith
  have hcosh : (1 : ℝ) ≤ Real.cosh (-Real.pi * s.im / 2) := Real.one_le_cosh _
  have hnorm : (1 : ℝ) / 2 ≤ |Real.cos (Real.pi * (1 - s.re) / 2)
      * Real.cosh (-Real.pi * s.im / 2)| := by
    have h1 : Real.cos (Real.pi * (1 - s.re) / 2) * Real.cosh (-Real.pi * s.im / 2)
        ≤ -(1 : ℝ) / 2 * 1 := by
      have hcosh0 : (0 : ℝ) ≤ Real.cosh (-Real.pi * s.im / 2) := by
        linarith [Real.one_le_cosh (-Real.pi * s.im / 2)]
      exact mul_le_mul_of_nonpos_of_nonneg hcos1 hcosh (by norm_num) hcosh0
    rw [abs_of_nonpos (by linarith [h1])]
    linarith
  calc (1 : ℝ) / 2 ≤ |Real.cos (Real.pi * (1 - s.re) / 2)
        * Real.cosh (-Real.pi * s.im / 2)| := hnorm
    _ ≤ ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ := by
        rw [← hreal]
        exact Complex.abs_re_le_norm _

/-- **Far-left-arc ζ bound (cos pinned).**  For `-1 ≤ Re s ≤ -4/5`,
`|Im s| ≤ 3/100`, `1−s` not a nonneg integer, `s ≠ 0`, and `‖Γ(1−s)‖ ≥ 1`,
`‖ζ s‖ ≥ (2·(2π)^{s.re−1}·(18101/170000)) / 2`. -/
lemma norm_zeta_ge_left_arc_far_cos {s : ℂ}
    (hs : ∀ n : ℕ, (1 : ℂ) - s ≠ -n) (hs0 : s ≠ 0)
    (hlo : -(1 : ℝ) ≤ s.re) (hσ : s.re ≤ -(4 : ℝ) / 5)
    (ht : |s.im| ≤ 3 / 100)
    (hG : (1 : ℝ) ≤ ‖Complex.Gamma (1 - s)‖) :
    ‖riemannZeta s‖ ≥
      (2 * (2 * Real.pi) ^ (s.re - 1) * ((18101 : ℝ) / 170000)) / 2 := by
  have hcos := norm_cos_one_sub_ge hlo hσ ht
  have hzlo : ((18101 : ℝ) / 170000) ≤ ‖riemannZeta (1 - s)‖ :=
    OnlineZetaNonvanishing.zeta_norm_lower_re95 (s := 1 - s) (by simp; linarith)
  have hs1 : (1 : ℂ) - s ≠ 1 := by
    intro h
    apply hs0
    linear_combination -h
  have hFE := riemannZeta_one_sub hs hs1
  have hrw : (1 : ℂ) - (1 - s) = s := by ring
  rw [hrw] at hFE
  have hnormFE : ‖riemannZeta s‖
      = 2 * ‖((2 * (Real.pi : ℂ)) ^ (-(1 - s)))‖ * ‖Complex.Gamma (1 - s)‖
        * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖ := by
    rw [hFE]
    simp only [norm_mul, norm_ofNat]
  have hpow : ‖((2 * (Real.pi : ℂ)) ^ (-(1 - s)))‖ = (2 * Real.pi) ^ (s.re - 1) := by
    have hb : ((2 * (Real.pi : ℂ))) = (((2 * Real.pi : ℝ)) : ℂ) := by
      rw [Complex.ofReal_mul]; norm_num
    rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    congr 1
    simp
  rw [hpow] at hnormFE
  have hprod : (2 * Real.pi) ^ (s.re - 1) * (1 : ℝ) * (1 / 2 : ℝ) * ((18101 : ℝ) / 170000)
      ≤ (2 * Real.pi) ^ (s.re - 1) * ‖Complex.Gamma (1 - s)‖
        * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖ := by
    have h1 : (1 : ℝ) * (1 / 2 : ℝ) * ((18101 : ℝ) / 170000)
        ≤ ‖Complex.Gamma (1 - s)‖
          * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖ := by
      calc (1 : ℝ) * (1 / 2 : ℝ) * ((18101 : ℝ) / 170000)
          = ((1 / 2 : ℝ)) * ((18101 : ℝ) / 170000) := by ring
        _ ≤ ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖ := by
            exact mul_le_mul hcos hzlo (by norm_num) (norm_nonneg _)
        _ ≤ ‖Complex.Gamma (1 - s)‖
            * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖ := by
            have h2 : ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖
                ≤ ‖Complex.Gamma (1 - s)‖
                  * (‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖) := by
              have h3 : (1 : ℝ) ≤ ‖Complex.Gamma (1 - s)‖ := hG
              calc ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖
                  = 1 * (‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖) := by
                    ring
                _ ≤ ‖Complex.Gamma (1 - s)‖
                    * (‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖) :=
                    mul_le_mul_of_nonneg_right h3 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            calc ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖
                ≤ ‖Complex.Gamma (1 - s)‖
                  * (‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖) := h2
              _ = ‖Complex.Gamma (1 - s)‖
                  * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖ := by
                  rw [mul_assoc]
    calc (2 * Real.pi) ^ (s.re - 1) * (1 : ℝ) * (1 / 2 : ℝ) * ((18101 : ℝ) / 170000)
        = (2 * Real.pi) ^ (s.re - 1) * ((1 : ℝ) * (1 / 2 : ℝ) * ((18101 : ℝ) / 170000)) := by ring
      _ ≤ (2 * Real.pi) ^ (s.re - 1) * (‖Complex.Gamma (1 - s)‖
            * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * Real.pi) ^ (s.re - 1) * ‖Complex.Gamma (1 - s)‖
            * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖ := by ring
  rw [hnormFE]
  have h3 : (2 : ℝ) * (2 * Real.pi) ^ (s.re - 1) * ‖Complex.Gamma (1 - s)‖
        * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖
      = 2 * ((2 * Real.pi) ^ (s.re - 1) * ‖Complex.Gamma (1 - s)‖
        * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖) := by ring
  rw [h3]
  calc (2 * (2 * Real.pi) ^ (s.re - 1) * ((18101 : ℝ) / 170000)) / 2
      = 2 * ((2 * Real.pi) ^ (s.re - 1) * (1 : ℝ) * (1 / 2 : ℝ) * ((18101 : ℝ) / 170000)) := by ring
    _ ≤ 2 * ((2 * Real.pi) ^ (s.re - 1) * ‖Complex.Gamma (1 - s)‖
        * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)

end OnlineZetaMpinLeftArc4
