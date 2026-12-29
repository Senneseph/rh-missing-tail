/- D16d-numeric-10: sphere-image annulus bound.
   On the strip sphere `z ∈ sphere t alphaStrip`, `circleZ z` lies in the
   enlarged annulus `‖circleZ z − C‖ ≤ R + R·alphaStrip` (since
   `‖exp(I·z)‖ ≤ exp(alphaStrip)` and `‖circleZ z − C‖ = R·‖exp(I·z)‖`). -/
import RhAttack.OnlineZetaJ3H

open Complex OnlineZetaDiskGeom OnlineZetaJ3H

namespace OnlineZetaMpinD2

/-- **Sphere-image radius bound.**  For `z ∈ sphere t alphaStrip` with
`|t.im| < alphaStrip`, `‖circleZ z − C‖ ≤ R * Real.exp (2 * alphaStrip)`. -/
lemma circleZ_norm_sub_C_le {t z : ℂ} (ht : |t.im| < alphaStrip)
    (hz : z ∈ Metric.sphere t alphaStrip) :
    ‖circleZ z - C‖ ≤ R * Real.exp (2 * alphaStrip) := by
  have hz' : ‖z - t‖ = alphaStrip := by
    rw [Metric.mem_sphere, Complex.dist_eq] at hz
    exact hz
  have hshift : ‖circleZ z - C‖ = R * ‖exp (I * z)‖ := by
    rw [circleZ]
    have h1 : C + (R : ℂ) * exp (I * z) - C = (R : ℂ) * exp (I * z) := by ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg R_pos.le]
  rw [hshift]
  have hnorm : ‖exp (I * z)‖ = Real.exp (I * z).re := by
    rw [Complex.norm_exp]
  have hre : (I * z).re = -z.im := by simp
  rw [hnorm, hre]
  have him : -z.im ≤ 2 * alphaStrip := by
    have h2 : |(z - t).im| ≤ ‖z - t‖ := Complex.abs_im_le_norm _
    rw [hz'] at h2
    have himsub : (z - t).im = z.im - t.im := by simp
    rw [himsub] at h2
    have h3 := abs_le.mp h2
    have h4 := abs_lt.mp ht
    linarith
  calc R * Real.exp (-z.im) ≤ R * Real.exp (2 * alphaStrip) := by
        apply mul_le_mul_of_nonneg_left _ R_pos.le
        exact Real.exp_le_exp.mpr him

/-- **Sphere-image radius bound for `circleW`.**  For `z ∈ sphere t alphaStrip`
with `|t.im| < alphaStrip`, `‖circleW z − starRingEnd ℂ C‖ ≤ R * Real.exp (2 * alphaStrip)`. -/
lemma circleW_norm_sub_starC_le {t z : ℂ} (ht : |t.im| < alphaStrip)
    (hz : z ∈ Metric.sphere t alphaStrip) :
    ‖circleW z - starRingEnd ℂ C‖ ≤ R * Real.exp (2 * alphaStrip) := by
  have hz' : ‖z - t‖ = alphaStrip := by
    rw [Metric.mem_sphere, Complex.dist_eq] at hz
    exact hz
  have hshift : ‖circleW z - starRingEnd ℂ C‖ = R * ‖exp (-I * z)‖ := by
    rw [circleW]
    have h1 : starRingEnd ℂ C + (R : ℂ) * exp (-I * z) - starRingEnd ℂ C
        = (R : ℂ) * exp (-I * z) := by ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg R_pos.le]
  rw [hshift]
  have hnorm : ‖exp (-I * z)‖ = Real.exp (-I * z).re := by
    rw [Complex.norm_exp]
  have hre : (-I * z).re = z.im := by simp
  rw [hnorm, hre]
  have him : z.im ≤ 2 * alphaStrip := by
    have h2 : |(z - t).im| ≤ ‖z - t‖ := Complex.abs_im_le_norm _
    rw [hz'] at h2
    have himsub : (z - t).im = z.im - t.im := by simp
    rw [himsub] at h2
    have h3 := abs_le.mp h2
    have h4 := abs_lt.mp ht
    linarith
  calc R * Real.exp z.im ≤ R * Real.exp (2 * alphaStrip) := by
        apply mul_le_mul_of_nonneg_left _ R_pos.le
        exact Real.exp_le_exp.mpr him

end OnlineZetaMpinD2
