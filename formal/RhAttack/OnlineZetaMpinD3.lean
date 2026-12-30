import RhAttack.OnlineZetaMpinD
import RhAttack.OnlineZetaMpinD2
import RhAttack.OnlineZetaAnnulusBound
import RhAttack.OnlineZetaJ3H
import RhAttack.OnlineZetaDiskGeom

open Complex OnlineZetaDiskGeom OnlineZetaJ3H OnlineZetaAnnulusBound

namespace OnlineZetaMpinD3

/-- Outer margin: `R * Real.exp (2 * alphaStrip) ≤ 71 / 5`, via
`Real.exp_bound_div_one_sub_of_interval` at `2 * alphaStrip`. -/
lemma R_exp_two_alphaStrip_le_71_div_5 :
    R * Real.exp (2 * alphaStrip) ≤ (71 : ℝ) / 5 := by
  have h2a0 : (0 : ℝ) ≤ 2 * alphaStrip := by norm_num [alphaStrip]
  have h2a1 : 2 * alphaStrip < 1 := by norm_num [alphaStrip]
  have h1 : Real.exp (2 * alphaStrip) ≤ 1 / (1 - 2 * alphaStrip) :=
    Real.exp_bound_div_one_sub_of_interval h2a0 h2a1
  have h2 : R * Real.exp (2 * alphaStrip) ≤ R * (1 / (1 - 2 * alphaStrip)) :=
    mul_le_mul_of_nonneg_left h1 R_pos.le
  have h3 : (1 / (1 - 2 * alphaStrip) : ℝ) = 125 / 124 := by norm_num [alphaStrip]
  have h4 : R * (125 / 124 : ℝ) ≤ (71 / 10 : ℝ) * (125 / 124 : ℝ) :=
    mul_le_mul_of_nonneg_right (OnlineZetaDiskGeom.R_lt_71).le (by norm_num)
  have h5 : (71 / 10 : ℝ) * (125 / 124 : ℝ) ≤ (71 : ℝ) / 5 := by norm_num
  rw [h3] at h2
  linarith

/-- Inner margin: `R - 6 / 100 ≤ R * Real.exp (-(2 * alphaStrip))`, via
`Real.one_sub_le_exp_neg` at `2 * alphaStrip` and `alphaStrip_lo`. -/
lemma R_sub_6_div_100_le_R_exp_neg_two_alphaStrip :
    R - 6 / 100 ≤ R * Real.exp (-(2 * alphaStrip)) := by
  have h1 : (1 - 2 * alphaStrip : ℝ) ≤ Real.exp (-(2 * alphaStrip)) :=
    Real.one_sub_le_exp_neg (2 * alphaStrip)
  have h2 : R * (1 - 2 * alphaStrip : ℝ) ≤ R * Real.exp (-(2 * alphaStrip)) :=
    mul_le_mul_of_nonneg_left h1 R_pos.le
  have h3 : R * (1 - 2 * alphaStrip : ℝ) = R - 2 * (R * alphaStrip) := by ring
  have h4 : R * alphaStrip ≤ 3 / 100 := OnlineZetaJ3H.alphaStrip_lo
  rw [h3] at h2
  linarith

/-- **Sphere-image lower radius bound.**  For `z ∈ sphere t alphaStrip` with
`|t.im| < alphaStrip`, `R - 6 / 100 ≤ ‖circleZ z - C‖` (the mirror of
`OnlineZetaMpinD2.circleZ_norm_sub_C_le`). -/
lemma circleZ_norm_sub_C_ge_of_mem_sphere {t z : ℂ} (ht : |t.im| < alphaStrip)
    (hz : z ∈ Metric.sphere t alphaStrip) :
    R - 6 / 100 ≤ ‖circleZ z - C‖ := by
  have hz' : ‖z - t‖ = alphaStrip := by
    rw [Metric.mem_sphere, Complex.dist_eq] at hz
    exact hz
  have hshift : ‖circleZ z - C‖ = R * Real.exp (-z.im) := by
    have h : circleZ z - C = (R : ℂ) * exp (I * z) := by simp [circleZ]
    rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos R_pos,
      Complex.norm_exp]
    simp
  rw [hshift]
  have him : -(2 * alphaStrip) ≤ -z.im := by
    have h2 : |(z - t).im| ≤ ‖z - t‖ := Complex.abs_im_le_norm _
    rw [hz'] at h2
    have himsub : (z - t).im = z.im - t.im := by simp
    rw [himsub] at h2
    have h3 := abs_le.mp h2
    have h4 := abs_lt.mp ht
    linarith
  calc R - 6 / 100 ≤ R * Real.exp (-(2 * alphaStrip)) :=
        R_sub_6_div_100_le_R_exp_neg_two_alphaStrip
    _ ≤ R * Real.exp (-z.im) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him) R_pos.le

/-- **Sphere-image upper radius bound for `circleZ`.**  For `z ∈ sphere t alphaStrip`
with `|t.im| < alphaStrip`, `‖circleZ z - C‖ ≤ 71 / 5` (via the `R·exp(2α)` bound). -/
lemma circleZ_norm_sub_C_le_71_div_5 {t z : ℂ} (ht : |t.im| < alphaStrip)
    (hz : z ∈ Metric.sphere t alphaStrip) :
    ‖circleZ z - C‖ ≤ (71 : ℝ) / 5 :=
  le_trans (OnlineZetaMpinD2.circleZ_norm_sub_C_le ht hz) R_exp_two_alphaStrip_le_71_div_5

/-- **Sphere-image annulus membership for `circleZ`.** -/
lemma circleZ_mem_annulus_low {t z : ℂ} (ht : |t.im| < alphaStrip)
    (hz : z ∈ Metric.sphere t alphaStrip) :
    R - 6 / 100 ≤ ‖circleZ z - C‖ ∧ ‖circleZ z - C‖ ≤ (71 : ℝ) / 5 :=
  ⟨circleZ_norm_sub_C_ge_of_mem_sphere ht hz, circleZ_norm_sub_C_le_71_div_5 ht hz⟩

/-- **`circleW` norm identity.**  `‖ffun (circleW z)‖ = ‖ffun (circleZ (starRingEnd ℂ z))‖`,
via `circleW_eq_starRingEnd_circleZ` and `ffun_conj`. -/
lemma norm_ffun_circleW_eq_norm_ffun_circleZ_star (z : ℂ) :
    ‖OnlineZetaPoleRemoved.ffun (circleW z)‖
      = ‖OnlineZetaPoleRemoved.ffun (circleZ (starRingEnd ℂ z))‖ := by
  rw [circleW_eq_starRingEnd_circleZ, OnlineZetaJ3H.ffun_conj]
  rw [starRingEnd_eq_conj, Complex.norm_conj]

/-- **Sphere-image annulus membership for `circleZ (starRingEnd ℂ z)`.**  Conjugation
preserves sphere membership (`‖conj z - conj t‖ = ‖z - t‖`), so the `circleZ`
bounds transfer to `circleZ (starRingEnd ℂ z)`. -/
lemma circleZ_star_mem_annulus_low {t z : ℂ} (ht : |t.im| < alphaStrip)
    (hz : z ∈ Metric.sphere t alphaStrip) :
    R - 6 / 100 ≤ ‖circleZ (starRingEnd ℂ z) - C‖
      ∧ ‖circleZ (starRingEnd ℂ z) - C‖ ≤ (71 : ℝ) / 5 := by
  have hct : |(starRingEnd ℂ t).im| < alphaStrip := by
    have h1 : (starRingEnd ℂ t).im = -(t.im) := by
      rw [starRingEnd_eq_conj, Complex.conj_im]
    rw [h1, abs_neg]; exact ht
  have hdist : ‖starRingEnd ℂ z - starRingEnd ℂ t‖ = alphaStrip := by
    rw [← map_sub, starRingEnd_eq_conj, ← starRingEnd_eq_conj (z - t), Complex.norm_conj]
    rw [Metric.mem_sphere, Complex.dist_eq] at hz
    exact hz
  have hzt : starRingEnd ℂ z ∈ Metric.sphere (starRingEnd ℂ t) alphaStrip := by
    rw [Metric.mem_sphere, Complex.dist_eq]
    exact hdist
  exact circleZ_mem_annulus_low hct hzt

/-- **`hfun` bound on the strip sphere.**  For `z ∈ sphere t alphaStrip` with
`|t.im| < alphaStrip`, `‖ffun (circleZ z)‖ ≤ ffunAnnulusM_142` and
`‖ffun (circleW z)‖ ≤ ffunAnnulusM_142`. -/
lemma norm_ffun_le_ffunAnnulusM_142_of_mem_sphere {t z : ℂ} (ht : |t.im| < alphaStrip)
    (hz : z ∈ Metric.sphere t alphaStrip) :
    ‖OnlineZetaPoleRemoved.ffun (circleZ z)‖ ≤ ffunAnnulusM_142 ∧
    ‖OnlineZetaPoleRemoved.ffun (circleW z)‖ ≤ ffunAnnulusM_142 := by
  constructor
  · exact norm_ffun_le_on_annulus_low (circleZ_mem_annulus_low ht hz).1
      (circleZ_mem_annulus_low ht hz).2
  · rw [norm_ffun_circleW_eq_norm_ffun_circleZ_star]
    exact norm_ffun_le_on_annulus_low (circleZ_star_mem_annulus_low ht hz).1
      (circleZ_star_mem_annulus_low ht hz).2

/-- **D-pinning, instantiated.**  For every `t` with `|t.im| < alphaStrip`,
`‖deriv hfun t‖ ≤ ffunAnnulusM_142² / alphaStrip`. -/
lemma deriv_hfun_norm_le_instantiated {t : ℂ} (ht : |t.im| < alphaStrip) :
    ‖deriv hfun t‖ ≤ ffunAnnulusM_142 * ffunAnnulusM_142 / alphaStrip := by
  apply OnlineZetaMpinD.deriv_hfun_norm_le_of_ffun_bdd (B := ffunAnnulusM_142) _ _ _ ht
  · exact fun t ht z hz => norm_ffun_le_ffunAnnulusM_142_of_mem_sphere ht hz
  · intro t _
    have hdiff : Differentiable ℂ hfun :=
      fun x => (hfun_analyticAt x).differentiableAt
    exact hdiff.diffContOnCl
  · norm_num [alphaStrip]

end OnlineZetaMpinD3
