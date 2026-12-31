import RhAttack.OnlineZetaMpinThinBand
import RhAttack.OnlineZetaGammaWide
import RhAttack.OnlineZetaAnnulusBound
import RhAttack.OnlineZetaPoleRemoved

open Complex

namespace OnlineZetaMpinThinBand3

/-- **Widened thin-band ζ lower bound.**  `OnlineZetaMpinThinBand.norm_zeta_ge_thin_band`
with the `Im` threshold widened from `3/100` to `6/100` (via
`OnlineZetaGammaWide.norm_Gamma_lower_band_wide`). -/
lemma norm_zeta_ge_thin_band_wide {s : ℂ} (hs : 0 < s.re)
    (hσ : s.re ≤ (93 : ℝ) / 100) (ht : |s.im| ≤ 6 / 100) :
    ‖riemannZeta s‖ ≥ 1 / 1000 := by
  have hden : 1 - (2 : ℂ) ^ (1 - s) ≠ 0 := by
    have h := OnlineZetaAnnulusBound.norm_one_sub_two_cpow_ge hσ
    intro h0
    rw [h0] at h
    norm_num at h
  have hG : (2 : ℝ) / 5 < ‖Complex.Gamma s‖ :=
    OnlineZetaGammaWide.norm_Gamma_lower_band_wide hs (by linarith) ht
  have hDlo : (6 : ℝ) / 125 ≤ ‖1 - (2 : ℂ) ^ (1 - s)‖ :=
    OnlineZetaAnnulusBound.norm_one_sub_two_cpow_ge hσ
  have hDhi : ‖1 - (2 : ℂ) ^ (1 - s)‖ ≤ 3 := by
    have h1 : ‖1 - (2 : ℂ) ^ (1 - s)‖ ≤ 1 + ‖(2 : ℂ) ^ (1 - s)‖ := by
      have h := norm_sub_le (1 : ℂ) ((2 : ℂ) ^ (1 - s))
      rwa [norm_one] at h
    have h2 : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
      have hb : (2 : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; ring
      rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      simp
    rw [h2] at h1
    have h3 : (2 : ℝ) ^ (1 - s.re) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : 1 - s.re ≤ 1)
      rwa [show (2 : ℝ) ^ (1 : ℝ) = 2 by norm_num] at h
    linarith
  have h := OnlineZetaMpinThinBand.norm_zeta_ge_engine_factored hs (by linarith) hden
  have hbracket : ((1 / 4 : ℝ)
        - (1 / 8 : ℝ) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖)
      ≥ (1 : ℝ) / 40 := by
    have he1 : Real.exp (-1) ≤ 37 / 100 := by
      have h2 : Real.exp (-1) = 1 / Real.exp 1 := by
        rw [Real.exp_neg, one_div]
      rw [h2]
      have h3 : (27182818283 : ℝ) / 10 ^ 10 < Real.exp 1 := by
        have h := Real.exp_one_gt_d9
        norm_num at h ⊢
        linarith
      rw [div_le_iff₀ (Real.exp_pos 1)]
      norm_num at h3 ⊢
      linarith
    have hterm : (1 / 8 : ℝ) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖
        ≤ (1 / 8 : ℝ) * (1 / 3 + 37 / 100) / (2 / 5) := by
      have h1 : 1 / (s.re + (3 : ℝ)) ≤ 1 / 3 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have h2 : 0 ≤ (1 / 8 : ℝ) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) := by positivity
      gcongr
    norm_num at hterm ⊢
    linarith [hterm]
  calc (1 : ℝ) / 1000 ≤ (1 / 40) / 3 := by norm_num
    _ ≤ ((1 / 4 : ℝ)
          - (1 / 8 : ℝ) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖)
          / ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
        have hDpos : 0 < ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
          linarith [norm_nonneg (1 - (2 : ℂ) ^ (1 - s)), hDlo]
        gcongr
    _ ≤ ‖riemannZeta s‖ := h

/-- **Widened thin-band absolute m-pinning.**  For `0 < Re s ≤ 93/100` and
`|Im s| ≤ 6/100`, `‖ffun s‖ ≥ 7/100000` (as in `OnlineZetaMpinThinBand2`,
with the widened ζ bound). -/
lemma norm_ffun_ge_thin_band_wide_abs {s : ℂ} (hs : 0 < s.re)
    (hσ : s.re ≤ (93 : ℝ) / 100) (ht : |s.im| ≤ 6 / 100) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≥ (7 : ℝ) / 100000 := by
  have h1 : s ≠ 1 := by
    intro h
    rw [h] at hσ
    norm_num at hσ
  have hsub : (7 : ℝ) / 100 ≤ ‖s - 1‖ := by
    have hre : (s - 1).re = s.re - 1 := by simp
    have hle : |(s - 1).re| ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
    rw [hre] at hle
    rw [abs_of_nonpos (by linarith : (s.re - 1 : ℝ) ≤ 0)] at hle
    linarith
  have hz := norm_zeta_ge_thin_band_wide hs hσ ht
  have hffun : ‖OnlineZetaPoleRemoved.ffun s‖
      = ‖s - 1‖ * ‖riemannZeta s‖ := by
    rw [OnlineZetaPoleRemoved.ffun_eq_off_one h1, norm_mul]
  rw [hffun]
  calc (7 : ℝ) / 100000 = (1 / 1000) * (7 / 100) := by norm_num
    _ ≤ ‖riemannZeta s‖ * (7 / 100) := mul_le_mul_of_nonneg_right hz (by norm_num)
    _ ≤ ‖riemannZeta s‖ * ‖s - 1‖ := mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
    _ = ‖s - 1‖ * ‖riemannZeta s‖ := by ring

end OnlineZetaMpinThinBand3
