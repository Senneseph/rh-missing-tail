/- D16d-numeric-2: quantitative `‖ζ s‖ ≥ 1/2000` on the sphere high band
   `T0 ≤ Im s`, via the K=50 eta engine + `norm_etaEuler_arc`, plus the
   `ffun` conversion.  Second piece of the m-pinning.  NO RH CLAIM. -/
import RhAttack.OnlineZetaArcMain
import RhAttack.OnlineZetaEta6
import RhAttack.OnlineZetaGammaUpperBand
import RhAttack.OnlineZetaAnnulusBound
import RhAttack.OnlineZetaPoleRemoved
import RhAttack.OnlineZetaDiskGeom

open Complex OnlineZetaDiskGeom

namespace OnlineZetaMpinHighBand

/-- **High-band ζ lower bound.**  For `s ∈ sphere C R`, `0 < Re s ≤ 1` and
`T0 ≤ Im s`, `‖ζ s‖ ≥ 1/2000`. -/
lemma norm_zeta_ge_high_band {s : ℂ} (hs : s ∈ Metric.sphere C R)
    (hσ : 0 < s.re) (hσ1 : s.re ≤ 1) (him : T0 ≤ s.im) :
    ‖riemannZeta s‖ ≥ 1 / 2000 := by
  have hE : ‖OnlineZetaEta6.etaEuler s 50‖ ≥ 1 / 100 :=
    OnlineZetaArcMain.norm_etaEuler_arc s hs hσ hσ1 him
  have hden : 1 - (2 : ℂ) ^ (1 - s) ≠ 0 :=
    OnlineZetaArcMain.one_sub_two_cpow_ne_zero hs him
  have hEb := OnlineZetaEta6.etaEuler_engine_bound s hσ hσ1 50 hden
  have hbnd : ‖OnlineZetaEta6.etaEuler s 50 / (1 - (2 : ℂ) ^ (1 - s))‖
      ≥ ‖OnlineZetaEta6.etaEuler s 50‖ / ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
    rw [Complex.norm_div]
  have htri : ‖OnlineZetaEta6.etaEuler s 50 / (1 - (2 : ℂ) ^ (1 - s))‖
      ≤ ‖riemannZeta s‖
        + ‖riemannZeta s - OnlineZetaEta6.etaEuler s 50 / (1 - (2 : ℂ) ^ (1 - s))‖ := by
    have hcb : riemannZeta s
        - (riemannZeta s - OnlineZetaEta6.etaEuler s 50 / (1 - (2 : ℂ) ^ (1 - s)))
        = OnlineZetaEta6.etaEuler s 50 / (1 - (2 : ℂ) ^ (1 - s)) := by ring
    have h := norm_sub_le (riemannZeta s)
      (riemannZeta s - OnlineZetaEta6.etaEuler s 50 / (1 - (2 : ℂ) ^ (1 - s)))
    rw [hcb] at h
    exact h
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
  have herrD : (1 / 2 : ℝ) ^ 50 * (1 / (s.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
        / ‖Complex.Gamma s‖ ≤ 17 / 2000 := by
    have hG : ‖Complex.Gamma s‖ > 41 / 10 ^ 15 := by
      have hT : T0 = (1414 : ℝ) / 100 := by norm_num [T0]
      have him' : (1414 : ℝ) / 100 ≤ s.im := by rw [← hT]; exact him
      have h2 := OnlineZetaArcMain.im_le_709_50 hs him
      exact OnlineZetaGammaUpperBand.norm_Gamma_upper_band hσ hσ1 him' h2
    have h1 : 1 / (s.re + ((50 : ℕ) : ℝ)) < 1 / 50 := by
      have h50 : ((50 : ℕ) : ℝ) = (50 : ℝ) := by norm_num
      rw [h50]
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    have hexp : Real.exp (-1) < (0.3678794412 : ℝ) := Real.exp_neg_one_lt_d9
    have hnum : (1 / 2 : ℝ) ^ 50 * (1 / (s.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
        < (1 / 2 : ℝ) ^ 50 * ((1 : ℝ) / 50 + 0.3678794412) :=
      mul_lt_mul_of_pos_left (add_lt_add h1 hexp) (by positivity)
    have hden2 : (1 / 2 : ℝ) ^ 50 * ((1 : ℝ) / 50 + 0.3678794412) / (41 / 10 ^ 15 : ℝ)
        ≤ 17 / 2000 := by norm_num
    calc (1 / 2 : ℝ) ^ 50 * (1 / (s.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
          / ‖Complex.Gamma s‖
        ≤ (1 / 2 : ℝ) ^ 50 * ((1 : ℝ) / 50 + 0.3678794412) / ‖Complex.Gamma s‖ := by
          apply div_le_div_of_nonneg_right (le_of_lt hnum) (le_trans (norm_nonneg _) (by linarith))
      _ ≤ (1 / 2 : ℝ) ^ 50 * ((1 : ℝ) / 50 + 0.3678794412) / (41 / 10 ^ 15 : ℝ) := by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_lt hG)
      _ ≤ 17 / 2000 := hden2
  have hzeta : ‖riemannZeta s‖ ≥ ‖OnlineZetaEta6.etaEuler s 50‖ / ‖1 - (2 : ℂ) ^ (1 - s)‖
      - (1 / 2 : ℝ) ^ 50 * (1 / (s.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
        / (‖Complex.Gamma s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖) := by
    linarith [hEb, hbnd, htri]
  have hDpos : 0 < ‖1 - (2 : ℂ) ^ (1 - s)‖ := norm_pos_iff.mpr hden
  have hprod : ‖riemannZeta s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖ ≥ 3 / 2000 := by
    have h1 : ‖riemannZeta s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖
        ≥ ‖OnlineZetaEta6.etaEuler s 50‖
          - (1 / 2 : ℝ) ^ 50 * (1 / (s.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
            / ‖Complex.Gamma s‖ := by
      have h2 := mul_le_mul_of_nonneg_right hzeta (le_of_lt hDpos)
      have hcast : (1 / 2 : ℝ) ^ 50 * (1 / (s.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
            / (‖Complex.Gamma s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖) * ‖1 - (2 : ℂ) ^ (1 - s)‖
          = (1 / 2 : ℝ) ^ 50 * (1 / (s.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
            / ‖Complex.Gamma s‖ := by
        field_simp
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hDpos), hcast] at h2
      exact h2
    linarith [h1, hE, herrD]
  calc (1 : ℝ) / 2000 = (3 / 2000 : ℝ) / 3 := by norm_num
    _ ≤ ‖riemannZeta s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖ / 3 := by linarith [hprod]
    _ ≤ ‖riemannZeta s‖ := by
        rw [mul_div_assoc]
        have h : ‖1 - (2 : ℂ) ^ (1 - s)‖ / 3 ≤ 1 := by linarith [hDhi]
        calc ‖riemannZeta s‖ * (‖1 - (2 : ℂ) ^ (1 - s)‖ / 3)
            ≤ ‖riemannZeta s‖ * 1 := by
              apply mul_le_mul_of_nonneg_left h (norm_nonneg _)
          _ = ‖riemannZeta s‖ := mul_one _

/-- **High-band `ffun` lower bound.**  For `s ∈ sphere C R`, `0 < Re s ≤ 1`,
`T0 ≤ Im s` and `s ≠ 1`, `‖ffun s‖ ≥ (1/2000) * ‖s - 1‖`. -/
lemma norm_ffun_ge_high_band {s : ℂ} (hs : s ∈ Metric.sphere C R)
    (hσ : 0 < s.re) (hσ1 : s.re ≤ 1) (him : T0 ≤ s.im) (h1 : s ≠ 1) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≥ (1 / 2000) * ‖s - 1‖ := by
  rw [OnlineZetaPoleRemoved.ffun_eq_off_one h1, norm_mul]
  have hz := norm_zeta_ge_high_band hs hσ hσ1 him
  calc (1 : ℝ) / 2000 * ‖s - 1‖ ≤ ‖riemannZeta s‖ * ‖s - 1‖ :=
        mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ = ‖s - 1‖ * ‖riemannZeta s‖ := by ring

end OnlineZetaMpinHighBand
