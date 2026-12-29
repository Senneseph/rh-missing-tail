/- D16d-numeric-1: quantitative `‖ζ s‖ ≥ 1/1000` on the thin band
   `0 < Re s ≤ 93/100, |Im s| ≤ 3/100`, plus the `ffun` conversion.

   The m-pinning chain (concrete replacement for the opaque compactness
   constant in `norm_ffun_bounded_below_on_annulus`): `m ≤ ‖ffun s‖` on the
   annulus via three regions — left arc (FE), middle (K=3 engine, this
   module), right arc (Re s ≥ 9/5).  Here: the thin band, where the
   engine error stays below the main term after factoring
   `1/‖1 − 2^{1−s}‖` out.  No `sorry`, no `admit`, no new axioms.
   NO RH CLAIM. -/
import RhAttack.OnlineZetaEta6
import RhAttack.OnlineZetaBandNonzero
import RhAttack.OnlineZetaGammaLower
import RhAttack.OnlineZetaAnnulusBound
import RhAttack.OnlineZetaPoleRemoved

open Complex

namespace OnlineZetaMpinThinBand

/-- Quantitative engine bound with `1/‖1 − 2^{1−s}‖` factored out of both
terms, so the K=3 error stays below the main term. -/
lemma norm_zeta_ge_engine_factored {s : ℂ} (hs : 0 < s.re) (hσ : s.re ≤ 1)
    (hden : 1 - (2 : ℂ) ^ (1 - s) ≠ 0) :
    ‖riemannZeta s‖ ≥
      ((1 / 4 : ℝ)
        - (1 / 8 : ℝ) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖)
        / ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
  have hE := OnlineZetaEta6.etaEuler_engine_bound s hs hσ 3 hden
  have hpow : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
  rw [hpow] at hE
  rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num] at hE
  have hEta : ‖OnlineZetaEta6.etaEuler s 3‖ ≥ 1 / 4 :=
    OnlineZetaBandNonzero.etaEuler_three_norm_ge s hs.le
  have hbnd : ‖OnlineZetaEta6.etaEuler s 3 / (1 - (2 : ℂ) ^ (1 - s))‖
      ≥ (1 / 4 : ℝ) / ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
    rw [Complex.norm_div]
    exact div_le_div_of_nonneg_right hEta (norm_nonneg _)
  have htri : ‖OnlineZetaEta6.etaEuler s 3 / (1 - (2 : ℂ) ^ (1 - s))‖
      ≤ ‖riemannZeta s‖
        + ‖riemannZeta s - OnlineZetaEta6.etaEuler s 3 / (1 - (2 : ℂ) ^ (1 - s))‖ := by
    have hcb : riemannZeta s
        - (riemannZeta s - OnlineZetaEta6.etaEuler s 3 / (1 - (2 : ℂ) ^ (1 - s)))
        = OnlineZetaEta6.etaEuler s 3 / (1 - (2 : ℂ) ^ (1 - s)) := by ring
    have h := norm_sub_le (riemannZeta s)
      (riemannZeta s - OnlineZetaEta6.etaEuler s 3 / (1 - (2 : ℂ) ^ (1 - s)))
    rw [hcb] at h
    exact h
  have hcast : (1 / 8 : ℝ) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1))
        / (‖Complex.Gamma s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖)
      = ((1 / 8 : ℝ) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖)
        / ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
    rw [div_mul_eq_div_div, div_div]
  rw [hcast] at hE
  have hfrac : (1 / 4 : ℝ) / ‖1 - (2 : ℂ) ^ (1 - s)‖
        - ((1 / 8 : ℝ) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖)
          / ‖1 - (2 : ℂ) ^ (1 - s)‖
      = ((1 / 4 : ℝ)
          - (1 / 8 : ℝ) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) / ‖Complex.Gamma s‖)
          / ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
    rw [sub_div]
  linarith [hE, hbnd, htri, hfrac]

/-- **Thin-band ζ lower bound.**  For `0 < Re s ≤ 93/100` and `|Im s| ≤ 3/100`,
`‖ζ s‖ ≥ 1/1000`. -/
lemma norm_zeta_ge_thin_band {s : ℂ} (hs : 0 < s.re) (hσ : s.re ≤ (93 : ℝ) / 100)
    (ht : |s.im| ≤ 3 / 100) : ‖riemannZeta s‖ ≥ 1 / 1000 := by
  have hden : 1 - (2 : ℂ) ^ (1 - s) ≠ 0 := by
    have h := OnlineZetaAnnulusBound.norm_one_sub_two_cpow_ge hσ
    intro h0
    rw [h0] at h
    norm_num at h
  have hG : (2 : ℝ) / 5 < ‖Complex.Gamma s‖ :=
    OnlineZetaGammaLower.norm_Gamma_lower_band hs (by linarith) ht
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
  have h := norm_zeta_ge_engine_factored hs (by linarith) hden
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

/-- **Thin-band `ffun` lower bound.**  For `0 < Re s ≤ 93/100`, `|Im s| ≤ 3/100`
and `s ≠ 1`, `‖ffun s‖ ≥ (1/1000) * ‖s - 1‖`. -/
lemma norm_ffun_ge_thin_band {s : ℂ} (hs : 0 < s.re) (hσ : s.re ≤ (93 : ℝ) / 100)
    (ht : |s.im| ≤ 3 / 100) (h1 : s ≠ 1) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≥ (1 / 1000) * ‖s - 1‖ := by
  rw [OnlineZetaPoleRemoved.ffun_eq_off_one h1, norm_mul]
  have hz := norm_zeta_ge_thin_band hs hσ ht
  have hnorm : 0 ≤ ‖s - 1‖ := norm_nonneg _
  calc (1 : ℝ) / 1000 * ‖s - 1‖ ≤ ‖riemannZeta s‖ * ‖s - 1‖ :=
        mul_le_mul_of_nonneg_right hz hnorm
    _ = ‖s - 1‖ * ‖riemannZeta s‖ := by ring

end OnlineZetaMpinThinBand
