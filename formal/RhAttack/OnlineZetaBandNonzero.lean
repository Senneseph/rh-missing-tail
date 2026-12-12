import Mathlib
import RhAttack.OnlineZetaEta6
import RhAttack.OnlineZetaGammaLower

/-
OnlineZetaBandNonzero.lean — increment 5b: ζ is nonzero on the lower band
{0 < Re s ≤ 1, |Im s| ≤ 3/100} via the Euler-transformed eta engine
(`OnlineZetaEta6.etaEuler_engine_bound`) at K = 3 together with the Gamma lower
bound (`OnlineZetaGammaLower.norm_Gamma_lower_band`).

Why K = 3 (and not K = 1): the K-term separation needs
`‖etaEuler s K‖ > 2^{-K} (1/(Re s + K) + e^{-1}) / ‖Γ s‖`.
At K = 1 this requires `‖Γ s‖ > 1/(σ+1) + e^{-1} ∈ (0.87, 1.37)`, which the
proved Gamma bound (2/5) does not supply. At K = 3 the explicit value
`etaEuler s 3 = 7/8 - (1/2)/(2^s) + (1/8)/(3^s)` gives `‖etaEuler s 3‖ ≥ 1/4`
(reverse triangle, `|2^{-s}| = 2^{-σ} ≤ 1`, `|3^{-s}| ≤ 1`), and the separation
only needs `‖Γ s‖ > (1/2)(1/3 + e^{-1}) = 0.3506 < 2/5`, using `e > 15/7`.

Main theorem:
  `zeta_nonzero_band : 0 < s.re → s.re ≤ 1 → |s.im| ≤ 3/100 →
     1 - (2:ℂ)^(1-s) ≠ 0 → riemannZeta s ≠ 0`

The denominator hypothesis excludes s = 1 (the only zero of `1 - 2^{1-s}` with
`|Im s| ≤ 3/100`); on the disk circle this holds automatically.

No RH claim: a pure analytic nonvanishing estimate on a compact band.
-/

open Set Real Complex Filter MeasureTheory Topology

noncomputable section

namespace OnlineZetaBandNonzero

open OnlineZetaEta6 OnlineZetaGammaLower

/-! ### 1. The explicit K = 3 Euler partial sum -/

lemma etaEuler_three (s : ℂ) :
    etaEuler s 3 = 7 / 8 - (1 / 2) / (2 : ℂ) ^ s + (1 / 8) / (3 : ℂ) ^ s := by
  simp [etaEuler, deltaEta, Finset.sum_range_succ]
  ring

/-! ### 2. The lower bound `‖etaEuler s 3‖ ≥ 1/4` -/

/-- Reverse triangle inequality for subtraction, derived from `norm_add_le`. -/
lemma norm_sub_ge (a b : ℂ) : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := by
  have h := norm_add_le (a - b) b
  have hab : (a - b) + b = a := by ring
  rw [hab] at h
  linarith

/-- Triangle inequality for subtraction, derived from `norm_add_le`. -/
lemma norm_sub_le' (a b : ℂ) : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := by
  have h := norm_add_le a (-b)
  have hab : a + -b = a - b := by ring
  rw [hab, norm_neg] at h
  exact h

lemma norm_two_cpow (s : ℂ) : ‖(2 : ℂ) ^ s‖ = (2 : ℝ) ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num) s

lemma norm_three_cpow (s : ℂ) : ‖(3 : ℂ) ^ s‖ = (3 : ℝ) ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num) s

lemma etaEuler_three_norm_ge (s : ℂ) (hs : 0 ≤ s.re) : ‖etaEuler s 3‖ ≥ 1 / 4 := by
  have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ s.re := Real.one_le_rpow (by norm_num) hs
  have h31 : (1 : ℝ) ≤ (3 : ℝ) ^ s.re := Real.one_le_rpow (by norm_num) hs
  have hY : ‖(1 / 2 : ℂ) / (2 : ℂ) ^ s‖ ≤ 1 / 2 := by
    rw [Complex.norm_div, norm_two_cpow]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12]
    exact div_le_self (by norm_num) h21
  have hZ : ‖(1 / 8 : ℂ) / (3 : ℂ) ^ s‖ ≤ 1 / 8 := by
    rw [Complex.norm_div, norm_three_cpow]
    have h18 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
    rw [h18]
    exact div_le_self (by norm_num) h31
  have h78 : ‖(7 / 8 : ℂ)‖ = 7 / 8 := by norm_num
  have hrewrite : (7 / 8 : ℂ) - (1 / 2) / (2 : ℂ) ^ s + (1 / 8) / (3 : ℂ) ^ s
      = (7 / 8 : ℂ) - ((1 / 2) / (2 : ℂ) ^ s - (1 / 8) / (3 : ℂ) ^ s) := by ring
  rw [etaEuler_three, hrewrite]
  have h1 := norm_sub_ge (7 / 8 : ℂ)
    ((1 / 2) / (2 : ℂ) ^ s - (1 / 8) / (3 : ℂ) ^ s)
  have h2 : ‖(1 / 2) / (2 : ℂ) ^ s - (1 / 8) / (3 : ℂ) ^ s‖ ≤ 1 / 2 + 1 / 8 :=
    (norm_sub_le' _ _).trans (add_le_add hY hZ)
  have h3 : ‖(7 / 8 : ℂ)‖
      - ‖(1 / 2) / (2 : ℂ) ^ s - (1 / 8) / (3 : ℂ) ^ s‖ ≥ 1 / 4 := by
    rw [h78]
    linarith
  linarith

/-! ### 3. The constant inequality `e^{-1} < 7/15` and the K = 3 separation -/

lemma exp_neg_one_lt : Real.exp (-1) < 7 / 15 := by
  rw [Real.exp_neg, ← one_div]
  have hE : (15 / 7 : ℝ) < Real.exp 1 := by
    have h2 : (15 / 7 : ℝ) < 2.7182818283 := by norm_num
    linarith [Real.exp_one_gt_d9]
  have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 15 / 7) hE
  have h715 : (1 : ℝ) / (15 / 7) = 7 / 15 := by norm_num
  linarith

lemma band_sep (σ : ℝ) (hσ0 : 0 < σ) :
    (1 / 2) * (1 / (σ + 3) + Real.exp (-1)) < 2 / 5 := by
  have h1 : 1 / (σ + 3) < 1 / 3 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have h2 : Real.exp (-1) < 7 / 15 := exp_neg_one_lt
  have h3 : (1 / 3 : ℝ) + 7 / 15 = 4 / 5 := by norm_num
  have h4 : 1 / (σ + 3) + Real.exp (-1) < 4 / 5 := by linarith
  linarith

theorem zeta_nonzero_band (s : ℂ) (hs : 0 < s.re) (hσ : s.re ≤ 1)
    (ht : |s.im| ≤ 3 / 100) (hden : 1 - (2 : ℂ) ^ (1 - s) ≠ 0) :
    riemannZeta s ≠ 0 := by
  by_contra hζ
  -- the engine bound at K = 3
  have hE := etaEuler_engine_bound s hs hσ 3 hden
  -- with ζ s = 0 the left side is ‖etaEuler s 3 / (1 - 2^{1-s})‖
  have hsub : riemannZeta s - etaEuler s 3 / (1 - (2 : ℂ) ^ (1 - s))
      = -(etaEuler s 3 / (1 - (2 : ℂ) ^ (1 - s))) := by
    rw [hζ]
    ring
  have hM : ‖etaEuler s 3 / (1 - (2 : ℂ) ^ (1 - s))‖
      ≤ (1 / 2) ^ 3 * (1 / (s.re + (3 : ℝ)) + Real.exp (-1))
        / (‖Complex.Gamma s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖) := by
    have := hE
    rw [hsub, norm_neg] at this
    exact this
  rw [Complex.norm_div] at hM
  have h8 : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
  rw [h8] at hM
  -- ‖etaEuler s 3‖ ≥ 1/4 and ‖Γ s‖ > 2/5
  have hEta : ‖etaEuler s 3‖ ≥ 1 / 4 := etaEuler_three_norm_ge s hs.le
  have hG : ‖Complex.Gamma s‖ > 2 / 5 := norm_Gamma_lower_band hs hσ ht
  -- the two norms in the denominator are positive
  have hD : (0 : ℝ) < ‖1 - (2 : ℂ) ^ (1 - s)‖ := norm_pos_iff.mpr hden
  have hGpos : (0 : ℝ) < ‖Complex.Gamma s‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs)
  -- clear the denominator: ‖etaEuler s 3‖ * ‖Γ s‖ ≤ (1/8)(1/(σ+3)+e⁻¹)
  have h1 : ‖etaEuler s 3‖ * ‖Complex.Gamma s‖
      ≤ (1 / 8) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) := by
    have hDG : (0 : ℝ)
        < ‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖Complex.Gamma s‖ := mul_pos hD hGpos
    have h2 := mul_le_mul_of_nonneg_right hM hDG.le
    have hL : (‖etaEuler s 3‖ / ‖1 - (2 : ℂ) ^ (1 - s)‖)
        * (‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖Complex.Gamma s‖)
        = ‖etaEuler s 3‖ * ‖Complex.Gamma s‖ := by field_simp
    have hR : ((1 / 8) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1))
        / (‖Complex.Gamma s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖))
        * (‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖Complex.Gamma s‖)
        = (1 / 8) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) := by field_simp
    rw [hL, hR] at h2
    exact h2
  -- with ‖etaEuler s 3‖ ≥ 1/4:  (1/4)‖Γ s‖ ≤ (1/8)(1/(σ+3)+e⁻¹)
  have h3 : (1 / 4 : ℝ) * ‖Complex.Gamma s‖
      ≤ (1 / 8) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) := by
    have h4 : (1 / 4 : ℝ) * ‖Complex.Gamma s‖
        ≤ ‖etaEuler s 3‖ * ‖Complex.Gamma s‖ :=
      mul_le_mul_of_nonneg_right hEta hGpos.le
    linarith
  -- so ‖Γ s‖ ≤ (1/2)(1/(σ+3)+e⁻¹) < 2/5, contradicting ‖Γ s‖ > 2/5
  have h5 : ‖Complex.Gamma s‖
      ≤ (1 / 2) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) := by
    linarith
  have h6 : (1 / 2) * (1 / (s.re + (3 : ℝ)) + Real.exp (-1)) < 2 / 5 :=
    band_sep s.re hs
  linarith

end OnlineZetaBandNonzero
end
