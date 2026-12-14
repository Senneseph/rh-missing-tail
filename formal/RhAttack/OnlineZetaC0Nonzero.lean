/- NO RH CLAIM. N1/J2 increment: ζ and the pole-removed function ffun are
   nonzero at the disk centre C0 = 1/2 + (707/100)i.

   Combination step for the J2 certificate:
     * OnlineZetaEtaC0Eval.one_le_re : 1 ≤ (etaEuler C0 50).re
       (generated exact-rational certificates, scripts/rh/cert5e3_j2.py),
     * OnlineZetaFFunCBase.norm_Gamma_C0 : ‖Gamma C0‖ ≥ 1/10^6,
     * OnlineZetaFFunCBase.hden : 1 - 2^(1-C0) ≠ 0,
   fed through OnlineZetaEta6.etaEuler_engine_bound.  The denominator norm
   ‖1 - 2^(1-C0)‖ cancels: the correction is bounded by
   (1/2)^50 * (2/101 + e^-1) * 10^6 / ‖1 - 2^(1-C0)‖ with numerator factor
   < 10^-9, while the main term etaEuler C0 50 / (1 - 2^(1-C0)) has norm
   ≥ 1 / ‖1 - 2^(1-C0)‖.  Hand-written; every numeric step is norm_num or
   linarith over exact rationals.  NO RH CLAIM. -/
import Mathlib
import RhAttack.OnlineZetaEtaC0Eval
import RhAttack.OnlineZetaFFunCBase
import RhAttack.OnlineZetaEta6
import RhAttack.OnlineZetaPoleRemoved

namespace OnlineZetaC0Nonzero

open OnlineZetaFFunCBase (C0)

private theorem hs0 : (0 : ℝ) < C0.re := by
  rw [OnlineZetaFFunCBase.C0_re]; norm_num

private theorem hσ1 : C0.re ≤ 1 := by
  rw [OnlineZetaFFunCBase.C0_re]; norm_num

private theorem hDpos :
    (0 : ℝ) < ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖ :=
  norm_pos_iff.2 OnlineZetaFFunCBase.hden

private theorem hG0 : (0 : ℝ) < ‖Complex.Gamma C0‖ := by
  linarith [OnlineZetaFFunCBase.norm_Gamma_C0]

private theorem hGinv : ‖Complex.Gamma C0‖⁻¹ ≤ (1000000 : ℝ) := by
  have h2 : (1 : ℝ) ≤ (1000000 : ℝ) * ‖Complex.Gamma C0‖ := by
    linarith [OnlineZetaFFunCBase.norm_Gamma_C0]
  calc ‖Complex.Gamma C0‖⁻¹
      = ‖Complex.Gamma C0‖⁻¹ * 1 := by ring
    _ ≤ ‖Complex.Gamma C0‖⁻¹ * ((1000000 : ℝ) * ‖Complex.Gamma C0‖) :=
        mul_le_mul_of_nonneg_left h2 ((inv_pos.2 hG0).le)
    _ = (1000000 : ℝ)
        * (‖Complex.Gamma C0‖ * ‖Complex.Gamma C0‖⁻¹) := by ring
    _ = (1000000 : ℝ) := by
        rw [mul_inv_cancel₀ (ne_of_gt hG0), mul_one]

private theorem hE1 :
    (1 : ℝ) ≤ ‖OnlineZetaEta6.etaEuler C0 50‖ := by
  have hre := OnlineZetaEtaC0Eval.one_le_re
  have habs : |(OnlineZetaEta6.etaEuler C0 50).re|
      = (OnlineZetaEta6.etaEuler C0 50).re :=
    abs_of_nonneg (by linarith)
  calc (1 : ℝ) ≤ |(OnlineZetaEta6.etaEuler C0 50).re| := by
        rw [habs]; exact hre
    _ ≤ ‖OnlineZetaEta6.etaEuler C0 50‖ := Complex.abs_re_le_norm _

/-- The engine correction at C0 is negligible: numerator factor
   (1/2)^50 * (2/101 + e^-1) * 10^6 < 10^-9. -/
private theorem hB :
    (1 / 2 : ℝ) ^ (50 : ℕ) * (2 / 101 + (0.3678794412 : ℝ))
      * (1000000 : ℝ) < 1 := by
  norm_num

/-- The engine bound's right-hand side, rewritten and bounded by
   `(1/2)^50 * (2/101 + e^-1) * 10^6 * ‖1 - 2^(1-C0)‖⁻¹`. -/
private theorem hRHS :
    (1 / 2 : ℝ) ^ (50 : ℕ)
      * (1 / (C0.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
      / (‖Complex.Gamma C0‖ * ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖)
    ≤ ((1 / 2 : ℝ) ^ (50 : ℕ) * (2 / 101 + (0.3678794412 : ℝ))
        * (1000000 : ℝ))
      * ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖⁻¹ := by
  have hre : (1 : ℝ) / (C0.re + ((50 : ℕ) : ℝ)) ≤ (2 / 101 : ℝ) := by
    rw [OnlineZetaFFunCBase.C0_re]; norm_num
  have hexp : Real.exp (-1) < (0.3678794412 : ℝ) := Real.exp_neg_one_lt_d9
  have hmid : (1 : ℝ) / (C0.re + ((50 : ℕ) : ℝ)) + Real.exp (-1)
      ≤ 2 / 101 + (0.3678794412 : ℝ) := by linarith
  calc (1 / 2 : ℝ) ^ (50 : ℕ)
      * (1 / (C0.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
      / (‖Complex.Gamma C0‖ * ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖)
    = (1 / 2 : ℝ) ^ (50 : ℕ)
        * (1 / (C0.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
        * (‖Complex.Gamma C0‖⁻¹
          * ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖⁻¹) := by
        rw [div_eq_mul_inv, mul_inv]
  _ ≤ (1 / 2 : ℝ) ^ (50 : ℕ) * (2 / 101 + (0.3678794412 : ℝ))
        * (‖Complex.Gamma C0‖⁻¹
          * ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖⁻¹) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmid (by positivity))
        (mul_nonneg (inv_pos.2 hG0).le (inv_pos.2 hDpos).le)
  _ ≤ (1 / 2 : ℝ) ^ (50 : ℕ) * (2 / 101 + (0.3678794412 : ℝ))
        * ((1000000 : ℝ) * ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖⁻¹) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hGinv (inv_pos.2 hDpos).le)
        (by positivity)
  _ = ((1 / 2 : ℝ) ^ (50 : ℕ) * (2 / 101 + (0.3678794412 : ℝ))
        * (1000000 : ℝ))
      * ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖⁻¹ := by ring

theorem zeta_nonzero_C0 : riemannZeta C0 ≠ 0 := by
  have heb := OnlineZetaEta6.etaEuler_engine_bound C0 hs0 hσ1 50
    OnlineZetaFFunCBase.hden
  have heb2 : ‖riemannZeta C0 - OnlineZetaEta6.etaEuler C0 50
      / ((1 : ℂ) - (2 : ℂ) ^ (1 - C0))‖
      ≤ ((1 / 2 : ℝ) ^ (50 : ℕ) * (2 / 101 + (0.3678794412 : ℝ))
          * (1000000 : ℝ))
        * ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖⁻¹ :=
    le_trans heb hRHS
  have hED : (1 : ℝ) / ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖
      ≤ ‖OnlineZetaEta6.etaEuler C0 50
        / ((1 : ℂ) - (2 : ℂ) ^ (1 - C0))‖ := by
    rw [norm_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hE1 ((inv_pos.2 hDpos).le)
  have htri : ‖OnlineZetaEta6.etaEuler C0 50
      / ((1 : ℂ) - (2 : ℂ) ^ (1 - C0))‖
      ≤ ‖riemannZeta C0‖
        + ‖OnlineZetaEta6.etaEuler C0 50
          / ((1 : ℂ) - (2 : ℂ) ^ (1 - C0)) - riemannZeta C0‖ := by
    have h := norm_add_le
      (OnlineZetaEta6.etaEuler C0 50
        / ((1 : ℂ) - (2 : ℂ) ^ (1 - C0)) - riemannZeta C0)
      (riemannZeta C0)
    have heq : OnlineZetaEta6.etaEuler C0 50
        / ((1 : ℂ) - (2 : ℂ) ^ (1 - C0)) - riemannZeta C0
        + riemannZeta C0
        = OnlineZetaEta6.etaEuler C0 50
          / ((1 : ℂ) - (2 : ℂ) ^ (1 - C0)) := by ring
    rw [heq] at h
    linarith [h]
  have hsub : ‖OnlineZetaEta6.etaEuler C0 50
      / ((1 : ℂ) - (2 : ℂ) ^ (1 - C0)) - riemannZeta C0‖
      ≤ ((1 / 2 : ℝ) ^ (50 : ℕ) * (2 / 101 + (0.3678794412 : ℝ))
          * (1000000 : ℝ))
        * ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖⁻¹ := by
    have heq : ‖OnlineZetaEta6.etaEuler C0 50
        / ((1 : ℂ) - (2 : ℂ) ^ (1 - C0)) - riemannZeta C0‖
        = ‖riemannZeta C0 - OnlineZetaEta6.etaEuler C0 50
          / ((1 : ℂ) - (2 : ℂ) ^ (1 - C0))‖ := by
      rw [← norm_neg (riemannZeta C0 - OnlineZetaEta6.etaEuler C0 50
            / ((1 : ℂ) - (2 : ℂ) ^ (1 - C0)))]
      congr 1
      ring
    rw [heq]
    exact heb2
  have hpos : (0 : ℝ) < ‖riemannZeta C0‖ := by
    have h1 : (1 : ℝ) / ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖
        ≤ ‖riemannZeta C0‖
          + ((1 / 2 : ℝ) ^ (50 : ℕ) * (2 / 101 + (0.3678794412 : ℝ))
              * (1000000 : ℝ))
            * ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖⁻¹ := by
      linarith [hED, htri, hsub]
    have h2 : (1 : ℝ) / ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖
        = ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖⁻¹ := by
      rw [div_eq_mul_inv, one_mul]
    rw [h2] at h1
    by_contra hz
    have hle : ‖riemannZeta C0‖ ≤ 0 := not_lt.mp hz
    have hDinv : (0 : ℝ)
        < ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖⁻¹ := inv_pos.2 hDpos
    have h4 : ((1 / 2 : ℝ) ^ (50 : ℕ) * (2 / 101 + (0.3678794412 : ℝ))
        * (1000000 : ℝ)) * ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖⁻¹
        < (1 : ℝ) * ‖(1 : ℂ) - (2 : ℂ) ^ (1 - C0)‖⁻¹ :=
      mul_lt_mul_of_pos_right hB hDinv
    rw [one_mul] at h4
    linarith [h1, hle, h4]
  intro hzero
  rw [hzero, norm_zero] at hpos
  exact lt_irrefl _ hpos

theorem ffun_C0_ne_zero : OnlineZetaPoleRemoved.ffun C0 ≠ 0 := by
  have hC01 : C0 ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [OnlineZetaFFunCBase.C0_im, Complex.one_im] at him
    norm_num at him
  rw [OnlineZetaPoleRemoved.ffun_eq_off_one hC01]
  exact mul_ne_zero (sub_ne_zero.mpr hC01) zeta_nonzero_C0

end OnlineZetaC0Nonzero
