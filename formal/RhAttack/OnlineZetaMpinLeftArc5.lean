/- D16d-numeric-8: `‖Γ(1−s)‖ ≥ 1/2` on the far-left thin band.
   `Γ(1−s) = (−s)·Γ(−s)` via `Complex.Gamma_add_one`, with `‖Γ(−s)‖ > 2/5`
   (`norm_Gamma_lower_band` at `−s`: `0 < −Re s ≤ 1`, `|Im(−s)| ≤ 3/100`)
   and `‖−s‖ ≥ 4/5` (from `Re s ≤ −4/5`). -/
import RhAttack.OnlineZetaGammaLower
import RhAttack.OnlineZetaMpinLeftArc4
import RhAttack.OnlineZetaMpinLeftArc2
import RhAttack.OnlineZetaNonvanishing

open Complex

namespace OnlineZetaMpinLeftArc5

/-- **Γ lower bound on the far-left thin band.**  For `Re s ≤ -4/5` and
`|Im s| ≤ 3/100`, `‖Γ(1−s)‖ ≥ 1/2`. -/
lemma norm_Gamma_one_sub_ge {s : ℂ} (hlo : -(1 : ℝ) ≤ s.re) (hσ : s.re ≤ -(4 : ℝ) / 5)
    (ht : |s.im| ≤ 3 / 100) :
    (8 : ℝ) / 25 ≤ ‖Complex.Gamma (1 - s)‖ := by
  have h1 : Complex.Gamma (1 - s) = (-s) * Complex.Gamma (-s) := by
    have h := Complex.Gamma_add_one (s := -s) (by
      intro h0
      have hre : (-s).re = 0 := by rw [h0]; simp
      simp at hre
      linarith)
    have hrw : (-s : ℂ) + 1 = 1 - s := by ring
    rw [hrw] at h
    exact h
  rw [h1, norm_mul]
  have hG : (2 : ℝ) / 5 < ‖Complex.Gamma (-s)‖ := by
    apply OnlineZetaGammaLower.norm_Gamma_lower_band
    · rw [Complex.neg_re]
      linarith
    · rw [Complex.neg_re]
      linarith
    · rw [Complex.neg_im, abs_neg]
      exact ht
  have hnorm : (4 : ℝ) / 5 ≤ ‖-s‖ := by
    have h1 : (4 : ℝ) / 5 ≤ |(-s).re| := by
      rw [Complex.neg_re, abs_neg]
      rw [abs_of_nonpos (by linarith)]
      linarith
    calc (4 : ℝ) / 5 ≤ |(-s).re| := h1
      _ ≤ ‖-s‖ := Complex.abs_re_le_norm _
  calc (8 : ℝ) / 25 ≤ (4 / 5 : ℝ) * (2 / 5 : ℝ) := by norm_num
    _ ≤ ‖-s‖ * ‖Complex.Gamma (-s)‖ :=
        mul_le_mul hnorm (le_of_lt hG) (by norm_num) (norm_nonneg _)

/-- **Fully-pinned far-left-arc ζ bound.**  For `-1 ≤ Re s ≤ -4/5`,
`|Im s| ≤ 3/100`, `1−s` not a nonneg integer, `s ≠ 0`,
`‖ζ s‖ ≥ (2·(2π)^{s.re−1}·(18101/170000)) * (4/25)` with all archfactors
pinned (`‖Γ(1−s)‖ ≥ 8/25`, `‖cos‖ ≥ 1/2`, `‖ζ(1−s)‖ ≥ 18101/170000`). -/
lemma norm_zeta_ge_left_arc_pinned {s : ℂ}
    (hs : ∀ n : ℕ, (1 : ℂ) - s ≠ -n) (hs0 : s ≠ 0)
    (hlo : -(1 : ℝ) ≤ s.re) (hσ : s.re ≤ -(4 : ℝ) / 5)
    (ht : |s.im| ≤ 3 / 100) :
    ‖riemannZeta s‖ ≥
      (2 * (2 * Real.pi) ^ (s.re - 1) * ((18101 : ℝ) / 170000)) * (4 / 25) := by
  have hG := norm_Gamma_one_sub_ge hlo hσ ht
  have hcos := OnlineZetaMpinLeftArc4.norm_cos_one_sub_ge hlo hσ ht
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
  have hprod : (2 * Real.pi) ^ (s.re - 1) * ((8 : ℝ) / 25) * (1 / 2 : ℝ) * ((18101 : ℝ) / 170000)
      ≤ (2 * Real.pi) ^ (s.re - 1) * ‖Complex.Gamma (1 - s)‖
        * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖ := by
    have h1 : ((8 : ℝ) / 25) * (1 / 2 : ℝ) * ((18101 : ℝ) / 170000)
        ≤ ‖Complex.Gamma (1 - s)‖
          * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖ := by
      calc ((8 : ℝ) / 25) * (1 / 2 : ℝ) * ((18101 : ℝ) / 170000)
          ≤ ‖Complex.Gamma (1 - s)‖ * (1 / 2 : ℝ) * ((18101 : ℝ) / 170000) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hG (by norm_num)
        _ ≤ ‖Complex.Gamma (1 - s)‖ * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖
            * ((18101 : ℝ) / 170000) := by
            have h2 : ‖Complex.Gamma (1 - s)‖ * (1 / 2 : ℝ) * ((18101 : ℝ) / 170000)
                = ‖Complex.Gamma (1 - s)‖ * ((1 / 2 : ℝ) * ((18101 : ℝ) / 170000)) := by ring
            have h3 : ‖Complex.Gamma (1 - s)‖ * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖
                * ((18101 : ℝ) / 170000)
                = ‖Complex.Gamma (1 - s)‖ * (‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖
                  * ((18101 : ℝ) / 170000)) := by ring
            rw [h2, h3]
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_right hcos (by norm_num)
        _ ≤ ‖Complex.Gamma (1 - s)‖ * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖
            * ‖riemannZeta (1 - s)‖ := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            exact hzlo
    calc (2 * Real.pi) ^ (s.re - 1) * ((8 : ℝ) / 25) * (1 / 2 : ℝ) * ((18101 : ℝ) / 170000)
        = (2 * Real.pi) ^ (s.re - 1)
            * (((8 : ℝ) / 25) * (1 / 2 : ℝ) * ((18101 : ℝ) / 170000)) := by ring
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
  calc (2 * (2 * Real.pi) ^ (s.re - 1) * ((18101 : ℝ) / 170000)) * (4 / 25)
      = 2 * ((2 * Real.pi) ^ (s.re - 1) * ((8 : ℝ) / 25) * (1 / 2 : ℝ)
          * ((18101 : ℝ) / 170000)) := by ring
    _ ≤ 2 * ((2 * Real.pi) ^ (s.re - 1) * ‖Complex.Gamma (1 - s)‖
        * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)

end OnlineZetaMpinLeftArc5
