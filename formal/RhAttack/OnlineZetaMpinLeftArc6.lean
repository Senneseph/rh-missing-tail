import RhAttack.OnlineZetaMpinLeftArc5
import RhAttack.OnlineZetaDiskGeom

open Complex OnlineZetaDiskGeom

namespace OnlineZetaMpinLeftArc6

/-- **Far-left absolute m-pinning.**  For `-1 ≤ Re s ≤ -4/5`, `|Im s| ≤ 3/100`
and `‖s - C‖ ≤ R + 3/100`, `‖ffun s‖ ≥ 2·(1/5764801)·(18101/170000)·(4/25)·(9/5)`.

The pinned FE bound `‖ζ s‖ ≥ 2·(2π)^{s.re−1}·(18101/170000)·(4/25)` and
`(2π)^{s.re−1} ≥ 1/5764801` (from `s.re ≥ -663/100`, via `‖s - C‖ ≤ R + 3/100`
and `R < 71/10`), plus `‖s - 1‖ ≥ 9/5` (via `s.re ≤ -4/5`). -/
lemma norm_ffun_ge_left_arc_pinned_abs {s : ℂ}
    (hs : ∀ n : ℕ, (1 : ℂ) - s ≠ -n) (hs0 : s ≠ 0)
    (hlo : -(1 : ℝ) ≤ s.re) (hσ : s.re ≤ -(4 : ℝ) / 5)
    (ht : |s.im| ≤ 3 / 100) (_hhi : ‖s - C‖ ≤ R + 3 / 100) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≥
      2 * ((1 : ℝ) / 5764801) * ((18101 : ℝ) / 170000) * (4 / 25) * (9 / 5) := by
  have h1 : s ≠ 1 := by
    intro h
    rw [h] at hσ
    norm_num at hσ
  have hz := OnlineZetaMpinLeftArc5.norm_zeta_ge_left_arc_pinned hs hs0 hlo hσ ht
  have hre_lo : (-663 : ℝ) / 100 ≤ s.re := by
    have hle : |(s - C).re| ≤ ‖s - C‖ := Complex.abs_re_le_norm _
    have hre : (s - C).re = s.re - 1 / 2 := by simp [C]
    rw [hre] at hle
    have hR : R < 71 / 10 := OnlineZetaDiskGeom.R_lt_71
    linarith
  have hpow : (1 : ℝ) / 5764801 ≤ (2 * Real.pi) ^ (s.re - 1) := by
    have hpi7 : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
    have h1 : (2 * Real.pi) ^ (-763 / 100 : ℝ) ≤ (2 * Real.pi) ^ (s.re - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
        (by linarith [hre_lo])
    have h2 : (2 * Real.pi) ^ (763 / 100 : ℝ) ≤ (7 : ℝ) ^ (763 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hpi7 (by norm_num)
    have h3 : (7 : ℝ) ^ (763 / 100 : ℝ) ≤ (7 : ℝ) ^ (8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : (2 * Real.pi) ^ (763 / 100 : ℝ) ≤ 5764801 := by
      calc (2 * Real.pi) ^ (763 / 100 : ℝ) ≤ (7 : ℝ) ^ (763 / 100 : ℝ) := h2
        _ ≤ (7 : ℝ) ^ (8 : ℝ) := h3
        _ = 5764801 := by norm_num
    have h5 : (2 * Real.pi) ^ (-763 / 100 : ℝ) = ((2 * Real.pi) ^ (763 / 100 : ℝ))⁻¹ := by
      rw [show (-763 : ℝ) / 100 = -(763 / 100 : ℝ) by norm_num]
      exact Real.rpow_neg (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi) (763 / 100 : ℝ)
    rw [h5] at h1
    have h6 : (1 : ℝ) / 5764801 ≤ 1 / ((2 * Real.pi) ^ (763 / 100 : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) h4
    rw [show (1 : ℝ) / ((2 * Real.pi) ^ (763 / 100 : ℝ))
        = ((2 * Real.pi) ^ (763 / 100 : ℝ))⁻¹ from one_div _] at h6
    exact le_trans h6 h1
  have hsub : (9 : ℝ) / 5 ≤ ‖s - 1‖ := by
    have hre : (s - 1).re = s.re - 1 := by simp
    have hle : |(s - 1).re| ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
    rw [hre] at hle
    rw [abs_of_nonpos (by linarith : (s.re - 1 : ℝ) ≤ 0)] at hle
    linarith
  have hffun : ‖OnlineZetaPoleRemoved.ffun s‖
      = ‖s - 1‖ * ‖riemannZeta s‖ := by
    rw [OnlineZetaPoleRemoved.ffun_eq_off_one h1, norm_mul]
  rw [hffun]
  calc 2 * ((1 : ℝ) / 5764801) * ((18101 : ℝ) / 170000) * (4 / 25) * (9 / 5)
      ≤ 2 * (2 * Real.pi) ^ (s.re - 1) * ((18101 : ℝ) / 170000) * (4 / 25) * (9 / 5) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ ≤ ‖riemannZeta s‖ * (9 / 5) := by
        have h : 2 * (2 * Real.pi) ^ (s.re - 1) * ((18101 : ℝ) / 170000) * (4 / 25)
            ≤ ‖riemannZeta s‖ := hz
        exact mul_le_mul_of_nonneg_right h (by norm_num)
    _ ≤ ‖riemannZeta s‖ * ‖s - 1‖ :=
        mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
    _ = ‖s - 1‖ * ‖riemannZeta s‖ := by ring

end OnlineZetaMpinLeftArc6
