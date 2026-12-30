import RhAttack.OnlineZetaMpinRightArc

open Complex

namespace OnlineZetaMpinRightArc2

/-- **Right-arc m-pinning, absolute form.**  For `9/5 ≤ Re s`,
`‖ffun s‖ ≥ (18101/170000) * (4/5)` — the factor `‖s - 1‖ ≥ 4/5` comes from
`(s - 1).re = s.re - 1 ≥ 4/5` and `abs_re_le_norm`. -/
lemma norm_ffun_ge_right_arc_abs {s : ℂ} (hs : (9 / 5 : ℝ) ≤ s.re) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≥ ((18101 : ℝ) / 170000) * (4 / 5) := by
  have h1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hsub : (4 : ℝ) / 5 ≤ ‖s - 1‖ := by
    have hre : (s - 1).re = s.re - 1 := by simp
    have hle : |(s - 1).re| ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
    rw [hre] at hle
    have h4 : (0 : ℝ) ≤ (s.re - 1) := by linarith
    rw [abs_of_nonneg h4] at hle
    linarith
  have h := OnlineZetaMpinRightArc.norm_ffun_ge_right_arc hs h1
  calc ((18101 : ℝ) / 170000) * (4 / 5) ≤ ((18101 : ℝ) / 170000) * ‖s - 1‖ :=
        mul_le_mul_of_nonneg_left hsub (by norm_num)
    _ ≤ ‖OnlineZetaPoleRemoved.ffun s‖ := h

end OnlineZetaMpinRightArc2
