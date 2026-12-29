/- D16d-numeric-3: right-arc `‖ζ s‖ ≥ 18101/170000` for `9/5 ≤ Re s`,
   plus the `ffun` conversion.  Third piece of the m-pinning.  NO RH CLAIM. -/
import RhAttack.OnlineZetaNonvanishing
import RhAttack.OnlineZetaPoleRemoved

open Complex

namespace OnlineZetaMpinRightArc

/-- **Right-arc ζ lower bound.**  For `9/5 ≤ Re s`, `‖ζ s‖ ≥ 18101/170000`. -/
lemma norm_zeta_ge_right_arc {s : ℂ} (hs : (9 / 5 : ℝ) ≤ s.re) :
    ‖riemannZeta s‖ ≥ (18101 : ℝ) / 170000 :=
  OnlineZetaNonvanishing.zeta_norm_lower_re95 hs

/-- **Right-arc `ffun` lower bound.**  For `9/5 ≤ Re s` and `s ≠ 1`,
`‖ffun s‖ ≥ (18101/170000) * ‖s - 1‖`. -/
lemma norm_ffun_ge_right_arc {s : ℂ} (hs : (9 / 5 : ℝ) ≤ s.re) (h1 : s ≠ 1) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≥ ((18101 : ℝ) / 170000) * ‖s - 1‖ := by
  rw [OnlineZetaPoleRemoved.ffun_eq_off_one h1, norm_mul]
  have hz := norm_zeta_ge_right_arc hs
  calc ((18101 : ℝ) / 170000) * ‖s - 1‖ ≤ ‖riemannZeta s‖ * ‖s - 1‖ :=
        mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ = ‖s - 1‖ * ‖riemannZeta s‖ := by ring

end OnlineZetaMpinRightArc
