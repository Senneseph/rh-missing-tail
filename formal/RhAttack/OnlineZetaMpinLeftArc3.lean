/- D16d-numeric-6: concrete far-left-arc bound for `Re s ≤ -4/5`.
   Then `Re(1−s) ≥ 9/5` so `‖ζ(1−s)‖ ≥ 18101/170000`
   (`zeta_norm_lower_re95`); the generalized FE lemma at `1−s` gives
   `‖ζ s‖ ≥ 2·(2π)^{s.re−1}·(18101/170000)` once
   `‖Γ(1−s)‖ ≥ 1` and `‖cos(π(1−s)/2)‖ ≥ 1`.  NO RH CLAIM. -/
import RhAttack.OnlineZetaMpinLeftArc2
import RhAttack.OnlineZetaNonvanishing
import RhAttack.OnlineZetaPoleRemoved

open Complex

namespace OnlineZetaMpinLeftArc3

/-- **Far-left-arc ζ bound.**  For `Re s ≤ -4/5`, `‖Γ(1−s)‖ ≥ 1`,
`‖cos(π(1−s)/2)‖ ≥ 1`, and `1−s` not a nonneg integer, `s ≠ 0`,
`‖ζ s‖ ≥ 2·(2π)^{s.re−1}·(18101/170000)`. -/
lemma norm_zeta_ge_left_arc_far {s : ℂ}
    (hs : ∀ n : ℕ, (1 : ℂ) - s ≠ -n) (hs0 : s ≠ 0)
    (hσ : s.re ≤ -(4 : ℝ) / 5)
    (hG : (1 : ℝ) ≤ ‖Complex.Gamma (1 - s)‖)
    (hcos : (1 : ℝ) ≤ ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖) :
    ‖riemannZeta s‖ ≥ 2 * (2 * Real.pi) ^ (s.re - 1) * ((18101 : ℝ) / 170000) := by
  have hzlo : ((18101 : ℝ) / 170000) ≤ ‖riemannZeta (1 - s)‖ :=
    OnlineZetaNonvanishing.zeta_norm_lower_re95 (s := 1 - s) (by simp; linarith)
  exact OnlineZetaMpinLeftArc2.norm_zeta_ge_left_arc_1sub hs hs0 hG hcos hzlo

/-- **Far-left-arc `ffun` bound.**  Under the same hypotheses and `s ≠ 1`,
`‖ffun s‖ ≥ (2·(2π)^{s.re−1}·(18101/170000)) * ‖s - 1‖`. -/
lemma norm_ffun_ge_left_arc_far {s : ℂ}
    (hs : ∀ n : ℕ, (1 : ℂ) - s ≠ -n) (hs0 : s ≠ 0)
    (hσ : s.re ≤ -(4 : ℝ) / 5)
    (hG : (1 : ℝ) ≤ ‖Complex.Gamma (1 - s)‖)
    (hcos : (1 : ℝ) ≤ ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖) (h1 : s ≠ 1) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≥
      (2 * (2 * Real.pi) ^ (s.re - 1) * ((18101 : ℝ) / 170000)) * ‖s - 1‖ := by
  rw [OnlineZetaPoleRemoved.ffun_eq_off_one h1, norm_mul]
  have hz := norm_zeta_ge_left_arc_far hs hs0 hσ hG hcos
  calc (2 * (2 * Real.pi) ^ (s.re - 1) * ((18101 : ℝ) / 170000)) * ‖s - 1‖
      ≤ ‖riemannZeta s‖ * ‖s - 1‖ :=
        mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ = ‖s - 1‖ * ‖riemannZeta s‖ := by ring

end OnlineZetaMpinLeftArc3
