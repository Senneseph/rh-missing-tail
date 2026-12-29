/- D16d-numeric-4: parametric left-arc FE lower bound.
   `riemannZeta_one_sub` at `s` gives
   `ζ(1−s) = 2·(2π)^{−s}·Γ(s)·cos(π s/2)·ζ(s)`,
   so `‖ζ s‖ = ‖ζ(1−s)‖ / (2·(2π)^{−s.re}·‖Γ s‖·‖cos(π s/2)‖)`.
   Fourth piece of the m-pinning.  NO RH CLAIM. -/
import RhAttack.OnlineZetaPoleRemoved

open Complex

namespace OnlineZetaMpinLeftArc

/-- **Left-arc FE lower bound (parametric).**  With `s` not a nonneg integer,
`s ≠ 1`, archfactor bounds `‖Γ s‖ ≤ 1`, `‖cos(π s/2)‖ ≤ 1`, and
`‖ζ(1−s)‖ ≥ 1`, the FE gives `‖ζ s‖ ≥ 1 / (2·(2π)^{−s.re})`. -/
lemma norm_zeta_ge_left_arc {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -n) (hs1 : s ≠ 1)
    (hG : ‖Complex.Gamma s‖ ≤ (1 : ℝ))
    (hcos : ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ ≤ 1)
    (hzlo : (1 : ℝ) ≤ ‖riemannZeta (1 - s)‖) :
    ‖riemannZeta s‖ ≥ (1 : ℝ) / (2 * (2 * Real.pi) ^ (-s.re)) := by
  have hFE := riemannZeta_one_sub hs hs1
  have hnormFE : ‖riemannZeta (1 - s)‖
      = 2 * ‖((2 * (Real.pi : ℂ)) ^ (-s))‖ * ‖Complex.Gamma s‖
        * ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ * ‖riemannZeta s‖ := by
    rw [hFE]
    simp only [norm_mul, norm_ofNat]
  have hpow : ‖((2 * (Real.pi : ℂ)) ^ (-s))‖ = (2 * Real.pi) ^ (-s.re) := by
    have hb : ((2 * (Real.pi : ℂ))) = (((2 * Real.pi : ℝ)) : ℂ) := by
      rw [Complex.ofReal_mul]; norm_num
    rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  rw [hpow] at hnormFE
  have hfact : 2 * (2 * Real.pi) ^ (-s.re) * ‖Complex.Gamma s‖
        * ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ ≤ 2 * (2 * Real.pi) ^ (-s.re) := by
    have h1 : ‖Complex.Gamma s‖ * ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ ≤ 1 := by
      calc ‖Complex.Gamma s‖ * ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖
          ≤ 1 * 1 := mul_le_mul hG hcos (norm_nonneg _) (by norm_num)
        _ = 1 := mul_one 1
    have h2 : (0 : ℝ) ≤ 2 * (2 * Real.pi) ^ (-s.re) := by positivity
    calc 2 * (2 * Real.pi) ^ (-s.re) * ‖Complex.Gamma s‖
          * ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖
        = (2 * (2 * Real.pi) ^ (-s.re)) * (‖Complex.Gamma s‖
            * ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖) := by ring
      _ ≤ (2 * (2 * Real.pi) ^ (-s.re)) * 1 :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = 2 * (2 * Real.pi) ^ (-s.re) := mul_one _
  have hpos : 0 < 2 * (2 * Real.pi) ^ (-s.re) := by positivity
  have hprod : ‖riemannZeta s‖ * (2 * (2 * Real.pi) ^ (-s.re)) ≥ 1 := by
    have h1 : ‖riemannZeta (1 - s)‖ ≥ 1 := hzlo
    rw [hnormFE] at h1
    have h2 : 2 * (2 * Real.pi) ^ (-s.re) * ‖Complex.Gamma s‖
          * ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ * ‖riemannZeta s‖
        ≤ (2 * (2 * Real.pi) ^ (-s.re)) * ‖riemannZeta s‖ := by
      calc 2 * (2 * Real.pi) ^ (-s.re) * ‖Complex.Gamma s‖
            * ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ * ‖riemannZeta s‖
          = (2 * (2 * Real.pi) ^ (-s.re) * ‖Complex.Gamma s‖
            * ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖) * ‖riemannZeta s‖ := by ring
        _ ≤ (2 * (2 * Real.pi) ^ (-s.re)) * ‖riemannZeta s‖ :=
            mul_le_mul_of_nonneg_right hfact (norm_nonneg _)
    linarith [h1, h2]
  rw [ge_iff_le, div_le_iff₀ hpos]
  linarith [hprod]

/-- **Left-arc `ffun` lower bound (parametric).**  Under the same hypotheses,
`‖ffun s‖ ≥ (1 / (2·(2π)^{−s.re})) * ‖s - 1‖`. -/
lemma norm_ffun_ge_left_arc {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -n) (hs1 : s ≠ 1)
    (hG : ‖Complex.Gamma s‖ ≤ (1 : ℝ))
    (hcos : ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ ≤ 1)
    (hzlo : (1 : ℝ) ≤ ‖riemannZeta (1 - s)‖) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≥
      ((1 : ℝ) / (2 * (2 * Real.pi) ^ (-s.re))) * ‖s - 1‖ := by
  rw [OnlineZetaPoleRemoved.ffun_eq_off_one hs1, norm_mul]
  have hz := norm_zeta_ge_left_arc hs hs1 hG hcos hzlo
  calc ((1 : ℝ) / (2 * (2 * Real.pi) ^ (-s.re))) * ‖s - 1‖
      ≤ ‖riemannZeta s‖ * ‖s - 1‖ :=
        mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ = ‖s - 1‖ * ‖riemannZeta s‖ := by ring

end OnlineZetaMpinLeftArc
