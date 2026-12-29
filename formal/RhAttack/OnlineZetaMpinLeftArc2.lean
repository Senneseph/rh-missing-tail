/- D16d-numeric-5: concrete left-arc FE lower bound via the FE at `1−s`.
   `riemannZeta_one_sub` at `1−s` gives
   `ζ(s) = 2·(2π)^{s−1}·Γ(1−s)·cos(π(1−s)/2)·ζ(1−s)`,
   so `‖ζ s‖ = 2·(2π)^{s.re−1}·‖Γ(1−s)‖·‖cos(π(1−s)/2)‖·‖ζ(1−s)‖`.
   Parametric in the archfactor lower bounds.  NO RH CLAIM. -/
import RhAttack.OnlineZetaPoleRemoved

open Complex

namespace OnlineZetaMpinLeftArc2

/-- **Left-arc FE lower bound at `1−s` (parametric).**  With `1−s` not a
nonneg integer, `s ≠ 1`, and lower bounds `‖Γ(1−s)‖ ≥ glo`,
`‖cos(π(1−s)/2)‖ ≥ clo`, `‖ζ(1−s)‖ ≥ zlo`,
`‖ζ s‖ ≥ 2·(2π)^{s.re−1}·glo·clo·zlo`. -/
lemma norm_zeta_ge_left_arc_1sub {s : ℂ} {zlo : ℝ}
    (hs : ∀ n : ℕ, (1 : ℂ) - s ≠ -n) (hs0 : s ≠ 0)
    (hG : (1 : ℝ) ≤ ‖Complex.Gamma (1 - s)‖)
    (hcos : (1 : ℝ) ≤ ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖)
    (hzlo : zlo ≤ ‖riemannZeta (1 - s)‖) :
    ‖riemannZeta s‖ ≥ 2 * (2 * Real.pi) ^ (s.re - 1) * zlo := by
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
  have hprod : (2 * Real.pi) ^ (s.re - 1) * (1 : ℝ) * 1 * zlo
      ≤ (2 * Real.pi) ^ (s.re - 1) * ‖Complex.Gamma (1 - s)‖
        * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖ := by
    have h1 : (1 : ℝ) * 1 * zlo ≤ ‖Complex.Gamma (1 - s)‖
        * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖ := by
      calc (1 : ℝ) * 1 * zlo = zlo * (1 : ℝ) := by ring
        _ ≤ ‖riemannZeta (1 - s)‖ * 1 :=
            mul_le_mul_of_nonneg_right hzlo (by norm_num)
        _ ≤ ‖riemannZeta (1 - s)‖ * (‖Complex.Gamma (1 - s)‖
              * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            calc (1 : ℝ) = 1 * 1 := by norm_num
              _ ≤ ‖Complex.Gamma (1 - s)‖
                  * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ :=
                  mul_le_mul hG hcos (by norm_num) (norm_nonneg _)
        _ = ‖Complex.Gamma (1 - s)‖
              * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖ := by
            ring
    have h2 : (0 : ℝ) ≤ (2 * Real.pi) ^ (s.re - 1) := by positivity
    calc (2 * Real.pi) ^ (s.re - 1) * (1 : ℝ) * 1 * zlo
        = (2 * Real.pi) ^ (s.re - 1) * ((1 : ℝ) * 1 * zlo) := by ring
      _ ≤ (2 * Real.pi) ^ (s.re - 1) * (‖Complex.Gamma (1 - s)‖
            * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = (2 * Real.pi) ^ (s.re - 1) * ‖Complex.Gamma (1 - s)‖
            * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖ := by ring
  rw [hnormFE]
  have hprod' : (2 * Real.pi) ^ (s.re - 1) * zlo
      ≤ (2 * Real.pi) ^ (s.re - 1) * ‖Complex.Gamma (1 - s)‖
        * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖ := by
    have h : (2 * Real.pi) ^ (s.re - 1) * (1 : ℝ) * 1 * zlo
        = (2 * Real.pi) ^ (s.re - 1) * zlo := by norm_num
    rwa [h] at hprod
  have h2 : 2 * ((2 * Real.pi) ^ (s.re - 1) * zlo)
      ≤ 2 * ((2 * Real.pi) ^ (s.re - 1) * ‖Complex.Gamma (1 - s)‖
        * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖) :=
    mul_le_mul_of_nonneg_left hprod' (by norm_num)
  have h3 : (2 : ℝ) * (2 * Real.pi) ^ (s.re - 1) * ‖Complex.Gamma (1 - s)‖
        * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖
      = 2 * ((2 * Real.pi) ^ (s.re - 1) * ‖Complex.Gamma (1 - s)‖
        * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖) := by ring
  rw [h3]
  calc 2 * (2 * Real.pi) ^ (s.re - 1) * zlo = 2 * ((2 * Real.pi) ^ (s.re - 1) * zlo) := by ring
    _ ≤ 2 * ((2 * Real.pi) ^ (s.re - 1) * ‖Complex.Gamma (1 - s)‖
        * ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖ * ‖riemannZeta (1 - s)‖) := h2

/-- **Left-arc `ffun` lower bound at `1−s` (parametric).**  Under the same
hypotheses, `‖ffun s‖ ≥ (2·(2π)^{s.re−1}) * ‖s - 1‖`. -/
lemma norm_ffun_ge_left_arc_1sub {s : ℂ}
    (hs : ∀ n : ℕ, (1 : ℂ) - s ≠ -n) (hs0 : s ≠ 0)
    (hG : (1 : ℝ) ≤ ‖Complex.Gamma (1 - s)‖)
    (hcos : (1 : ℝ) ≤ ‖Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)‖)
    (hzlo : (1 : ℝ) ≤ ‖riemannZeta (1 - s)‖) (h1 : s ≠ 1) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≥
      (2 * (2 * Real.pi) ^ (s.re - 1)) * ‖s - 1‖ := by
  rw [OnlineZetaPoleRemoved.ffun_eq_off_one h1, norm_mul]
  have hz := norm_zeta_ge_left_arc_1sub (zlo := 1) hs hs0 hG hcos hzlo
  have hz' : (2 : ℝ) * (2 * Real.pi) ^ (s.re - 1) ≤ ‖riemannZeta s‖ := by
    have h : 2 * (2 * Real.pi) ^ (s.re - 1) * (1 : ℝ) = 2 * (2 * Real.pi) ^ (s.re - 1) := by
      ring
    rwa [h] at hz
  calc (2 * (2 * Real.pi) ^ (s.re - 1)) * ‖s - 1‖
      ≤ ‖riemannZeta s‖ * ‖s - 1‖ :=
        mul_le_mul_of_nonneg_right hz' (norm_nonneg _)
    _ = ‖s - 1‖ * ‖riemannZeta s‖ := by ring

end OnlineZetaMpinLeftArc2
