import Mathlib

/-
OnlineZetaGammaLower.lean — increment 5a: a rigorous lower bound for ‖Γ(s)‖ on the
lower band {0 < Re s ≤ 1, |Im s| ≤ 3/100} needed by the eta-transform engine
(`OnlineZetaEta6.etaEuler_engine_bound`).

Main theorem:
  `norm_Gamma_lower_band : 0 < s.re → s.re ≤ 1 → |s.im| ≤ 3/100 → ‖Complex.Gamma s‖ > 2/5`

Route (pinned Mathlib v4.33.1; no sorry, no new axioms):
  A. `real_Gamma_ge_seven_twelfths : Real.Gamma a ≥ 7/12` for `1 ≤ a ≤ 2`, via
     `Real.Gamma_eq_integral` split over `(0,1] ∪ (1,∞)`:
     - on `(0,1]`: `Real.exp (-t) ≥ 1 - t + t²/2 - t³/6` (cubic alternating lower bound,
       proved from `R t = (1 - t + t²/2 - t³/6) * exp t` with `R' = -t³ exp t / 6 ≤ 0`),
       giving `∫ ≥ 1/a - 1/(a+1) + 1/(2(a+2)) - 1/(6(a+3)) ≥ 1/4` (one FTC computation);
     - on `(1,∞)`: `t^(a-1) ≥ 1`, so `∫ ≥ ∫ exp(-t) = exp(-1) ≥ 1/3`.
  B. `norm_Gamma_add_it_sub_real_Gamma_le : ‖Γ((σ+1)+it) − Γ(σ+1)‖ ≤ 9/50` for
     `0 < σ ≤ 1`, `|t| ≤ 3/100`: integral difference `∫₀^∞ e^{-x} x^σ (x^{it} − 1) dx`
     (local `setIntegral_sub_Ioi` + `Complex.cpow_add`), with
     `‖x^{it} − 1‖ ≤ |t · log x|` (`Real.norm_exp_I_mul_ofReal_sub_one_le` +
     `Complex.cpow_def_of_ne_zero`), split at 1:
     - `(0,1]`: `−log x ≤ 2 x^(−1/2)` (from `log u ≤ u − 1` at `u = x^(−1/2)`), so the
       integrand is majorized by `|t| · 2 x^(σ−1/2)`, whose integral over `(0,1]` is
       `|t| · 2/(σ + 1/2) ≤ 4|t|` (`integral_rpow`);
     - `(1,∞)`: `x^σ log x ≤ x²` and `∫₀^∞ x² e^{-x} = Γ 3 = 2`, giving `≤ 2|t|`.
  C. Recurrence `Γ(s+1) = s Γ(s)` (`Complex.Gamma_add_one`):
     `‖Γ s‖ ≥ (7/12 − 9/50)/‖s‖ ≥ (121/300)/(2001/2000) > 2/5`.

No RH claim: a pure estimate for the complex Gamma function on a compact band.
-/

open Set Real Complex Filter MeasureTheory Topology

noncomputable section

namespace OnlineZetaGammaLower

/-- The norm of a set integral is bounded by the set integral of the norm.
Proved via whole-space indicator integrals. -/
lemma norm_setIntegral_le_setIntegral_norm (F : ℝ → ℂ) {s : Set ℝ} (hs : MeasurableSet s) :
    ‖∫ x in s, F x‖ ≤ ∫ x in s, ‖F x‖ := by
  have h1 : ‖∫ x, s.indicator F x‖ ≤ ∫ x, ‖s.indicator F x‖ :=
    norm_integral_le_integral_norm (s.indicator F)
  rw [integral_indicator hs] at h1
  have h2 : ∫ x, ‖s.indicator F x‖ = ∫ x in s, ‖F x‖ := by
    rw [← integral_indicator hs]
    congr 1
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [h2] at h1
  exact h1

/-- Pointwise bound: for `0 < x` and `1 ≤ a`, `x^a * (-log x) ≤ exp(-1) / a`.
Key step: `u ≤ exp (u - 1)` applied at `u = -a log x`, so
`x^a (-log x) = (1/a) * u * exp(-u) ≤ (1/a) * exp(-1)`. -/
lemma rpow_mul_log_neg_le (x a : ℝ) (hx0 : 0 < x) (ha : 1 ≤ a) :
    x ^ a * (-Real.log x) ≤ Real.exp (-1) / a := by
  set u := -(a * Real.log x) with hu_def
  have hkey : ∀ v : ℝ, v * Real.exp (-v) ≤ Real.exp (-1) := by
    intro v
    have h := Real.add_one_le_exp (v - 1)
    calc v * Real.exp (-v) ≤ Real.exp (v - 1) * Real.exp (-v) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (-1) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hxeq : x ^ a = Real.exp (-u) := by
    rw [hu_def, neg_neg, ← Real.exp_log (Real.rpow_pos_of_pos hx0 a), Real.log_rpow hx0]
  have ha' : (a:ℝ) ≠ 0 := by linarith
  calc x ^ a * (-Real.log x)
      = (1 / a) * (u * Real.exp (-u)) := by
        rw [hxeq, hu_def]
        field_simp
        try ring
    _ ≤ (1 / a) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_left (hkey u) (one_div_nonneg.mpr (by linarith))
    _ = Real.exp (-1) / a := by ring

/-- Complex pointwise bound: `‖(x:ℂ)^(t*I) - 1‖ ≤ |t * log x|` for `0 < x`. -/
lemma norm_cpow_I_sub_one_le (x t : ℝ) (hx : 0 < x) :
    ‖(x:ℂ)^((t:ℂ)*I) - 1‖ ≤ |t * Real.log x| := by
  have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le]
  -- goal: ‖exp((Real.log x : ℂ) * ((t:ℂ)*I)) - 1‖ ≤ |t * Real.log x|
  have harg : (Real.log x : ℂ) * ((t:ℂ)*I) = I * ((t * Real.log x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * Real.log x)
  rwa [Real.norm_eq_abs] at h

/-- Cubic alternating lower bound for `exp (-t)` on `t ≥ 0`:
`1 - t + t²/2 - t³/6 ≤ exp (-t)`.
Via the MVT applied to `R s = (1 - s + s²/2 - s³/6) * exp s`:
`R' s = -s³ exp s / 6 ≤ 0` and `R 0 = 1`, so `R t ≤ 1`; divide by `exp t > 0`. -/
lemma exp_neg_ge_cubic (t : ℝ) (ht : 0 ≤ t) :
    1 - t + t^2/2 - t^3/6 ≤ Real.exp (-t) := by
  have hR : ∀ s : ℝ, HasDerivAt (fun u : ℝ => (1 - u + u^2/2 - u^3/6) * Real.exp u)
      ((-s^3/6) * Real.exp s) s := by
    intro s
    have c2 : HasDerivAt (fun u : ℝ => u^2/2) s s := by
      have h := (hasDerivAt_pow 2 s).div_const (2:ℝ)
      convert h using 1
      all_goals first
        | rfl
        | (rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]; field_simp; ring)
    have c3 : HasDerivAt (fun u : ℝ => u^3/6) (s^2/2) s := by
      have h := (hasDerivAt_pow 3 s).div_const (6:ℝ)
      convert h using 1
      all_goals first
        | rfl
        | (rw [show (3:ℕ) - 1 = 2 from rfl]; field_simp; ring)
    have h1 : HasDerivAt (fun u : ℝ => (1:ℝ) - u + u^2/2 - u^3/6) (0 - 1 + s - s^2/2) s :=
      ((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id' s) |>.add c2 |>.sub c3)
    convert h1.mul (Real.hasDerivAt_exp s) using 1
    all_goals first
      | rfl
      | ring
  have hRle : (1 - t + t^2/2 - t^3/6) * Real.exp t ≤ 1 := by
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hanti : AntitoneOn (fun u : ℝ => (1 - u + u^2/2 - u^3/6) * Real.exp u) (Icc 0 t) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) t)
          ((continuousOn_const.sub continuousOn_id |>.add ((continuousOn_id.pow 2).div_const 2)
            |>.sub ((continuousOn_id.pow 3).div_const 6)).mul Real.continuous_exp.continuousOn)
          (fun x _ => (hR x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Icc] at hx
            rw [(hR x).deriv]
            refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos x).le
            have h3 := pow_pos hx.1 3
            linarith)
      have h0 := hanti (show (0:ℝ) ∈ Icc 0 t from ⟨by linarith, by linarith⟩)
        (show t ∈ Icc 0 t from ⟨by linarith, le_rfl⟩) (by linarith)
      simp only [] at h0
      norm_num [Real.exp_zero] at h0
      linarith
  calc 1 - t + t^2/2 - t^3/6 ≤ 1 / Real.exp t := by
        rw [le_div_iff₀ (Real.exp_pos t)]
        exact hRle
    _ = Real.exp (-t) := by rw [Real.exp_neg, one_div]

/-- The cubic-weighted rpow integral on `(0,1]`, computed by a single FTC pass with
antiderivative `F y = y^a/a - y^(a+1)/(a+1) + y^(a+2)/(2(a+2)) - y^(a+3)/(6(a+3))`. -/
lemma integral_cubic_rpow_Ioc (a : ℝ) (ha : 1 ≤ a) :
    ∫ x in Ioc (0:ℝ) 1, (1 - x + x^2/2 - x^3/6) * x^(a-1)
      = 1/a - 1/(a+1) + 1/(2*(a+2)) - 1/(6*(a+3)) := by
  have hfcubic : ContinuousOn (fun x : ℝ => (1 - x + x^2/2 - x^3/6) * x^(a-1))
      (uIcc (0:ℝ) 1) :=
    ((continuousOn_const.sub continuousOn_id |>.add ((continuousOn_id.pow 2).div_const 2)
      |>.sub ((continuousOn_id.pow 3).div_const 6))).mul
      (continuousOn_id.rpow_const (p := a-1) (fun _ _ => Or.inr (by linarith)))
  have hintIcc : IntervalIntegrable (fun x : ℝ => (1 - x + x^2/2 - x^3/6) * x^(a-1)) volume 0 1 :=
    hfcubic.intervalIntegrable
  have hF : ∀ y ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun z : ℝ => z^a/a - z^(a+1)/(a+1) + z^(a+2)/(2*(a+2)) - z^(a+3)/(6*(a+3)))
        ((1 - y + y^2/2 - y^3/6) * y^(a-1)) y := by
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    have hy0 : 0 ≤ y := hy.1
    have hd1 : HasDerivAt (fun z : ℝ => z^a/a) (a * y^(a-1) / a) y :=
      (hasDerivAt_rpow_const (x := y) (p := a) (Or.inr ha)).div_const a
    have hd2 : HasDerivAt (fun z : ℝ => z^(a+1)/(a+1)) ((a+1) * y^(a+1-1) / (a+1)) y :=
      (hasDerivAt_rpow_const (x := y) (p := a+1) (Or.inr (by linarith))).div_const (a+1)
    have hd3 : HasDerivAt (fun z : ℝ => z^(a+2)/(2*(a+2))) ((a+2) * y^(a+2-1) / (2*(a+2))) y :=
      (hasDerivAt_rpow_const (x := y) (p := a+2) (Or.inr (by linarith))).div_const (2*(a+2))
    have hd4 : HasDerivAt (fun z : ℝ => z^(a+3)/(6*(a+3))) ((a+3) * y^(a+3-1) / (6*(a+3))) y :=
      (hasDerivAt_rpow_const (x := y) (p := a+3) (Or.inr (by linarith))).div_const (6*(a+3))
    have hsum : HasDerivAt
        (fun z : ℝ => z^a/a - z^(a+1)/(a+1) + z^(a+2)/(2*(a+2)) - z^(a+3)/(6*(a+3)))
        (a * y^(a-1)/a - (a+1) * y^(a+1-1)/(a+1)
          + (a+2) * y^(a+2-1)/(2*(a+2)) - (a+3) * y^(a+3-1)/(6*(a+3))) y :=
      ((hd1.sub hd2).add hd3).sub hd4
    have ha1 : (a:ℝ) ≠ 0 := by linarith
    have ha2 : (a+1:ℝ) ≠ 0 := by linarith
    have ha3 : (2*(a+2):ℝ) ≠ 0 := by positivity
    have ha4 : (6*(a+3):ℝ) ≠ 0 := by positivity
    have heq : (1 - y + y^2/2 - y^3/6) * y^(a-1)
        = a * y^(a-1)/a - (a+1) * y^(a+1-1)/(a+1)
          + (a+2) * y^(a+2-1)/(2*(a+2)) - (a+3) * y^(a+3-1)/(6*(a+3)) := by
      by_cases hy0' : y = 0
      · subst hy0'
        rw [Real.zero_rpow (show (a+1-1:ℝ) ≠ 0 by linarith),
          Real.zero_rpow (show (a+2-1:ℝ) ≠ 0 by linarith),
          Real.zero_rpow (show (a+3-1:ℝ) ≠ 0 by linarith)]
        field_simp
        try ring
      · have hyp : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy0')
        have e1 : y^(a+1-1) = y * y^(a-1) := by
          rw [show a+1-1 = (a-1) + 1 by ring, Real.rpow_add hyp, Real.rpow_one]
          ring
        have e2 : y^(a+2-1) = y * y * y^(a-1) := by
          rw [show a+2-1 = (a-1) + (2:ℝ) by ring, Real.rpow_add hyp, Real.rpow_two, pow_two]
          ring
        have e3 : y^(a+3-1) = y * y * y * y^(a-1) := by
          rw [show a+3-1 = (a-1) + (3:ℝ) by ring, Real.rpow_add hyp]
          have h2 : y^(3:ℝ) = y * y * y := by
            rw [show (3:ℝ) = (2:ℝ) + 1 by norm_num, Real.rpow_add hyp, Real.rpow_one,
              Real.rpow_two, pow_two]
          rw [h2]
          ring
        rw [e1, e2, e3]
        field_simp
        try ring
    rw [heq]
    exact hsum
  have hftc : ∫ x in (0:ℝ)..1, (1 - x + x^2/2 - x^3/6) * x^(a-1)
      = 1/a - 1/(a+1) + 1/(2*(a+2)) - 1/(6*(a+3)) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hintIcc
    simp only [Real.one_rpow, Real.zero_rpow (show a ≠ 0 by linarith),
      Real.zero_rpow (show a+1 ≠ 0 by linarith), Real.zero_rpow (show a+2 ≠ 0 by linarith),
      Real.zero_rpow (show a+3 ≠ 0 by linarith), zero_div, add_zero, sub_zero] at h1
    exact h1
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact hftc

lemma cubic_rpow_integrableOn_Ioc (a : ℝ) (ha : 0 ≤ a - 1) :
    IntegrableOn (fun x : ℝ => (1 - x + x^2/2 - x^3/6) * x^(a-1)) (Ioc (0:ℝ) 1) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
    (((continuousOn_const.sub continuousOn_id |>.add ((continuousOn_id.pow 2).div_const 2)
      |>.sub ((continuousOn_id.pow 3).div_const 6))).mul
      (continuousOn_id.rpow_const (p := a-1) (fun _ _ => Or.inr ha))).intervalIntegrable)

/-- The rational lower bound `1/a - 1/(a+1) + 1/(2(a+2)) - 1/(6(a+3)) ≥ 1/4` for `1 ≤ a ≤ 2`:
the numerator factors as `24 + (2-a)(6a³+40a²+86a+60) ≥ 24`. -/
lemma cubic_value_ge_quarter {a : ℝ} (h1 : 1 ≤ a) (h2 : a ≤ 2) :
    (1:ℝ)/a - 1/(a+1) + 1/(2*(a+2)) - 1/(6*(a+3)) ≥ 1/4 := by
  have hD : (0:ℝ) < 24*a*(a+1)*(a+2)*(a+3) := by positivity
  have hkey : (1:ℝ)/a - 1/(a+1) + 1/(2*(a+2)) - 1/(6*(a+3)) - 1/4
      = (-6*a^4 - 28*a^3 - 6*a^2 + 112*a + 144) / (24*a*(a+1)*(a+2)*(a+3)) := by
    field_simp
    ring
  have hN : (-6*a^4 - 28*a^3 - 6*a^2 + 112*a + 144 : ℝ)
      = 24 + (2-a)*(6*a^3+40*a^2+86*a+60) := by ring
  rw [ge_iff_le, ← sub_nonneg, hkey]
  refine div_nonneg ?_ hD.le
  rw [hN]
  have h3 : (0:ℝ) ≤ (2-a)*(6*a^3+40*a^2+86*a+60) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- Part A: `Real.Gamma a ≥ 7/12` for `1 ≤ a ≤ 2`. -/
theorem real_Gamma_ge_seven_twelfths {a : ℝ} (h1 : 1 ≤ a) (h2 : a ≤ 2) :
    Real.Gamma a ≥ 7/12 := by
  have ha0 : 0 < a := by linarith
  -- piece 1: on (0,1], ∫ exp(-x) x^{a-1} ≥ 1/4
  have hpiece1 : ∫ x in Ioc (0:ℝ) 1, Real.exp (-x) * x^(a-1) ≥ 1/4 := by
    have hbnd : ∫ x in Ioc (0:ℝ) 1, (1 - x + x^2/2 - x^3/6) * x^(a-1)
        ≤ ∫ x in Ioc (0:ℝ) 1, Real.exp (-x) * x^(a-1) :=
      setIntegral_mono_on (hf := cubic_rpow_integrableOn_Ioc a (by linarith))
        (hg := (Real.GammaIntegral_convergent ha0).mono_set
          (fun x hx => hx.1 : Ioc (0:ℝ) 1 ⊆ Ioi 0))
        measurableSet_Ioc
        (fun x hx => mul_le_mul_of_nonneg_right (exp_neg_ge_cubic x hx.1.le)
          (Real.rpow_nonneg hx.1.le _))
    have hval := integral_cubic_rpow_Ioc a h1
    have hpoly := cubic_value_ge_quarter h1 h2
    linarith
  -- piece 2: on (1,∞), ∫ exp(-x) x^{a-1} ≥ exp(-1) ≥ 1/3
  have hexpI : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi (1:ℝ)) := by
    have h := (Real.GammaIntegral_convergent (by norm_num : (0:ℝ) < 1)).mono_set
      (Ioi_subset_Ioi zero_le_one)
    simp only [show (1:ℝ) - 1 = 0 by norm_num, Real.rpow_zero, mul_one] at h
    exact h
  have h3 : Real.exp (-1) ≥ 1/3 := by
    calc Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≥ (3:ℝ)⁻¹ := by
          simpa [one_div] using
            one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
      _ = 1/3 := by norm_num
  have hpiece2 : ∫ x in Ioi (1:ℝ), Real.exp (-x) * x^(a-1) ≥ Real.exp (-1) := by
    have hbnd : ∫ x in Ioi (1:ℝ), Real.exp (-x)
        ≤ ∫ x in Ioi (1:ℝ), Real.exp (-x) * x^(a-1) :=
      setIntegral_mono_on (hf := hexpI)
        (hg := (Real.GammaIntegral_convergent ha0).mono_set (Ioi_subset_Ioi zero_le_one))
        measurableSet_Ioi
        (fun x hx => by
          have h1 : (1:ℝ) ≤ x^(a-1) := Real.one_le_rpow hx.le (by linarith)
          calc Real.exp (-x) = Real.exp (-x) * 1 := (mul_one _).symm
            _ ≤ Real.exp (-x) * x^(a-1) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    have hint : ∫ x in Ioi (1:ℝ), Real.exp (-x) = Real.exp (-1) := integral_exp_neg_Ioi 1
    linarith
  -- recombine over (0,1] ∪ (1,∞) = (0,∞)
  calc (7:ℝ)/12 = 1/4 + 1/3 := by norm_num
    _ ≤ 1/4 + Real.exp (-1) := by linarith
    _ ≤ (∫ x in Ioc (0:ℝ) 1, Real.exp (-x) * x^(a-1))
        + (∫ x in Ioi (1:ℝ), Real.exp (-x) * x^(a-1)) := add_le_add hpiece1 hpiece2
    _ = ∫ x in Ioi (0:ℝ), Real.exp (-x) * x^(a-1) := by
        have huni : Ioc (0:ℝ) 1 ∪ Ioi (1:ℝ) = Ioi (0:ℝ) :=
          Ioc_union_Ioi_eq_Ioi (by norm_num)
        have hdisj : Disjoint (Ioc (0:ℝ) 1) (Ioi (1:ℝ)) := Set.Ioc_disjoint_Ioi_same
        rw [← huni]
        exact (setIntegral_union hdisj measurableSet_Ioi
          ((Real.GammaIntegral_convergent ha0).mono_set (fun x hx => hx.1))
          ((Real.GammaIntegral_convergent ha0).mono_set (Ioi_subset_Ioi zero_le_one))).symm
    _ = Real.Gamma a := (Real.Gamma_eq_integral ha0).symm

/-- Pointwise majorant on `(0,1]`: the integrand norm is at most
`|t| * (2 * x^(σ - 1/2))`, via `‖x^{it} − 1‖ ≤ |t · log x|` and
`−log x ≤ 2 x^(−1/2)` (from `log u ≤ u − 1` at `u = x^(−1/2)`). -/
lemma pointwise_maj_le {σ t x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1)‖
      ≤ |t| * (2 * x^(σ - (1:ℝ)/2)) := by
  have hx0 : 0 < x := hx.1
  have hlog : Real.log x ≤ 0 := by linarith [Real.log_le_sub_one_of_pos hx0, hx.2]
  have hlogb : -Real.log x ≤ 2 * x^(-(1:ℝ)/2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (-(1:ℝ)/2))
    rw [Real.log_rpow hx0] at h1
    linarith
  calc ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1)‖
      = Real.exp (-x) * x^σ * ‖(x:ℂ)^((t:ℂ)*I) - 1‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos hx0,
          Complex.ofReal_re]
    _ ≤ Real.exp (-x) * x^σ * |t * Real.log x| := by
        gcongr
        exact norm_cpow_I_sub_one_le x t hx0
    _ = Real.exp (-x) * |t| * (x^σ * (-Real.log x)) := by
        rw [abs_mul, abs_of_nonpos hlog]
        ring
    _ ≤ 1 * |t| * (x^σ * (2 * x^(-(1:ℝ)/2))) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith))
            (abs_nonneg t))
          (mul_le_mul_of_nonneg_left hlogb (Real.rpow_nonneg hx0.le _))
          (mul_nonneg (Real.rpow_nonneg hx0.le _) (by linarith))
          (by positivity)
    _ = |t| * (2 * x^(σ - (1:ℝ)/2)) := by
        have h3 : x^σ * (2 * x^(-(1:ℝ)/2)) = 2 * (x^σ * x^(-(1:ℝ)/2)) := by ring
        rw [h3, ← Real.rpow_add hx0, show σ + -(1:ℝ)/2 = σ - (1:ℝ)/2 by ring]
        ring

/-- Pointwise bound on `(1,∞)`: the integrand norm is at most `|t| * (exp(-x) * x^2)`. -/
lemma bound2 (σ t x : ℝ) (hσ1 : σ ≤ 1) (hx : x ∈ Ioi (1 : ℝ)) :
    ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1)‖
      ≤ |t| * (Real.exp (-x) * x^2) := by
  have hx1 : 1 ≤ x := hx.le
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlg : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  calc ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1)‖
      = Real.exp (-x) * x^σ * ‖(x:ℂ)^((t:ℂ)*I) - 1‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos hx0,
          Complex.ofReal_re]
    _ ≤ Real.exp (-x) * x^σ * |t * Real.log x| := by
        gcongr
        exact norm_cpow_I_sub_one_le x t hx0
    _ = Real.exp (-x) * |t| * (x^σ * Real.log x) := by
        rw [abs_mul, abs_of_nonneg hlog]
        ring
    _ ≤ Real.exp (-x) * |t| * (x * x) := by
        have hrw : x^σ ≤ x := by
          have h1 := Real.rpow_le_rpow_of_exponent_le hx1 hσ1
          rwa [Real.rpow_one] at h1
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul hrw hlg (Real.log_nonneg hx1) (by linarith)) ?_
        positivity
    _ = |t| * (Real.exp (-x) * x^2) := by ring

/-- `setIntegral_sub` for the `Ioi (0:ℝ)` Gamma-integral pieces — the pinned Mathlib
has no `setIntegral_sub`; this is the local bridge via whole-space indicator
integrals (`integral_indicator` + `integral_sub`). -/
lemma setIntegral_sub_Ioi {F G : ℝ → ℂ}
    (hF : IntegrableOn F (Ioi (0 : ℝ))) (hG : IntegrableOn G (Ioi (0 : ℝ))) :
    (∫ x in Ioi (0:ℝ), F x) - ∫ x in Ioi (0:ℝ), G x = ∫ x in Ioi (0:ℝ), (F x - G x) :=
  (integral_sub hF hG).symm

/-- Part B: for `0 < σ ≤ 1` and `|t| ≤ 3 / 100`,
`‖Γ((σ+1) + t·I) − Γ(σ+1)‖ ≤ 9/50`. -/
theorem norm_Gamma_add_it_sub_real_Gamma_le {σ t : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (ht : |t| ≤ 3 / 100) :
    ‖Complex.Gamma (((σ+1:ℝ):ℂ) + (t:ℂ)*I) - (Real.Gamma (σ+1) : ℂ)‖ ≤ 9/50 := by
  have hwre : (((σ+1:ℝ):ℂ) + (t:ℂ)*I : ℂ).re = σ + 1 := by simp
  have hw0 : 0 < (((σ+1:ℝ):ℂ) + (t:ℂ)*I : ℂ).re := by rw [hwre]; linarith
  have hwre2' : 0 < ((σ+1:ℝ):ℂ).re := by
    simp only [Complex.ofReal_re]
    linarith
  -- integral representations
  have hGw : Complex.Gamma (((σ+1:ℝ):ℂ) + (t:ℂ)*I)
      = ∫ x in Ioi (0:ℝ), ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) + (t:ℂ)*I - 1) := by
    rw [Complex.Gamma_eq_integral hw0]
    rfl
  have hGr : Complex.Gamma ((σ+1:ℝ):ℂ)
      = ∫ x in Ioi (0:ℝ), ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) - 1) := by
    rw [Complex.Gamma_eq_integral hwre2']
    rfl
  rw [← Complex.Gamma_ofReal (σ+1), hGw, hGr,
    setIntegral_sub_Ioi
      (Complex.GammaIntegral_convergent hw0)
      (Complex.GammaIntegral_convergent hwre2')]
  -- congruence to product form
  have heq : ∀ x ∈ Ioi (0:ℝ),
      ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) + (t:ℂ)*I - 1)
        - ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) - 1)
      = ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1) := by
    intro x hx
    have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have h1 : ((σ+1:ℝ):ℂ) + (t:ℂ)*I - 1 = (σ:ℂ) + (t:ℂ)*I := by push_cast; ring
    have h2 : ((σ+1:ℝ):ℂ) - 1 = (σ:ℂ) := by push_cast; ring
    rw [h1, h2, Complex.cpow_add _ _ hx0]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  -- majorant integrability on (0,1] via `integral_rpow`
  have hmaj : IntegrableOn (fun x : ℝ => |t| * (2 * x^(σ - (1:ℝ)/2))) (Ioc (0:ℝ) 1) := by
    have h1 : IntervalIntegrable (fun x : ℝ => x^(σ - (1:ℝ)/2)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : IntegrableOn (fun x : ℝ => x^(σ - (1:ℝ)/2)) (Ioc (0:ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h1
    have h3 : Integrable (fun x : ℝ => 2 * x^(σ - (1:ℝ)/2))
        (volume.restrict (Ioc (0:ℝ) 1)) := Integrable.const_mul h2 2
    exact Integrable.const_mul h3 |t|
  -- integrability of the norm integrand: the product integrand is the difference of the
  -- two Gamma integrands (hence integrable on `Ioi 0`), so its norm is integrable too
  have hGint : IntegrableOn (fun x => ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
      * ((x:ℂ)^((t:ℂ)*I) - 1)) (Ioi (0:ℝ)) := by
    have hsub : IntegrableOn
        (fun x => ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) + (t:ℂ)*I - 1)
          - ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) - 1)) (Ioi (0:ℝ)) :=
      (Complex.GammaIntegral_convergent hw0).sub
        (Complex.GammaIntegral_convergent hwre2')
    have hae : (fun x => ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) + (t:ℂ)*I - 1)
          - ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ) ^ (((σ+1:ℝ):ℂ) - 1))
        =ᵐ[volume.restrict (Ioi (0:ℝ))]
        (fun x => ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1)) :=
      (ae_restrict_mem measurableSet_Ioi).mono (fun x hx => heq x hx)
    exact Integrable.congr hsub hae
  have hnormG : IntegrableOn (fun x => ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
      * ((x:ℂ)^((t:ℂ)*I) - 1)‖) (Ioi (0:ℝ)) :=
    Integrable.norm hGint
  have hint1 : IntegrableOn
      (fun x => ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1)‖)
      (Ioc (0:ℝ) 1) := hnormG.mono_set (fun x hx => hx.1)
  have hgam3on0 : IntegrableOn (fun x : ℝ => |t| * (Real.exp (-x) * x^2)) (Ioi (0:ℝ)) := by
    have h := Real.GammaIntegral_convergent (by norm_num : (0:ℝ) < 3)
    simp only [show (3:ℝ) - 1 = 2 by norm_num, Real.rpow_two] at h
    have h' : Integrable (fun x : ℝ => Real.exp (-x) * x^2)
        (volume.restrict (Ioi (0:ℝ))) := h
    exact h'.const_mul |t|
  have hint2 : IntegrableOn
      (fun x => ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1)‖)
      (Ioi (1:ℝ)) := hnormG.mono_set (Ioi_subset_Ioi zero_le_one)
  -- split the norm integral over (0,1] ∪ (1,∞)
  have hsplit : ∫ x in Ioi (0:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
        * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ∂volume
      = ∫ x in Ioc (0:ℝ) 1, ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ∂volume
        + ∫ x in Ioi (1:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ∂volume := by
    have huni : Ioc (0:ℝ) 1 ∪ Ioi (1:ℝ) = Ioi (0:ℝ) := Ioc_union_Ioi_eq_Ioi (by norm_num)
    have hdisj : Disjoint (Ioc (0:ℝ) 1) (Ioi (1:ℝ)) := Set.Ioc_disjoint_Ioi_same
    rw [← huni]
    exact setIntegral_union hdisj measurableSet_Ioi hint1 hint2
  -- piece 1: majorant integral via `integral_rpow`
  have hval1 : ∫ x in (0:ℝ)..1, x^(σ - (1:ℝ)/2) = 1 / (σ + (1:ℝ)/2) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < σ - (1:ℝ)/2)),
      Real.one_rpow, Real.zero_rpow (show (σ:ℝ) - (1:ℝ)/2 + 1 ≠ 0 by linarith)]
    rw [div_eq_div_iff (show (σ:ℝ) - 1/2 + 1 ≠ 0 by linarith)
      (show (σ:ℝ) + 1/2 ≠ 0 by linarith)]
    ring
  have piece1 : ∫ x in Ioc (0:ℝ) 1, ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
      * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ≤ 4 * |t| := by
    calc ∫ x in Ioc (0:ℝ) 1, ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖
        ≤ ∫ x in Ioc (0:ℝ) 1, (|t| * (2 * x^(σ - (1:ℝ)/2)) : ℝ) :=
          setIntegral_mono_on (hf := hint1) (hg := hmaj) measurableSet_Ioc
            (fun x hx => pointwise_maj_le hx)
      _ = |t| * (2 * (1 / (σ + (1:ℝ)/2))) := by
          rw [integral_const_mul, integral_const_mul,
            ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), hval1]
      _ ≤ 4 * |t| := by
          have h8 : (0:ℝ) < σ + 1/2 := by linarith
          have h9 : (2:ℝ) * (1 / (σ + 1/2)) ≤ 4 := by
            rw [mul_one_div, div_le_iff₀ h8]
            linarith
          have h10 : |t| * (2 * (1 / (σ + (1:ℝ)/2))) ≤ |t| * 4 :=
            mul_le_mul_of_nonneg_left h9 (abs_nonneg t)
          linarith
  -- piece 2
  have hgam3val : ∫ x in Ioi (0:ℝ), Real.exp (-x) * x^2 = 2 := by
    have h := Real.Gamma_eq_integral (by norm_num : (0:ℝ) < 3)
    simp only [show (3:ℝ) - 1 = 2 by norm_num, Real.rpow_two] at h
    have h2 : Real.Gamma 3 = 2 := by
      have h3 : (3:ℝ) = (2:ℕ) + 1 := by norm_num
      rw [h3, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [← h]
    exact h2
  have piece2 : ∫ x in Ioi (1:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
      * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ≤ 2*|t| := by
    calc ∫ x in Ioi (1:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖
        ≤ ∫ x in Ioi (1:ℝ), |t| * (Real.exp (-x) * x^2) :=
          setIntegral_mono_on (hf := hint2)
            (hg := hgam3on0.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi
            (fun x hx => bound2 σ t x hσ1 hx)
      _ ≤ ∫ x in Ioi (0:ℝ), |t| * (Real.exp (-x) * x^2) :=
          setIntegral_mono_set hgam3on0
            (Filter.Eventually.of_forall (fun x =>
              mul_nonneg (abs_nonneg t)
                (mul_nonneg (Real.exp_pos (-x)).le (sq_nonneg x))))
            ((Filter.Eventually.of_forall (fun x hx => Ioi_subset_Ioi zero_le_one hx))
              : ∀ᵐ x ∂volume, x ∈ Ioi (1:ℝ) → x ∈ Ioi (0:ℝ))
      _ = |t| * ∫ x in Ioi (0:ℝ), Real.exp (-x) * x^2 := by
          rw [integral_const_mul]
      _ = |t| * 2 := by rw [hgam3val]
      _ = 2*|t| := by ring
  -- assemble
  calc ‖∫ x in Ioi (0:ℝ), ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
        * ((x:ℂ)^((t:ℂ)*I) - 1)‖
      ≤ ∫ x in Ioi (0:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖ :=
        norm_setIntegral_le_setIntegral_norm _ measurableSet_Ioi
    _ = ∫ x in Ioc (0:ℝ) 1, ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ∂volume
        + ∫ x in Ioi (1:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ∂volume := hsplit
    _ ≤ 4*|t| + 2*|t| := add_le_add piece1 piece2
    _ ≤ 9/50 := by
        have h5 : (4:ℝ)*|t| + 2*|t| = 6*|t| := by ring
        rw [h5]
        have h6 : (6:ℝ)*|t| ≤ 6*(3/100) := mul_le_mul_of_nonneg_left ht (by norm_num)
        have h7 : (6:ℝ)*(3/100) ≤ 9/50 := by norm_num
        linarith

/-- Band norm bound: `‖s‖ ≤ 2001/2000` for `0 < s.re ≤ 1`, `|s.im| ≤ 3/100`. -/
lemma norm_le_two_thousand_one {s : ℂ} (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1)
    (ht : |s.im| ≤ 3 / 100) : ‖s‖ ≤ 2001/2000 := by
  have hsq : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg s), Complex.normSq_apply]
    ring
  have h2 : ‖s‖^2 ≤ (2001/2000)^2 := by
    rw [hsq]
    have ht2 : s.im^2 ≤ (3/100)^2 := by
      rw [← sq_abs]
      gcongr
    nlinarith [hσ0, hσ1, ht2]
  nlinarith [h2, norm_nonneg s]

/-- Main theorem of increment 5a: `‖Γ s‖ > 2/5` on the band
`{0 < Re s ≤ 1, |Im s| ≤ 3/100}` — a positive lower bound for the Gamma factor
in the denominator of the eta-transform engine error term
(`OnlineZetaEta6.etaEuler_engine_bound`). -/
theorem norm_Gamma_lower_band {s : ℂ} (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1)
    (ht : |s.im| ≤ 3 / 100) : ‖Complex.Gamma s‖ > 2/5 := by
  -- step 1: Part B at s
  have hB : ‖Complex.Gamma (s + 1) - (Real.Gamma (s.re + 1) : ℂ)‖ ≤ 9/50 := by
    have hse : s + 1 = ((s.re + 1 : ℝ):ℂ) + (s.im:ℂ)*I := by
      apply Complex.ext <;> simp
    have hbt := norm_Gamma_add_it_sub_real_Gamma_le hσ0 hσ1 ht
    rw [hse]
    exact hbt
  -- step 2: Part A at σ+1
  have hA : Real.Gamma (s.re + 1) ≥ 7/12 :=
    real_Gamma_ge_seven_twelfths (by linarith) (by linarith)
  -- step 3: ‖Γ(s+1)‖ ≥ 7/12 - 9/50 = 121/300
  have h3 : ‖Complex.Gamma (s + 1)‖ ≥ 121/300 := by
    have h4 : ‖(Real.Gamma (s.re + 1) : ℂ)‖ = Real.Gamma (s.re + 1) := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : (0:ℝ) ≤ Real.Gamma (s.re + 1))]
    have h5 : ‖(Real.Gamma (s.re + 1) : ℂ)‖ - ‖Complex.Gamma (s + 1)‖
        ≤ ‖(Real.Gamma (s.re + 1) : ℂ) - Complex.Gamma (s + 1)‖ :=
      norm_sub_norm_le _ _
    have h6 : ‖(Real.Gamma (s.re + 1) : ℂ) - Complex.Gamma (s + 1)‖
        = ‖Complex.Gamma (s + 1) - (Real.Gamma (s.re + 1) : ℂ)‖ :=
      norm_sub_rev _ _
    linarith
  -- step 4: recurrence Γ(s+1) = s Γ(s)
  have hsne : s ≠ 0 := by
    intro h
    rw [h] at hσ0
    simp at hσ0
  have h7 : Complex.Gamma (s + 1) = s * Complex.Gamma s :=
    Complex.Gamma_add_one s hsne
  have hpos : 0 < ‖s‖ := by
    rw [norm_pos_iff]
    exact hsne
  have h8 : ‖Complex.Gamma s‖ = ‖Complex.Gamma (s + 1)‖ / ‖s‖ := by
    rw [h7, norm_mul]
    field_simp
  -- step 5: ‖s‖ ≤ 2001/2000
  have h9 : ‖s‖ ≤ 2001/2000 := norm_le_two_thousand_one hσ0 hσ1 ht
  -- step 6: chain
  have h11 : (121/300:ℝ) / (2001/2000) ≤ (121/300) / ‖s‖ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h12 := one_div_le_one_div_of_le hpos h9
    simpa [one_div] using h12
  have h13 : (121/300:ℝ) / ‖s‖ ≤ ‖Complex.Gamma (s + 1)‖ / ‖s‖ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hpos.le)
  have h10 : ‖Complex.Gamma s‖ ≥ (121/300) / (2001/2000) := by
    rw [h8]
    linarith
  -- step 7: numeric finish
  have h14 : (2:ℝ)/5 < (121/300) / (2001/2000) := by norm_num
  linarith

end OnlineZetaGammaLower
end
