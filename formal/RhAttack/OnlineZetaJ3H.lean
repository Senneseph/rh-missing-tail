/-
OnlineZetaJ3H — D14: the J3 analytic-continuation `h` machinery.

Part of the J3 quadrature pipeline (docs/ONLINE-FORMALIZATION-SCOPE.md,
"J3 instantiation plan").  The quadrature integrand is `g(t) = log‖ffun(z(t))‖`
on the real circle `z(t) = C + R·e^{it}`; its analytic continuation is
`h(t) = ffun(z(t))·ffun(w(t))`, where the reflected circle `w` satisfies
`w(t) = conj(z(t))` on the real axis.  This module establishes the
algebraic foundation of `h`:

  * `ffun_conj`       — conjugate symmetry `ffun (s̄) = conj (ffun s)`;
  * `circleZ`, `circleW`, `hfun` — circle, reflection, and `h`;
  * `circleZ_periodic`, `circleW_periodic`, `hfun_periodic` — 2π-periodicity;
  * `circleW_eq_conj_circleZ`, `hfun_eq_norm_sq` — on the real axis
    `w = conj z` and `h = ‖ffun‖²`;
  * `hfun_analyticAt`, `hfun_analyticOnNhd` — `h` is entire;
  * `circleW_eq_starRingEnd_circleZ`, `hfun_ne_zero_of_mem_strip` — strip zero-freeness;
  * `norm_circleZ_sub_C`, `circleZ_norm_mem_annulus_of_alpha`, `alphaStrip`,
    `hfun_ne_zero_on_strip` — the numeric α-annulus containment and the
    zero-freeness it yields at the fixed half-width `α₀ = 1/250`.

The structural zero-freeness reduces `h ≠ 0` on the strip `|Im t| < α` to the
α-annulus containment `R - 3/100 ≤ ‖circleZ t - C‖ ≤ R + 3/100`.  The numeric
half of that containment is now supplied: at `alphaStrip = 1/250` the two
exponential margins hold by exact rational arithmetic from `R < 71/10`, so `h`
is zero-free on `|Im t| < 1/250`.  No `sorry`, no new axioms.
-/
import RhAttack.OnlineZetaPoleRemoved
import RhAttack.OnlineZetaDiskGeom
import RhAttack.OnlineZetaJ1Annulus

open Complex OnlineZetaPoleRemoved OnlineZetaDiskGeom
open scoped ComplexConjugate

namespace OnlineZetaJ3H

/-- Conjugate symmetry of `ffun`: `ffun (s̄) = conj (ffun s)`.  Off `s = 1` use
`ffun s = (s-1)·ζ s` and `riemannZeta_conj`; at `s = 1` use `ffun 1 = 1`. -/
lemma ffun_conj (s : ℂ) : ffun (starRingEnd ℂ s) = starRingEnd ℂ (ffun s) := by
  by_cases hs : s = 1
  · subst hs; simp [ffun_one]
  · have hs' : starRingEnd ℂ s ≠ 1 := by
      intro h
      apply hs
      have := congrArg (starRingEnd ℂ) h
      simpa using this
    rw [ffun_eq_off_one hs', ffun_eq_off_one hs, map_mul, map_sub, map_one,
      _root_.riemannZeta_conj]

/-- The circle parametrization `z(t) = C + R·e^{it}`. -/
noncomputable def circleZ (t : ℂ) : ℂ := C + (R : ℂ) * exp (I * t)

/-- The reflected circle `w(t) = C̄ + R·e^{-it}`; on the real axis `w t = conj (z t)`. -/
noncomputable def circleW (t : ℂ) : ℂ := starRingEnd ℂ C + (R : ℂ) * exp (-I * t)

/-- The J3 analytic continuation `h(t) = ffun(z(t))·ffun(w(t))`. -/
noncomputable def hfun (t : ℂ) : ℂ := ffun (circleZ t) * ffun (circleW t)

lemma circleZ_periodic (t : ℂ) : circleZ (t + (2 * Real.pi : ℂ)) = circleZ t := by
  simp only [circleZ]
  have hexp : exp (I * (t + (2 * Real.pi : ℂ))) = exp (I * t) := by
    rw [show (I : ℂ) * (t + (2 * Real.pi : ℂ)) = I * t + (2 * Real.pi : ℂ) * I by ring]
    rw [exp_add]
    have hone : exp ((2 * Real.pi : ℂ) * I) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨1, ?_⟩
      push_cast
      ring
    rw [hone, mul_one]
  rw [hexp]

lemma circleW_periodic (t : ℂ) : circleW (t + (2 * Real.pi : ℂ)) = circleW t := by
  simp only [circleW]
  have hexp : exp (-I * (t + (2 * Real.pi : ℂ))) = exp (-I * t) := by
    rw [show (-I : ℂ) * (t + (2 * Real.pi : ℂ)) = -I * t + (2 * Real.pi : ℂ) * (-I) by ring]
    rw [exp_add]
    have hone : exp ((2 * Real.pi : ℂ) * (-I)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨-1, ?_⟩
      push_cast
      ring
    rw [hone, mul_one]
  rw [hexp]

lemma hfun_periodic (t : ℂ) : hfun (t + (2 * Real.pi : ℂ)) = hfun t := by
  simp only [hfun, circleZ_periodic, circleW_periodic]

/-- `starRingEnd ℂ` is complex conjugation. -/
lemma starRingEnd_eq_conj (x : ℂ) : starRingEnd ℂ x = conj x := by
  rw [starRingEnd_apply, Complex.star_def]

lemma starRingEnd_ofReal (r : ℝ) : starRingEnd ℂ (r : ℂ) = (r : ℂ) := by
  rw [starRingEnd_eq_conj, Complex.conj_ofReal]

lemma starRingEnd_I : starRingEnd ℂ I = -I := by
  rw [starRingEnd_eq_conj, Complex.conj_I]

lemma starRingEnd_exp (z : ℂ) : starRingEnd ℂ (exp z) = exp (starRingEnd ℂ z) := by
  have h1 : starRingEnd ℂ (exp z) = conj (exp z) := starRingEnd_eq_conj _
  have h2 : exp (starRingEnd ℂ z) = exp (conj z) := by rw [starRingEnd_eq_conj]
  rw [h1, h2]
  exact (Complex.exp_conj z).symm

/-- On the real axis the reflected circle is the conjugate of the original. -/
lemma circleW_eq_conj_circleZ (t : ℝ) : circleW (t : ℂ) = starRingEnd ℂ (circleZ (t : ℂ)) := by
  simp only [circleW, circleZ]
  rw [map_add, map_mul, starRingEnd_ofReal, starRingEnd_exp, map_mul, starRingEnd_I,
    starRingEnd_ofReal]

/-- The real-axis identity: `h(t) = ‖ffun(z(t))‖²` for real `t`. -/
lemma hfun_eq_norm_sq (t : ℝ) : hfun (t : ℂ) = (‖ffun (circleZ (t : ℂ))‖ ^ 2 : ℂ) := by
  simp only [hfun]
  rw [circleW_eq_conj_circleZ, ffun_conj, starRingEnd_eq_conj, Complex.mul_conj']

/-- `ffun` is entire: analytic at every point. -/
lemma ffun_analyticAt (s : ℂ) : AnalyticAt ℂ ffun s :=
  ffun_analyticOnNhd Set.univ s (Set.mem_univ s)

/-- The complex exponential is analytic. -/
lemma analyticAt_cexp (x : ℂ) : AnalyticAt ℂ exp x := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.exp_analytic x

/-- `circleZ` is analytic (entire). -/
lemma circleZ_analyticAt (t : ℂ) : AnalyticAt ℂ circleZ t := by
  have hI : AnalyticAt ℂ (fun s : ℂ => I * s) t :=
    (analyticAt_const (v := I)).mul analyticAt_id
  have hexp : AnalyticAt ℂ (fun s : ℂ => exp (I * s)) t :=
    (analyticAt_cexp (I * t)).comp hI
  have hmul : AnalyticAt ℂ (fun s : ℂ => (R : ℂ) * exp (I * s)) t :=
    analyticAt_const.mul hexp
  have hall : AnalyticAt ℂ (fun s : ℂ => C + (R : ℂ) * exp (I * s)) t :=
    analyticAt_const.add hmul
  have e : circleZ = fun s : ℂ => C + (R : ℂ) * exp (I * s) := rfl
  rw [e]; exact hall

/-- `circleW` is analytic (entire). -/
lemma circleW_analyticAt (t : ℂ) : AnalyticAt ℂ circleW t := by
  have hI : AnalyticAt ℂ (fun s : ℂ => -I * s) t :=
    (analyticAt_const (v := -I)).mul analyticAt_id
  have hexp : AnalyticAt ℂ (fun s : ℂ => exp (-I * s)) t :=
    (analyticAt_cexp (-I * t)).comp hI
  have hmul : AnalyticAt ℂ (fun s : ℂ => (R : ℂ) * exp (-I * s)) t :=
    analyticAt_const.mul hexp
  have hall : AnalyticAt ℂ (fun s : ℂ => starRingEnd ℂ C + (R : ℂ) * exp (-I * s)) t :=
    analyticAt_const.add hmul
  have e : circleW = fun s : ℂ => starRingEnd ℂ C + (R : ℂ) * exp (-I * s) := rfl
  rw [e]; exact hall

/-- `hfun` is analytic (entire): a product of two entire compositions. -/
lemma hfun_analyticAt (t : ℂ) : AnalyticAt ℂ hfun t :=
  ((ffun_analyticAt (circleZ t)).comp (circleZ_analyticAt t)).mul
    ((ffun_analyticAt (circleW t)).comp (circleW_analyticAt t))

/-- `hfun` is analytic on any set (entire). -/
lemma hfun_analyticOnNhd (U : Set ℂ) : AnalyticOnNhd ℂ hfun U :=
  fun x _ => hfun_analyticAt x

/-- Conjugation swaps the two circles: `circleW t = conj (circleZ (conj t))`. -/
lemma circleW_eq_starRingEnd_circleZ (t : ℂ) :
    circleW t = starRingEnd ℂ (circleZ (starRingEnd ℂ t)) := by
  simp only [circleW, circleZ]
  rw [map_add, map_mul, starRingEnd_ofReal, starRingEnd_exp, map_mul, starRingEnd_I,
    starRingEnd_self_apply]

/-- **D14 strip zero-freeness (structural).**  If the `circleZ` image of the strip
`|Im t| < α` lies in the D12/D13 annulus `R - 3/100 ≤ ‖·-C‖ ≤ R + 3/100`, then `h`
is zero-free there: the first factor by `ffun_nonzero_annulus`, the second by
conjugation (`circleW t = conj (circleZ (conj t))` and `ffun_conj`). -/
lemma hfun_ne_zero_of_mem_strip {α : ℝ}
    (hZ : ∀ t : ℂ, |t.im| < α →
      R - 3 / 100 ≤ ‖circleZ t - C‖ ∧ ‖circleZ t - C‖ ≤ R + 3 / 100) :
    ∀ t : ℂ, |t.im| < α → hfun t ≠ 0 := by
  intro t ht
  simp only [hfun]
  refine mul_ne_zero ?_ ?_
  · obtain ⟨hlo, hhi⟩ := hZ t ht
    exact OnlineZetaJ1Annulus.ffun_nonzero_annulus hlo hhi
  · have hct : |(starRingEnd ℂ t).im| < α := by
      have h1 : (starRingEnd ℂ t).im = -(t.im) := by
        rw [starRingEnd_eq_conj, Complex.conj_im]
      rw [h1, abs_neg]; exact ht
    obtain ⟨hlo, hhi⟩ := hZ (starRingEnd ℂ t) hct
    have hne : ffun (circleZ (starRingEnd ℂ t)) ≠ 0 :=
      OnlineZetaJ1Annulus.ffun_nonzero_annulus hlo hhi
    have hEq : ffun (circleW t) = starRingEnd ℂ (ffun (circleZ (starRingEnd ℂ t))) := by
      rw [circleW_eq_starRingEnd_circleZ, ffun_conj]
    rw [hEq]
    intro h
    apply hne
    have := congrArg (starRingEnd ℂ) h
    rwa [starRingEnd_self_apply, map_zero] at this

/-- The strip half-width fixed for D14/D15: `α₀ = 1/250 = 0.004`.  The largest
half-width the annulus allows is `log (1 + 3/(100 R)) ≈ 0.0042178`, so `1/250`
is close to optimal while remaining an exact rational. -/
noncomputable def alphaStrip : ℝ := 1 / 250

/-- `‖circleZ t - C‖ = R · exp (-Im t)`: the circle image sits at distance
`R·e^{-y}` from the centre, where `y = Im t`. -/
lemma norm_circleZ_sub_C (t : ℂ) : ‖circleZ t - C‖ = R * Real.exp (-t.im) := by
  have h : circleZ t - C = (R : ℂ) * exp (I * t) := by
    simp [circleZ]
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos R_pos,
    Complex.norm_exp]
  simp

/-- **D14 numeric α-annulus containment (geometry).**  Given the two exponential
margins at height `α`, the whole strip `|Im t| < α` maps into the D12/D13
annulus, by monotonicity of `Real.exp`. -/
lemma circleZ_norm_mem_annulus_of_alpha {α : ℝ}
    (hlo : R - 3 / 100 ≤ R * Real.exp (-α)) (hhi : R * Real.exp α ≤ R + 3 / 100)
    {t : ℂ} (ht : |t.im| < α) :
    R - 3 / 100 ≤ ‖circleZ t - C‖ ∧ ‖circleZ t - C‖ ≤ R + 3 / 100 := by
  rw [norm_circleZ_sub_C t]
  obtain ⟨ht1, ht2⟩ := abs_lt.mp ht
  constructor
  · calc R - 3 / 100 ≤ R * Real.exp (-α) := hlo
    _ ≤ R * Real.exp (-t.im) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) R_pos.le
  · calc R * Real.exp (-t.im) ≤ R * Real.exp α :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) R_pos.le
    _ ≤ R + 3 / 100 := hhi

/-- Rational margin: `R · (1/250) ≤ 3/100`, i.e. `R ≤ 7.5`; we have `R < 7.1`. -/
lemma alphaStrip_lo : R * alphaStrip ≤ 3 / 100 := by
  have hR := OnlineZetaDiskGeom.R_lt_71
  have h1 : R * alphaStrip ≤ (71 / 10 : ℝ) * alphaStrip :=
    mul_le_mul_of_nonneg_right hR.le (by norm_num [alphaStrip])
  have h2 : (71 / 10 : ℝ) * alphaStrip ≤ 3 / 100 := by norm_num [alphaStrip]
  linarith

/-- Exponential margin at `α₀`, lower side: `R - 3/100 ≤ R · exp (-α₀)`, via
`Real.one_sub_le_exp_neg : 1 - α ≤ exp (-α)`. -/
lemma alphaStrip_exp_neg : R - 3 / 100 ≤ R * Real.exp (-alphaStrip) := by
  have h1 : (1 - alphaStrip : ℝ) ≤ Real.exp (-alphaStrip) :=
    Real.one_sub_le_exp_neg alphaStrip
  have h2 : R * (1 - alphaStrip : ℝ) ≤ R * Real.exp (-alphaStrip) :=
    mul_le_mul_of_nonneg_left h1 R_pos.le
  have h3 : R * (1 - alphaStrip : ℝ) = R - R * alphaStrip := by ring
  linarith [alphaStrip_lo]

/-- Exponential margin at `α₀`, upper side: `R · exp (α₀) ≤ R + 3/100`, via
`Real.exp_bound_div_one_sub_of_interval : exp α ≤ 1/(1-α)` for `0 ≤ α < 1`. -/
lemma alphaStrip_exp : R * Real.exp alphaStrip ≤ R + 3 / 100 := by
  have hα0 : (0 : ℝ) ≤ alphaStrip := by norm_num [alphaStrip]
  have hα1 : alphaStrip < 1 := by norm_num [alphaStrip]
  have h1 : Real.exp alphaStrip ≤ 1 / (1 - alphaStrip) :=
    Real.exp_bound_div_one_sub_of_interval hα0 hα1
  have h2 : R * Real.exp alphaStrip ≤ R * (1 / (1 - alphaStrip)) :=
    mul_le_mul_of_nonneg_left h1 R_pos.le
  have h3 : (1 / (1 - alphaStrip) : ℝ) = 250 / 249 := by norm_num [alphaStrip]
  have h4 : R * (250 / 249 : ℝ) = R + R * (1 / 249 : ℝ) := by ring
  rw [h3, h4] at h2
  have hR := OnlineZetaDiskGeom.R_lt_71
  have h5 : R * (1 / 249 : ℝ) ≤ (71 / 10 : ℝ) * (1 / 249 : ℝ) :=
    mul_le_mul_of_nonneg_right hR.le (by norm_num)
  have h6 : (71 / 10 : ℝ) * (1 / 249 : ℝ) ≤ 3 / 100 := by norm_num
  linarith

/-- The strip `|Im t| < 1/250` maps into the D12/D13 annulus. -/
lemma circleZ_norm_mem_annulus {t : ℂ} (ht : |t.im| < alphaStrip) :
    R - 3 / 100 ≤ ‖circleZ t - C‖ ∧ ‖circleZ t - C‖ ≤ R + 3 / 100 :=
  circleZ_norm_mem_annulus_of_alpha alphaStrip_exp_neg alphaStrip_exp ht

/-- **D14 COMPLETE: `h` is zero-free on the strip `|Im t| < 1/250`.** -/
lemma hfun_ne_zero_on_strip {t : ℂ} (ht : |t.im| < alphaStrip) : hfun t ≠ 0 :=
  hfun_ne_zero_of_mem_strip (fun _ hs => circleZ_norm_mem_annulus hs) t ht

end OnlineZetaJ3H
