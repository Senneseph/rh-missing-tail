/-
OnlineZetaJ3G — D15: the J3 `g′` (logarithmic-derivative) machinery.

Part of the J3 quadrature pipeline (docs/ONLINE-FORMALIZATION-SCOPE.md,
"J3 instantiation plan").  The quadrature integrand is `g(t) = log‖ffun(z(t))‖`
on the real circle `z(t) = C + R·e^{it}`; its analytic continuation is
`h(t) = ffun(z(t))·ffun(w(t))` (see `OnlineZetaJ3H`), and on the real axis
`h = ‖ffun‖²`, so `g = (1/2)·log h`.

Mathlib has NO "zero-free + simply connected ⇒ analytic log" theorem, so the
branch `L = (1/2)·log h` is avoided entirely by the **g′-route**: work with the
logarithmic derivative `g′ = (1/2)·h′/h`, which is analytic wherever `h` is
analytic and nonzero.  `OnlineZetaJ3H` supplies exactly those two facts
(`hfun_analyticOnNhd`, `hfun_ne_zero_on_strip`), so `g′` is analytic on the
strip `|Im t| < α₀`, and the contour shift (`J3Shift.norm_integral_exp_mul_le`)
turns that into exponential Fourier-coefficient decay.  Integration by parts
then transfers the decay from `g′` back to `g`.

This module establishes the `g′` machinery:

  * `norm_hfun_ge_on_strip` — a positive lower bound `m²` for `‖h‖` on the
    strip, from the D13 compactness minimum (both factors of `h` are `‖ffun‖`
    at points of the D12/D13 annulus, the second via conjugation);
  * `gprime` — the definition `g′ = (1/2)·h′/h`;
  * `gprime_analyticOnNhd` — `g′` is analytic on the strip;
  * `deriv_hfun_periodic`, `gprime_periodic` — 2π-periodicity;
  * `gprime_norm_le` — the bound `‖g′‖ ≤ D/(2m²)` parametric in the derivative
    bound `D` on `h′`;
  * `exists_deriv_hfun_norm_le`, `exists_gprime_norm_le` (D15b) — the derivative bound
    itself, by compactness plus `2π`-periodicity rather than a Cauchy estimate,
    discharging the parametric `D`;
  * `norm_integral_gprime_exp_mul_le` (D15c) — the instantiated contour shift, giving
    exponential Fourier decay `e^{-kα'}` for the mode-`k` integral of `g′`;
  * `gCircle` (D15d) — the quadrature integrand ITSELF, as a branch-free real
    logarithm, plus `hfun_eq_exp_two_gCircle` (`h(t) = exp(2·g t)`);
  * `hfun_starRingEnd` (D15e) — the reflection identity `h(conj t) = conj (h t)`,
    the structural reason `h` is real on the real axis.
  * `deriv_hfun_im_zero_of_real` (D15f) — the real→ℂ derivative bridge: `h′` is
    real on the real axis (Mathlib `HasDerivAt.real_of_complex` applied to −I·h,
    since `((-I)·z).re = z.im`), so `g′ = (1/2)h′/h` is real there too and can
    serve as the real derivative of the real integrand `gCircle`.
  * `gCircle_hasDerivAt` (D15g) — the REAL derivative of the integrand ITSELF is
    `g′` (real part): `g = (1/2)·log(h.re)` differentiates via `HasDerivAt.log`
    and the D15f bridge to `(g′ t).re`; `gCircle_deriv_coe` records
    `(g'(t) : ℂ) = g′(t)`, the identification the integration by parts consumes.

No `sorry`, no new axioms.
-/
import RhAttack.OnlineZetaJ3H
import RhAttack.OnlineZetaAnnulusBound
import RhAttack.J3Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Fourier.AddCircle
import RhAttack.TrapzAliasing

open Complex OnlineZetaPoleRemoved OnlineZetaDiskGeom OnlineZetaJ3H
open scoped ComplexConjugate

namespace OnlineZetaJ3G

/-- `starRingEnd ℂ` is isometric. -/
lemma norm_starRingEnd (z : ℂ) : ‖starRingEnd ℂ z‖ = ‖z‖ := by
  rw [OnlineZetaJ3H.starRingEnd_eq_conj, Complex.norm_conj]

/-- **D15 lower bound for `h` on the strip.**  `h t = ffun (circleZ t) · ffun (circleW t)`
and `circleW t = conj (circleZ (conj t))`, so both factors are `‖ffun‖` at points of
the D12/D13 annulus (conjugation preserves `|Im|`); the D13 compactness minimum `m`
therefore bounds `‖h‖` below by `m²`. -/
lemma norm_hfun_ge_on_strip :
    ∃ m' > 0, ∀ t : ℂ, |t.im| < alphaStrip → m' ≤ ‖hfun t‖ := by
  obtain ⟨m, hm, hm'⟩ :=
    OnlineZetaAnnulusBound.norm_ffun_bounded_below_on_annulus
  refine ⟨m * m, mul_pos hm hm, ?_⟩
  intro t ht
  have hZ := circleZ_norm_mem_annulus ht
  have hct : |(starRingEnd ℂ t).im| < alphaStrip := by
    have h1 : (starRingEnd ℂ t).im = -(t.im) := by
      rw [OnlineZetaJ3H.starRingEnd_eq_conj, Complex.conj_im]
    rw [h1, abs_neg]; exact ht
  have hW := circleZ_norm_mem_annulus hct
  have heq : ffun (circleW t) = starRingEnd ℂ (ffun (circleZ (starRingEnd ℂ t))) := by
    rw [OnlineZetaJ3H.circleW_eq_starRingEnd_circleZ, ffun_conj]
  have h1 : m ≤ ‖ffun (circleZ t)‖ := hm' _ hZ.1 hZ.2
  have h2 : m ≤ ‖ffun (circleZ (starRingEnd ℂ t))‖ := hm' _ hW.1 hW.2
  calc m * m ≤ ‖ffun (circleZ t)‖ * ‖ffun (circleZ (starRingEnd ℂ t))‖ :=
        mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
    _ = ‖ffun (circleZ t)‖ * ‖starRingEnd ℂ (ffun (circleZ (starRingEnd ℂ t)))‖ := by
        rw [norm_starRingEnd]
    _ = ‖ffun (circleZ t)‖ * ‖ffun (circleW t)‖ := by rw [heq]
    _ = ‖hfun t‖ := by simp only [hfun]; rw [norm_mul]

/-- The logarithmic derivative `g′ = (1/2)·h′/h` of the J3 integrand.  Analytic on
the strip because `h` is entire and zero-free there; this is what lets D15 avoid
choosing a branch of `log h`. -/
noncomputable def gprime (t : ℂ) : ℂ := (1 / 2 : ℂ) * deriv hfun t / hfun t

/-- **D15 analyticity of `g′` on the strip**, from `h` entire (`hfun_analyticOnNhd`),
`h ≠ 0` there (`hfun_ne_zero_on_strip`), and the analytic-derivative / analytic-quotient
closures. -/
lemma gprime_analyticOnNhd : AnalyticOnNhd ℂ gprime (J3Shift.strip alphaStrip) := by
  intro x hx
  have ha : AnalyticAt ℂ hfun x := OnlineZetaJ3H.hfun_analyticOnNhd _ x hx
  have hd : AnalyticAt ℂ (deriv hfun) x := ha.deriv
  have hne : hfun x ≠ 0 := hfun_ne_zero_on_strip hx
  have h : AnalyticAt ℂ (fun s => (1 / 2 : ℂ) * deriv hfun s / hfun s) x :=
    ((analyticAt_const (v := (1 / 2 : ℂ))).mul hd).div ha hne
  exact h

/-- `deriv hfun` is 2π-periodic, since `hfun` is. -/
lemma deriv_hfun_periodic (t : ℂ) :
    deriv hfun (t + (2 * Real.pi : ℂ)) = deriv hfun t := by
  have hper : (fun s : ℂ => hfun (s + (2 * Real.pi : ℂ))) = hfun :=
    funext hfun_periodic
  have := deriv_comp_add_const (f := hfun) (a := (2 * Real.pi : ℂ)) t
  rw [hper] at this
  exact this.symm

/-- **D15 periodicity of `g′`.** -/
lemma gprime_periodic (t : ℂ) :
    gprime (t + (2 * Real.pi : ℂ)) = gprime t := by
  simp only [gprime, deriv_hfun_periodic, hfun_periodic]

/-- **D15 bound for `g′` (parametric in the derivative bound `D`).**  With a positive
lower bound `m' ≤ ‖h t‖` and a derivative bound `‖h′ t‖ ≤ D` on the strip,
`‖g′ t‖ ≤ D / (2·m')`.  The Cauchy estimate for `h′` over the annulus supplies `D`
in D15b; keeping it parametric here separates the algebra from the numerics. -/
lemma gprime_norm_le {D m' : ℝ} (hm' : 0 < m')
    (hlo : ∀ t : ℂ, |t.im| < alphaStrip → m' ≤ ‖hfun t‖)
    (hD : ∀ t : ℂ, |t.im| < alphaStrip → ‖deriv hfun t‖ ≤ D) :
    ∀ t : ℂ, |t.im| < alphaStrip → ‖gprime t‖ ≤ D / (2 * m') := by
  intro t ht
  have hd : ‖deriv hfun t‖ ≤ D := hD t ht
  have hl : m' ≤ ‖hfun t‖ := hlo t ht
  have hpos : 0 < ‖hfun t‖ := by linarith
  have hpos2 : 0 < 2 * m' := by linarith
  have e1 : ‖gprime t‖ = (1 / 2 : ℝ) * ‖deriv hfun t‖ / ‖hfun t‖ := by
    simp only [gprime]; rw [norm_div, norm_mul]; norm_num
  rw [le_div_iff₀ hpos2]
  have e2 : ‖gprime t‖ * (2 * m') = ‖deriv hfun t‖ * (m' / ‖hfun t‖) := by
    rw [e1]; field_simp
  rw [e2]
  have e3 : m' / ‖hfun t‖ ≤ 1 := (div_le_one hpos).mpr hl
  calc ‖deriv hfun t‖ * (m' / ‖hfun t‖) ≤ ‖deriv hfun t‖ * 1 :=
        mul_le_mul_of_nonneg_left e3 (norm_nonneg _)
    _ = ‖deriv hfun t‖ := mul_one _
    _ ≤ D := hd

/-- `deriv hfun` is continuous, since `h` is entire. -/
lemma continuous_deriv_hfun : Continuous (deriv hfun) := by
  have h : ∀ x : ℂ, ContinuousAt (deriv hfun) x := fun x =>
    (OnlineZetaJ3H.hfun_analyticAt x).deriv.continuousAt
  exact continuous_iff_continuousAt.mpr h

/-- **D15b: `deriv hfun` is bounded on the whole strip.**  `h` is entire and `2π`-periodic,
so `deriv hfun` is continuous and `2π`-periodic in the real direction; a continuous
function on a compact set is bounded, and every strip point reduces into that compact
set by an integer shift of the real part.

This deliberately takes the bound **existentially** rather than numerically.  The
Cauchy-estimate route would need a `‖ffun‖` bound on the full strip image, whose top
radius is `R·e^{α₀} ≈ R + 0.028`, *outside* the D13 upper bound's range `[Rin, R]`;
periodicity sidesteps that gap entirely, and `J3Shift.norm_integral_exp_mul_le`
takes its `M` as a variable anyway, so no numerical loss is incurred here (the
certified numerics are instantiated separately in D15c).  NO RH CLAIM. -/
lemma exists_deriv_hfun_norm_le :
    ∃ D, ∀ t : ℂ, |t.im| < alphaStrip → ‖deriv hfun t‖ ≤ D := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  have hK : IsCompact (Metric.closedBall (0 : ℂ) (2 * Real.pi + alphaStrip)) :=
    isCompact_closedBall _ _
  have hcont : ContinuousOn (fun t => ‖deriv hfun t‖)
      (Metric.closedBall (0 : ℂ) (2 * Real.pi + alphaStrip)) :=
    continuous_deriv_hfun.norm.continuousOn
  obtain ⟨D, hD⟩ := bddAbove_def.mp (hK.bddAbove_image hcont)
  refine ⟨D, ?_⟩
  intro t ht
  -- reduce the real part of `t` into `[0, 2π)`
  set n : ℤ := ⌊t.re / (2 * Real.pi)⌋ with hn
  have hle : (n : ℝ) ≤ t.re / (2 * Real.pi) := Int.floor_le _
  have hlt : t.re / (2 * Real.pi) < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hre0 : (0 : ℝ) ≤ t.re - (n : ℝ) * (2 * Real.pi) := by
    have h := (le_div_iff₀ h2pi).mp hle
    linarith
  have hre1 : t.re - (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
    have h := (div_lt_iff₀ h2pi).mp hlt
    have hexp : ((n : ℝ) + 1) * (2 * Real.pi)
        = (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by ring
    linarith
  -- the reduced point, its coordinates, and its membership in the compact ball
  set w : ℂ := t - (n : ℂ) * (2 * Real.pi : ℂ) with hwdef
  have him : w.im = t.im := by
    rw [hwdef]; simp
  have hre : w.re = t.re - (n : ℝ) * (2 * Real.pi) := by
    rw [hwdef]; simp
  have hball : w ∈ Metric.closedBall (0 : ℂ) (2 * Real.pi + alphaStrip) := by
    rw [Metric.mem_closedBall, Complex.dist_eq, sub_zero]
    have hdecomp : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
    calc ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ := by rw [hdecomp]
      _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |w.re| + |w.im| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_I, mul_one]
      _ = |t.re - (n : ℝ) * (2 * Real.pi)| + |t.im| := by rw [hre, him]
      _ ≤ 2 * Real.pi + alphaStrip := by
          rw [abs_of_nonneg hre0]
          have h2 : |t.im| ≤ alphaStrip := le_of_lt ht
          linarith [hre1]
  have himem : (fun s => ‖deriv hfun s‖) w ∈
      (fun s => ‖deriv hfun s‖) ''
        (Metric.closedBall (0 : ℂ) (2 * Real.pi + alphaStrip)) :=
    Set.mem_image_of_mem _ hball
  have hle' : ‖deriv hfun w‖ ≤ D := hD _ himem
  -- periodicity transports the bound from the reduced point back to `t`
  have hper : Function.Periodic (deriv hfun) (2 * Real.pi : ℂ) :=
    fun s => deriv_hfun_periodic s
  have hkey : deriv hfun w = deriv hfun t := by
    rw [hwdef]
    exact Function.Periodic.sub_int_mul_eq hper n
  rw [hkey] at hle'
  exact hle'

/-- **D15b: the `g′` bound with an explicit existential constant.**  Combines the strip
lower bound for `h` (D15a) with the derivative bound above, discharging the
parametric `D` of `gprime_norm_le`. -/
lemma exists_gprime_norm_le :
    ∃ M', ∀ t : ℂ, |t.im| < alphaStrip → ‖gprime t‖ ≤ M' := by
  obtain ⟨mm, hm, hlo⟩ := norm_hfun_ge_on_strip
  obtain ⟨D, hD⟩ := exists_deriv_hfun_norm_le
  refine ⟨D / (2 * mm), gprime_norm_le hm hlo hD⟩

/-- Contour-shift depth used by the D15 decay instantiation: half the analyticity
half-width, so `0 ≤ alphaShift < alphaStrip` holds with room to spare. -/
noncomputable def alphaShift : ℝ := alphaStrip / 2

lemma alphaStrip_pos : (0 : ℝ) < alphaStrip := by norm_num [OnlineZetaJ3H.alphaStrip]

lemma alphaShift_pos : 0 < alphaShift := by rw [alphaShift]; linarith [alphaStrip_pos]

lemma alphaShift_nonneg : 0 ≤ alphaShift := by rw [alphaShift]; linarith [alphaStrip_pos]

lemma alphaShift_lt : alphaShift < alphaStrip := by rw [alphaShift]; linarith [alphaStrip_pos]

/-- **D15c: exponential Fourier decay for `g′`, instantiated.**  This is the contour
shift (`J3Shift.norm_integral_exp_mul_le`) applied to the logarithmic derivative of the
J3 integrand: `g′` is analytic on the strip `|Im t| < alphaStrip` (D15a), `2π`-periodic
(D15a), and bounded there (D15b), so its mode-`k` integral decays like `e^{-kα'}`.
This is the analytic input to the trapezoid-rule aliasing bound.  NO RH CLAIM. -/
lemma norm_integral_gprime_exp_mul_le {M' α' : ℝ}
    (hM' : ∀ t : ℂ, |t.im| < alphaStrip → ‖gprime t‖ ≤ M')
    (hα' : 0 ≤ α') (hα'l : α' < alphaStrip) (k : ℕ) :
    ‖∫ x in (0 : ℝ)..(2 * Real.pi),
        gprime (x : ℂ) * exp (-(k : ℂ) * (x : ℂ) * I)‖
      ≤ (2 * Real.pi) * M' * Real.exp (-(k : ℝ) * α') := by
  refine J3Shift.norm_integral_exp_mul_le hα' hα'l gprime_analyticOnNhd ?hper ?hbd k
  · intro t
    exact_mod_cast gprime_periodic t
  · intro z hz
    exact hM' z hz

/-- **D15c: the decay bound with the D15b constant.**  Existential in the bound `M`,
matching the shape `TrapzAliasing` consumes. -/
lemma exists_norm_integral_gprime_exp_mul_le {α' : ℝ}
    (hα' : 0 ≤ α') (hα'l : α' < alphaStrip) :
    ∃ M, ∀ k : ℕ,
      ‖∫ x in (0 : ℝ)..(2 * Real.pi),
          gprime (x : ℂ) * exp (-(k : ℂ) * (x : ℂ) * I)‖
        ≤ (2 * Real.pi) * M * Real.exp (-(k : ℝ) * α') := by
  obtain ⟨M', hM'⟩ := exists_gprime_norm_le
  exact ⟨M', fun k => norm_integral_gprime_exp_mul_le hM' hα' hα'l k⟩

/-- Concrete instance at `alphaShift = alphaStrip / 2 = 1/500`. -/
lemma exists_norm_integral_gprime_exp_mul_le_shift :
    ∃ M, ∀ k : ℕ,
      ‖∫ x in (0 : ℝ)..(2 * Real.pi),
          gprime (x : ℂ) * exp (-(k : ℂ) * (x : ℂ) * I)‖
        ≤ (2 * Real.pi) * M * Real.exp (-(k : ℝ) * alphaShift) :=
  exists_norm_integral_gprime_exp_mul_le alphaShift_nonneg alphaShift_lt

/-- The real circle `z(t)`, `t : ℝ`, sits at distance EXACTLY `R` from the centre:
`norm_circleZ_sub_C` gives `R·exp(-(t:ℂ).im) = R·exp 0 = R`.  This is what makes
the real-axis integrand branch-free: the circle never leaves the D13 annulus. -/
lemma norm_circleZ_sub_C_of_real (t : ℝ) : ‖circleZ (t : ℂ) - C‖ = R := by
  rw [norm_circleZ_sub_C]
  simp

/-- `Rin ≤ R`: the J1 inner radius is `R - 3/100`, so the outer edge is attained. -/
lemma Rin_le_R : OnlineZetaJ1Band.Rin ≤ R := by
  have h0 : (0 : ℝ) ≤ OnlineZetaJ1Band.etaBand := by
    norm_num [OnlineZetaJ1Band.etaBand]
  simp only [OnlineZetaJ1Band.Rin]
  linarith

/-- `‖ffun(z(t))‖` is positive on the real circle: the D13 compactness minimum
applies because the circle sits at distance exactly `R` in the annulus. -/
lemma exists_norm_ffun_circleZ_ge :
    ∃ m > 0, ∀ t : ℝ, m ≤ ‖ffun (circleZ (t : ℂ))‖ := by
  obtain ⟨m, hm, hm'⟩ :=
    OnlineZetaAnnulusBound.norm_ffun_bounded_below_on_annulus
  refine ⟨m, hm, fun t => hm' _ ?_ ?_⟩
  · rw [norm_circleZ_sub_C_of_real]; linarith
  · rw [norm_circleZ_sub_C_of_real]; linarith

lemma norm_ffun_circleZ_pos (t : ℝ) : 0 < ‖ffun (circleZ (t : ℂ))‖ := by
  obtain ⟨m, hm, hm'⟩ := exists_norm_ffun_circleZ_ge
  linarith [hm' t]

/-- `‖ffun(z(t))‖ ≤ ffunAnnulusM` on the real circle (D13 upper; the circle's
radius is exactly `R`, meeting that bound's `‖s - C‖ ≤ R` ceiling). -/
lemma norm_ffun_circleZ_le (t : ℝ) :
    ‖ffun (circleZ (t : ℂ))‖ ≤ OnlineZetaAnnulusBound.ffunAnnulusM :=
  OnlineZetaAnnulusBound.norm_ffun_le_on_annulus
    (by rw [norm_circleZ_sub_C_of_real]; exact Rin_le_R)
    (le_of_eq (norm_circleZ_sub_C_of_real t))

/-- **The J3 quadrature integrand, with NO branch choice.**  `g(t) = log‖ffun(z(t))‖`
as the real logarithm of a positive real.  The analytic-log branch that Mathlib
cannot supply is an obstruction only to continuing `g` into the strip; on the
real axis there is nothing to choose, so the integrand exists outright. -/
noncomputable def gCircle (t : ℝ) : ℝ := Real.log ‖ffun (circleZ (t : ℂ))‖

lemma gCircle_periodic (t : ℝ) : gCircle (t + 2 * Real.pi) = gCircle t := by
  have hcast : ((t + 2 * Real.pi : ℝ) : ℂ) = (t : ℂ) + (2 * Real.pi : ℂ) := by
    push_cast; ring
  simp only [gCircle, hcast, circleZ_periodic]

lemma exp_two_gCircle (t : ℝ) :
    Real.exp (2 * gCircle t) = ‖ffun (circleZ (t : ℂ))‖ ^ 2 := by
  have h := norm_ffun_circleZ_pos t
  simp only [gCircle]
  rw [two_mul, Real.exp_add, Real.exp_log h]
  ring

/-- **THE BRIDGE.**  `hfun(t) = exp(2·g(t))` on the real axis: the branch-free
real `g` and the analytic `h` of `OnlineZetaJ3H` are the same object seen
through the exponential. -/
lemma hfun_eq_exp_two_gCircle (t : ℝ) :
    hfun (t : ℂ) = (Real.exp (2 * gCircle t) : ℂ) := by
  rw [hfun_eq_norm_sq, exp_two_gCircle]
  push_cast
  rfl

lemma circleZ_continuous : Continuous circleZ :=
  continuous_iff_continuousAt.mpr fun t => (circleZ_analyticAt t).continuousAt

lemma ffun_continuous : Continuous ffun :=
  continuous_iff_continuousAt.mpr fun s => (ffun_analyticAt s).continuousAt

/-- `g` is continuous. -/
lemma gCircle_continuous : Continuous gCircle :=
  (continuous_norm.comp
    ((ffun_continuous.comp circleZ_continuous).comp Complex.continuous_ofReal)).log
    fun t => (norm_ffun_circleZ_pos t).ne'

/-- `g` is bounded: `log m ≤ g ≤ log ffunAnnulusM` pointwise, from the D13
two-sided annulus estimate. -/
lemma exists_gCircle_bdd :
    ∃ lo hi : ℝ, ∀ t : ℝ, lo ≤ gCircle t ∧ gCircle t ≤ hi := by
  obtain ⟨m, hm, hm'⟩ := exists_norm_ffun_circleZ_ge
  refine ⟨Real.log m, Real.log OnlineZetaAnnulusBound.ffunAnnulusM, fun t => ⟨?_, ?_⟩⟩
  · simp only [gCircle]; exact Real.log_le_log hm (hm' t)
  · simp only [gCircle]
    exact Real.log_le_log (norm_ffun_circleZ_pos t) (norm_ffun_circleZ_le t)

/-- Conjugation sends the reflected circle to the original: `conj (w t) = z (conj t)`. -/
lemma starRingEnd_circleW (t : ℂ) : starRingEnd ℂ (circleW t) = circleZ (starRingEnd ℂ t) := by
  have h := congrArg (starRingEnd ℂ) (circleW_eq_starRingEnd_circleZ t)
  rw [starRingEnd_self_apply] at h
  exact h

/-- Conjugation sends the original circle to the reflected one: `conj (z t) = w (conj t)`. -/
lemma starRingEnd_circleZ (t : ℂ) : starRingEnd ℂ (circleZ t) = circleW (starRingEnd ℂ t) := by
  have h := circleW_eq_starRingEnd_circleZ (starRingEnd ℂ t)
  rw [starRingEnd_self_apply] at h
  exact h.symm

/-- **THE REFLECTION IDENTITY (D15e).**  `hfun` commutes with conjugation.

Conjugation swaps the two circles (`conj (w t) = z (conj t)` and dually) and
`ffun` itself already commutes with conjugation (`ffun_conj`), so the product
`f(z t)·f(w t)` is carried to itself.  This is the STRUCTURAL reason `h` is
real on the real axis — independent of the analytic route through
`hfun_eq_norm_sq` (`h = ‖ffun‖²`) — and it is what the D15 integration by parts
needs, since `g′ = (1/2)h′/h` must be real on ℝ to serve as the real derivative
of the real integrand `gCircle`. -/
lemma hfun_starRingEnd (t : ℂ) : hfun (starRingEnd ℂ t) = starRingEnd ℂ (hfun t) := by
  simp only [hfun]
  rw [map_mul, ← ffun_conj, ← ffun_conj, starRingEnd_circleZ, starRingEnd_circleW,
    mul_comm]

/-- Consequence: `hfun` is REAL on the real axis. -/
lemma hfun_im_zero_of_real (t : ℝ) : (hfun (t : ℂ)).im = 0 := by
  have h2 := hfun_starRingEnd (t : ℂ)
  rw [starRingEnd_ofReal, starRingEnd_eq_conj] at h2
  exact Complex.conj_eq_iff_im.mp h2.symm

/-- Cross-check: the analytic route to reality agrees with the reflection route. -/
lemma hfun_im_zero_of_real_analytic (t : ℝ) : (hfun (t : ℂ)).im = 0 := by
  rw [hfun_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_im]

/-- `((-I)·z).re = z.im`: turns the imaginary part into a real part, which
`HasDerivAt.real_of_complex` can handle. -/
private lemma neg_I_mul_re (z : ℂ) : ((-I) * z).re = z.im := by
  simp [Complex.mul_re]

/-- **`h′` is REAL on the real axis** (D15f core bridge): the complex derivative
`deriv hfun` has zero imaginary part at real points, via `HasDerivAt.real_of_complex`
applied to −I·h and uniqueness of derivatives. -/
lemma deriv_hfun_im_zero_of_real (t : ℝ) : (deriv hfun (t : ℂ)).im = 0 := by
  have hd : HasDerivAt hfun (deriv hfun (t : ℂ)) (t : ℂ) :=
    (hfun_analyticAt (t : ℂ)).differentiableAt.hasDerivAt
  have hI : HasDerivAt (fun w : ℂ => (-I) * hfun w)
      ((-I) * deriv hfun (t : ℂ)) (t : ℂ) := hd.const_mul (-I)
  have hr := hI.real_of_complex
  rw [show (fun x : ℝ => ((-I) * hfun (x : ℂ)).re)
        = (fun x : ℝ => (hfun (x : ℂ)).im) from funext (fun x => neg_I_mul_re _),
    show ((-I) * deriv hfun (t : ℂ)).re = (deriv hfun (t : ℂ)).im from
      neg_I_mul_re _] at hr
  have h2 : HasDerivAt (fun x : ℝ => (hfun (x : ℂ)).im) 0 t := by
    have hfun0 : (fun x : ℝ => (hfun (x : ℂ)).im) = fun _ => (0 : ℝ) :=
      funext hfun_im_zero_of_real
    rw [hfun0]; exact hasDerivAt_const t 0
  exact hr.unique h2

/-- **`g′` is REAL on the real axis** — the form the integration by parts consumes. -/
lemma gprime_im_zero_of_real (t : ℝ) : (gprime (t : ℂ)).im = 0 := by
  have hd : (deriv hfun (t : ℂ)).im = 0 := deriv_hfun_im_zero_of_real t
  have hh : (hfun (t : ℂ)).im = 0 := hfun_im_zero_of_real t
  rw [gprime]
  simp [Complex.mul_im, Complex.div_im, hd, hh]

/-- `(h(t)).re > 0` on the real axis. -/
lemma hfun_re_pos (t : ℝ) : 0 < (hfun (t : ℂ)).re := by
  rw [hfun_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact pow_pos (norm_ffun_circleZ_pos t) 2

/-- `g(t) = (1/2)·log(h(t).re)` on the real axis: the bridge from the real
integrand to `hfun`, ready for differentiation. -/
lemma gCircle_eq_half_log (t : ℝ) :
    gCircle t = (1 / 2) * Real.log ((hfun (t : ℂ)).re) := by
  have h := norm_ffun_circleZ_pos t
  have hr : (hfun (t : ℂ)).re = ‖ffun (circleZ (t : ℂ))‖ ^ 2 := by
    rw [hfun_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [gCircle]
  rw [hr, pow_two, Real.log_mul h.ne' h.ne']
  ring

/-- **The real derivative of `gCircle` is `g′`** (D15g): the integrand
`g(t) = (1/2)·log((h t).re)` differentiates, via `HasDerivAt.log` and the D15f
bridge, to `(1/2)·(h′).re/(h).re = (g′ t).re`. -/
lemma gCircle_hasDerivAt (t : ℝ) :
    HasDerivAt gCircle ((gprime (t : ℂ)).re) t := by
  have hd : (deriv hfun (t : ℂ)).im = 0 := deriv_hfun_im_zero_of_real t
  have hh : (hfun (t : ℂ)).im = 0 := hfun_im_zero_of_real t
  have hderiv : (1 / 2) * ((deriv hfun (t : ℂ)).re / (hfun (t : ℂ)).re)
      = (gprime (t : ℂ)).re := by
    rw [gprime]
    simp [Complex.mul_re, Complex.div_re, Complex.normSq_apply, hd, hh]
    field_simp [(hfun_re_pos t).ne']
  have hu : HasDerivAt (fun s : ℝ => (hfun (s : ℂ)).re) (deriv hfun (t : ℂ)).re t :=
    ((hfun_analyticAt (t : ℂ)).differentiableAt.hasDerivAt).real_of_complex
  have hhalf := (hu.log (hfun_re_pos t).ne').const_mul (1 / 2)
  rw [hderiv] at hhalf
  have hfun_eq : (fun s : ℝ => (1 / 2) * Real.log ((hfun (s : ℂ)).re)) = gCircle := by
    funext s; exact (gCircle_eq_half_log s).symm
  rw [hfun_eq] at hhalf
  exact hhalf

/-- The real derivative of `gCircle`, as a function. -/
lemma deriv_gCircle (t : ℝ) : deriv gCircle t = (gprime (t : ℂ)).re :=
  (gCircle_hasDerivAt t).deriv

/-- **The real derivative of `gCircle`, coerced to ℂ, IS `gprime`** — exactly the
identification the integration by parts `ĝ(k) = ĝ′(k)/(ik)` needs to transfer the
D15c Fourier decay from `g′` to `g`. -/
lemma gCircle_deriv_coe (t : ℝ) : ((deriv gCircle t : ℝ) : ℂ) = gprime (t : ℂ) := by
  rw [deriv_gCircle]
  refine Complex.ext ?_ ?_ <;> simp [gprime_im_zero_of_real t]

/-- **D15h: the ℂ-valued integrand.**  `t ↦ (gCircle t : ℂ)` has derivative `gprime (t : ℂ)`
at every real point, via `gCircle_hasDerivAt` and `HasDerivAt.ofReal_comp`. -/
lemma hasDerivAt_gCircle_coe (x : ℝ) :
    HasDerivAt (fun t : ℝ => (gCircle t : ℂ)) (gprime (x : ℂ)) x := by
  have h := (gCircle_hasDerivAt x).ofReal_comp
  have hrw : (↑((gprime (x : ℂ)).re) : ℂ) = gprime (x : ℂ) := by
    refine Complex.ext ?_ ?_ <;> simp [gprime_im_zero_of_real x]
  rw [hrw] at h
  exact h

/-- `gprime` is continuous on the circle interval, since it is analytic on the strip
(which contains ℝ). -/
lemma gprime_continuousOn_Icc :
    ContinuousOn (fun t : ℝ => gprime (t : ℂ)) (Set.uIcc 0 (2 * Real.pi)) := by
  refine ContinuousOn.comp gprime_analyticOnNhd.continuousOn
    Complex.continuous_ofReal.continuousOn ?map
  intro t _
  simp only [J3Shift.strip, Set.mem_ofPred_eq, Complex.ofReal_im, abs_zero]
  exact alphaStrip_pos

/-- **D15h — integration by parts.**  For `k ≠ 0`, `ĝ(k) = ĝ′(k)/(k·I)`: the Fourier
coefficient of the integrand equals that of its derivative divided by `k·I`.  The boundary
term `gCircle(2π) − gCircle(0)` vanishes by 2π-periodicity. -/
lemma fourierCoeffOn_gCircle (k : ℤ) (hk : k ≠ 0) :
    fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) k
      = fourierCoeffOn Real.two_pi_pos (fun t => gprime (t : ℂ)) k / ((k : ℂ) * I) := by
  have hper : gCircle (2 * Real.pi) = gCircle 0 := by
    have h := gCircle_periodic 0
    rwa [zero_add] at h
  have hIBP := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hk
    (fun x _ => hasDerivAt_gCircle_coe x)
    (gprime_continuousOn_Icc.intervalIntegrable)
  rw [hIBP]
  have hz : (↑(gCircle (2 * Real.pi)) : ℂ) - ↑(gCircle 0) = 0 := by simp [hper]
  rw [hz]
  field_simp [Int.cast_ne_zero.mpr hk, Real.pi_ne_zero, Complex.I_ne_zero]
  push_cast
  ring

/-- **D15h — norm consequence.**  `‖ĝ(k)‖ = ‖ĝ′(k)‖ / ‖(k : ℂ)‖` (since `‖I‖ = 1`),
the bridge that transfers the D15c exponential Fourier decay from `g′` to `g`. -/
lemma norm_fourierCoeffOn_gCircle (k : ℤ) (hk : k ≠ 0) :
    ‖fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) k‖
      = ‖fourierCoeffOn Real.two_pi_pos (fun t => gprime (t : ℂ)) k‖ / ‖(k : ℂ)‖ := by
  rw [fourierCoeffOn_gCircle k hk, norm_div, norm_mul, Complex.norm_I, mul_one]

/-- **D15i foundation.**  On the real circle of period `2π`, `fourier(-k)` evaluates to
`exp(-k·x·I)` — exactly the integrand D15c bounds.  This is the convention bridge that lets
the D15c contour-shift estimate be read as a Fourier-coefficient decay. -/
private lemma fourier_neg_coe (k : ℤ) (x : ℝ) :
    fourier (-k) (x : AddCircle (2 * Real.pi)) = Complex.exp (-(k : ℂ) * (x : ℂ) * I) := by
  rw [fourier_coe_apply]
  congr 1
  field_simp
  push_cast
  ring

/-- **D15i-1 — derivative Fourier decay (mode `k ≥ 0`).**  The `k`-th Fourier coefficient of
`g′` inherits D15c's exponential decay: `fourierCoeffOn g′ k` is the D15c contour-shift
integral normalised by `2π`, so `‖ĝ′(k)‖ ≤ M′ e^{-kα'}` for every `0 ≤ α' < α`.  This is the
first step of transferring the analytic decay to the integrand `g` itself, via the D15h
integration by parts `‖ĝ(k)‖ = ‖ĝ′(k)‖/‖(k : ℂ)‖`. -/
lemma norm_fourierCoeffOn_gprime_coe_le {M' α' : ℝ}
    (hM' : ∀ t : ℂ, |t.im| < alphaStrip → ‖gprime t‖ ≤ M')
    (hα' : 0 ≤ α') (hα'l : α' < alphaStrip) (k : ℕ) :
    ‖fourierCoeffOn Real.two_pi_pos (fun t => gprime (t : ℂ)) (k : ℤ)‖
      ≤ M' * Real.exp (-(k : ℝ) * α') := by
  have key : fourierCoeffOn Real.two_pi_pos (fun t => gprime (t : ℂ)) (k : ℤ)
      = ((1 : ℝ) / (2 * Real.pi)) • ∫ x in (0:ℝ)..(2*Real.pi),
          gprime (x:ℂ) * exp (-(k:ℂ)*(x:ℂ)*I) := by
    rw [fourierCoeffOn_eq_integral (fun t => gprime (t:ℂ)) (k:ℤ) Real.two_pi_pos, sub_zero]
    congr 1
    refine intervalIntegral.integral_congr ?_
    intro x _
    beta_reduce
    rw [fourier_neg_coe]
    push_cast
    simp [mul_comm]
  rw [key, norm_smul_of_nonneg (by positivity)]
  calc (1 : ℝ) / (2 * Real.pi) * ‖∫ x in (0:ℝ)..(2*Real.pi), gprime (x:ℂ) * exp (-(k:ℂ)*(x:ℂ)*I)‖
      ≤ (1 : ℝ) / (2 * Real.pi) * ((2 * Real.pi) * M' * Real.exp (-(k : ℝ) * α')) :=
        mul_le_mul_of_nonneg_left (norm_integral_gprime_exp_mul_le hM' hα' hα'l k) (by positivity)
    _ = M' * Real.exp (-(k : ℝ) * α') := by field_simp

/-- `gprime` is real on ℝ, so conjugation fixes it. -/
private lemma gprime_coe_conj (x : ℝ) : conj (gprime (x : ℂ)) = gprime (x : ℂ) := by
  have him : (gprime (x : ℂ)).im = 0 := gprime_im_zero_of_real x
  rw [Complex.ext_iff]
  refine ⟨Complex.conj_re _, ?_⟩
  rw [Complex.conj_im, him]
  simp

/-- Conjugation commutes with a real scalar multiple. -/
private lemma conj_real_smul (r : ℝ) (z : ℂ) : conj (r • z) = r • conj z := by
  simp [Algebra.smul_def, map_mul, Complex.conj_ofReal]

/-- **D15i-2 — conjugate symmetry of the derivative Fourier coefficients.**  Since `g′` is
real on ℝ (D15f), `ĝ′(-n) = conj (ĝ′(n))`: the mode-`-n` coefficient is the conjugate of the
mode-`n` one.  Proved by pushing `conj` through the `fourierCoeffOn` integral using
`fourier_neg` (the character identity), `intervalIntegral.intervalIntegral_conj`, and the
reality of `g′`. -/
lemma fourierCoeffOn_gprime_coe_neg (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun t => gprime (t : ℂ)) (-n)
      = conj (fourierCoeffOn Real.two_pi_pos (fun t => gprime (t : ℂ)) n) := by
  rw [fourierCoeffOn_eq_integral _ (-n) Real.two_pi_pos,
      fourierCoeffOn_eq_integral _ n Real.two_pi_pos]
  simp only [neg_neg, sub_zero]
  rw [conj_real_smul]
  congr 1
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr ?_
  intro x _
  simp [gprime_coe_conj, map_mul, smul_eq_mul]

/-- **D15i-2 — derivative Fourier decay for ALL `k : ℤ`.**  Extends the `k ≥ 0` bound of
D15i-1 to negative modes: for `k < 0`, `ĝ′(k) = conj (ĝ′(|k|))` and the norm is
conjugation-invariant, so the same exponential bound `M'·e^{-|k|α'}` holds. -/
lemma norm_fourierCoeffOn_gprime_coe_le_int {M' α' : ℝ}
    (hM' : ∀ t : ℂ, |t.im| < alphaStrip → ‖gprime t‖ ≤ M')
    (hα' : 0 ≤ α') (hα'l : α' < alphaStrip) (k : ℤ) :
    ‖fourierCoeffOn Real.two_pi_pos (fun t => gprime (t : ℂ)) k‖
      ≤ M' * Real.exp (-(k.natAbs : ℝ) * α') := by
  have hnat := norm_fourierCoeffOn_gprime_coe_le hM' hα' hα'l k.natAbs
  by_cases hk : (0 : ℤ) ≤ k
  · have h1 : (k.natAbs : ℤ) = k := by omega
    rw [← h1]
    exact hnat
  · have h1 : (-(k.natAbs : ℤ) : ℤ) = k := by omega
    have hconj : fourierCoeffOn Real.two_pi_pos (fun t => gprime (t : ℂ)) k
        = conj (fourierCoeffOn Real.two_pi_pos (fun t => gprime (t : ℂ)) (k.natAbs : ℤ)) := by
      have h2 := fourierCoeffOn_gprime_coe_neg (k.natAbs : ℤ)
      rw [h1] at h2
      exact h2
    rw [hconj, norm_starRingEnd]
    exact hnat
/-- **D15i-3a — integrand Fourier decay for `k ≠ 0`.**  D15h IBP gives `‖ĝ(k)‖ =
‖ĝ′(k)‖/‖(k:ℂ)‖`; D15i-2 gives `‖ĝ′(k)‖ ≤ M'·e^{-|k|α'}`; `‖(k:ℂ)‖ = |k| ≥ 1`, so
dividing only helps. -/
lemma norm_fourierCoeffOn_gCircle_coe_le_int_of_ne_zero {M' α' : ℝ}
    (hM' : ∀ t : ℂ, |t.im| < alphaStrip → ‖gprime t‖ ≤ M')
    (hα' : 0 ≤ α') (hα'l : α' < alphaStrip) (k : ℤ) (hk : k ≠ 0) :
    ‖fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) k‖
      ≤ M' * Real.exp (-(k.natAbs : ℝ) * α') := by
  rw [norm_fourierCoeffOn_gCircle k hk]
  have hder := norm_fourierCoeffOn_gprime_coe_le_int hM' hα' hα'l k
  have hge : (1:ℝ) ≤ ‖(k:ℂ)‖ := by
    have hnorm : ‖(k:ℂ)‖ = (k.natAbs : ℝ) := by simp
    rw [hnorm]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk)
  calc ‖fourierCoeffOn Real.two_pi_pos (fun t => gprime (t : ℂ)) k‖ / ‖(k : ℂ)‖
      ≤ ‖fourierCoeffOn Real.two_pi_pos (fun t => gprime (t : ℂ)) k‖ :=
        div_le_self (norm_nonneg _) hge
    _ ≤ M' * Real.exp (-(k.natAbs : ℝ) * α') := hder

/-- **D15i-3b — integrand Fourier decay at `k = 0`.**  `ĝ(0) = (1/2π)∫ g`, so
`‖ĝ(0)‖ ≤ sup_t ‖g(t)‖` by the constant integrand bound. -/
lemma norm_fourierCoeffOn_gCircle_coe_zero_le {C : ℝ}
    (hC : ∀ t : ℝ, ‖(gCircle t : ℂ)‖ ≤ C) :
    ‖fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) 0‖ ≤ C := by
  have hkey : fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) (0 : ℤ)
      = ((1 : ℝ) / (2 * Real.pi)) • ∫ x in (0:ℝ)..(2*Real.pi), (gCircle x : ℂ) := by
    rw [fourierCoeffOn_eq_integral _ (0 : ℤ) Real.two_pi_pos, sub_zero]
    congr 1
    refine intervalIntegral.integral_congr ?_
    intro x _
    beta_reduce
    simp
  rw [hkey, norm_smul_of_nonneg (by positivity)]
  have hbnd : ‖∫ x in (0:ℝ)..(2*Real.pi), (gCircle x : ℂ)‖
      ≤ C * |(2*Real.pi) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hC x)
  calc ((1 : ℝ) / (2 * Real.pi)) * ‖∫ x in (0:ℝ)..(2*Real.pi), (gCircle x : ℂ)‖
      ≤ ((1 : ℝ) / (2 * Real.pi)) * (C * |(2*Real.pi) - 0|) :=
        mul_le_mul_of_nonneg_left hbnd (by positivity)
    _ = C := by
      rw [sub_zero, abs_of_pos Real.two_pi_pos]
      field_simp

/-- **D15i-3 — integrand Fourier decay for ALL `k : ℤ`.**  Combines 3a (`k ≠ 0`, derivative
bound `M'`) and 3b (`k = 0`, integrand bound `C`) under the dominating constant `max M' C`. -/
lemma norm_fourierCoeffOn_gCircle_coe_le_int {M' C α' : ℝ}
    (hM' : ∀ t : ℂ, |t.im| < alphaStrip → ‖gprime t‖ ≤ M')
    (hC : ∀ t : ℝ, ‖(gCircle t : ℂ)‖ ≤ C)
    (hα' : 0 ≤ α') (hα'l : α' < alphaStrip) (k : ℤ) :
    ‖fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) k‖
      ≤ max M' C * Real.exp (-(k.natAbs : ℝ) * α') := by
  by_cases hk : k = 0
  · have h0 := norm_fourierCoeffOn_gCircle_coe_zero_le hC
    rw [hk]
    have hexp : Real.exp (-((0 : ℤ).natAbs : ℝ) * α') = 1 := by simp
    rw [hexp, mul_one]
    exact le_trans h0 (le_max_right M' C)
  · have hn := norm_fourierCoeffOn_gCircle_coe_le_int_of_ne_zero hM' hα' hα'l k hk
    calc ‖fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) k‖
        ≤ M' * Real.exp (-(k.natAbs : ℝ) * α') := hn
      _ ≤ max M' C * Real.exp (-(k.natAbs : ℝ) * α') :=
          mul_le_mul_of_nonneg_right (le_max_left M' C) (Real.exp_pos _).le

/-- **D15i-4 — the `hdec` hypothesis for the trapezoid/aliasing consumer.**  Combines the
derivative bound `M′` (D15b) and the integrand bound from `gCircle`'s boundedness
(`exists_gCircle_bdd`) into a single exponential-decay bound `‖ĝ(k)‖ ≤ M·e^{-|k|α}` with
`0 < α < alphaStrip`, via the D15i-3 capstone at `α = alphaShift`. -/
lemma exists_fourierCoeffOn_gCircle_coe_le :
    ∃ (M α : ℝ), 0 < α ∧ α < alphaStrip ∧
      ∀ k : ℤ, ‖fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) k‖
        ≤ M * Real.exp (-(k.natAbs : ℝ) * α) := by
  obtain ⟨M', hM'⟩ := exists_gprime_norm_le
  obtain ⟨lo, hi, hbdd⟩ := exists_gCircle_bdd
  refine ⟨max M' (max |lo| |hi|), alphaShift, alphaShift_pos, alphaShift_lt, ?_⟩
  intro k
  have hC : ∀ t : ℝ, ‖(gCircle t : ℂ)‖ ≤ max |lo| |hi| := by
    intro t
    have hlo := (hbdd t).1
    have hhi := (hbdd t).2
    have hre : ‖(gCircle t : ℂ)‖ = |gCircle t| := by simp
    rw [hre]
    have h1 : gCircle t ≤ max |lo| |hi| :=
      le_trans hhi (le_trans (le_abs_self hi) (le_max_right _ _))
    have h2 : -(max |lo| |hi|) ≤ gCircle t := by
      have h3 : -gCircle t ≤ -lo := by linarith
      have h4 : -lo ≤ |lo| := neg_le_abs lo
      have h5 : |lo| ≤ max |lo| |hi| := le_max_left _ _
      linarith
    exact abs_le.mpr ⟨h2, h1⟩
  exact norm_fourierCoeffOn_gCircle_coe_le_int hM' hC alphaShift_nonneg alphaShift_lt k

lemma liftIoc_periodic_coe {f : ℝ → ℂ} [Fact (0 < 2 * Real.pi)]
    (hf : Function.Periodic f (2 * Real.pi)) (x : ℝ) :
    AddCircle.liftIoc (2 * Real.pi) 0 f (x : AddCircle (2 * Real.pi)) = f x := by
  set e := AddCircle.equivIoc (2 * Real.pi) 0 (x : AddCircle (2 * Real.pi)) with he
  have hmem : (e : ℝ) ∈ Set.Ioc 0 (0 + 2 * Real.pi) := e.prop
  have hrep : ((e : ℝ) : AddCircle (2 * Real.pi)) = (x : AddCircle (2 * Real.pi)) := by
    rw [he]; exact AddCircle.coe_equivIoc
  have hlift : AddCircle.liftIoc (2 * Real.pi) 0 f
      ((e : ℝ) : AddCircle (2 * Real.pi)) = f (e : ℝ) :=
    AddCircle.liftIoc_coe_apply hmem
  have hsub : (((e : ℝ) - x : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [AddCircle.coe_sub, hrep]; simp
  rw [AddCircle.coe_eq_zero_iff] at hsub
  obtain ⟨n, hn⟩ := hsub
  have hfyx : f (e : ℝ) = f x := by
    have hn' : (n : ℤ) • (2 * Real.pi) = (e : ℝ) - x := hn
    rw [zsmul_eq_mul] at hn'
    have hreq : (e : ℝ) = x + (n : ℝ) * (2 * Real.pi) := by linarith
    have h2 : f (x + (n : ℝ) * (2 * Real.pi)) = f x := (hf.int_mul n) x
    rw [hreq]; exact h2
  calc AddCircle.liftIoc (2 * Real.pi) 0 f (x : AddCircle (2 * Real.pi))
      = AddCircle.liftIoc (2 * Real.pi) 0 f ((e : ℝ) : AddCircle (2 * Real.pi)) := by rw [hrep]
    _ = f (e : ℝ) := hlift
    _ = f x := hfyx

lemma summable_fourierCoeffOn_gCircle :
    Summable (fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ))) := by
  obtain ⟨M, α, hα, _, hdec⟩ := exists_fourierCoeffOn_gCircle_coe_le
  have hQ0 : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have hQ1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsumQ : Summable fun n : ℕ => Real.exp (-α) ^ n :=
    summable_geometric_of_lt_one hQ0 hQ1
  have hmaj_nat : Summable fun n : ℕ => M * Real.exp (-α) ^ n := hsumQ.mul_left M
  have hmaj_neg : Summable fun n : ℕ => M * Real.exp (-α) * Real.exp (-α) ^ n :=
    hsumQ.mul_left (M * Real.exp (-α))
  have hmaj : Summable fun k : ℤ => M * Real.exp (-((k.natAbs : ℝ)) * α) := by
    refine Summable.of_nat_of_neg_add_one ?pos ?neg
    · have hfeq : (fun n : ℕ => M * Real.exp (-(((n : ℤ).natAbs : ℝ)) * α))
        = fun n => M * Real.exp (-α) ^ n := by
        funext n
        have hna : ((n : ℤ).natAbs : ℝ) = (n : ℝ) := by rw [Int.natAbs_natCast]
        rw [hna]
        have hexp : Real.exp (-((n : ℝ)) * α) = Real.exp (-α) ^ n := by
          rw [← Real.exp_nat_mul]; congr 1; ring_nf
        rw [hexp]
      rw [hfeq]; exact hmaj_nat
    · have hfeq : (fun n : ℕ => M * Real.exp (-(((-(↑n + 1) : ℤ).natAbs : ℝ)) * α))
        = fun n => M * Real.exp (-α) * Real.exp (-α) ^ n := by
        funext n
        have hna : ((-(↑n + 1) : ℤ).natAbs : ℝ) = (n : ℝ) + 1 := by
          have h2 : (-(↑n + 1) : ℤ).natAbs = n + 1 := by
            rw [Int.natAbs_neg]
            have h3 : (↑n + 1 : ℤ) = ↑(n + 1) := by simp
            rw [h3, Int.natAbs_natCast]
          rw [h2]
          simp
        rw [hna]
        have hexp : Real.exp (-(((n : ℝ) + 1)) * α) = Real.exp (-α) ^ (n + 1) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring_nf
        rw [hexp, pow_succ]; ring_nf
      rw [hfeq]; exact hmaj_neg
  exact Summable.of_norm_bounded hmaj hdec

lemma hser_gCircle [Fact (0 < 2 * Real.pi)] (x : ℝ) :
    HasSum (fun k : ℤ => fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) k *
      cexp ((k : ℂ) * (x : ℂ) * I)) ((gCircle x : ℂ)) := by
  let gL : AddCircle (2 * Real.pi) → ℂ :=
    AddCircle.liftIoc (2 * Real.pi) 0 (fun t => (gCircle t : ℂ))
  have hfL : Function.Periodic (fun t : ℝ => (gCircle t : ℂ)) (2 * Real.pi) := by
    intro t
    rw [Complex.ofReal_inj]
    exact gCircle_periodic t
  have hfc (k : ℤ) : fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) k =
      fourierCoeff gL k := by
    dsimp [gL]
    rw [fourierCoeff_liftIoc_eq]
    simp [zero_add]
  have hsumL : Summable (fourierCoeff gL) := by
    have h := summable_fourierCoeffOn_gCircle
    convert h using 1
    ext k
    exact (hfc k).symm
  have hcont_gL : Continuous gL := by
    dsimp [gL]
    apply AddCircle.liftIoc_zero_continuous
    · have h := hfL 0
      simpa [sub_zero] using h.symm
    · have hgcont : Continuous (fun t : ℝ => (gCircle t : ℂ)) := by
        exact Complex.continuous_ofReal.comp gCircle_continuous
      exact hgcont.continuousOn
  let gLcm : C(AddCircle (2 * Real.pi), ℂ) := ⟨gL, hcont_gL⟩
  have hsumLcm : Summable (fourierCoeff gLcm) := hsumL
  have hx := has_pointwise_sum_fourier_series_of_summable (f := gLcm) hsumLcm
    (x : AddCircle (2 * Real.pi))
  have hx' : HasSum (fun i => fourierCoeff gL i • fourier i (x : AddCircle (2 * Real.pi)))
      (gL (x : AddCircle (2 * Real.pi))) := by
    simpa only [gLcm, ContinuousMap.coe_mk] using hx
  have hlift : gL (x : AddCircle (2 * Real.pi)) = (gCircle x : ℂ) := by
    dsimp [gL]
    rw [liftIoc_periodic_coe hfL x]
  rw [hlift] at hx'
  have hcoeff (k : ℤ) : fourierCoeff gL k • fourier k (x : AddCircle (2 * Real.pi)) =
      fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) k *
        cexp ((k : ℂ) * (x : ℂ) * I) := by
    rw [hfc k]
    have hfour : fourier k (x : AddCircle (2 * Real.pi)) =
        cexp ((k : ℂ) * (x : ℂ) * I) := by
      rw [fourier_coe_apply]
      congr 1
      field_simp
      push_cast
      ring
    rw [hfour]
    simp [smul_eq_mul]
  simpa only [hcoeff] using hx'

private lemma M_nonneg_of_hdec :
    ∀ {M α : ℝ}, 0 < α → (∀ k : ℤ, ‖fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) k‖
      ≤ M * Real.exp (-((k.natAbs : ℝ)) * α)) → 0 ≤ M := by
  intro M α hα hdec
  by_contra h
  have hneg : M < 0 := not_le.mp h
  have h1 := hdec 0
  have h3 : Real.exp (-(((0 : ℤ).natAbs : ℝ)) * α) = 1 := by
    have h2 : (0 : ℤ).natAbs = 0 := by rfl
    rw [h2]; simp
  have h4 : M * Real.exp (-(((0 : ℤ).natAbs : ℝ)) * α) = M := by rw [h3]; ring
  have h5 : ‖fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) 0‖ ≥ 0 := norm_nonneg _
  linarith

-- The trapz instantiation: trapezoid sum ≈ fourierCoeffOn g 0 with explicit error.
lemma trapz_gCircle_error (N : ℕ) (hN : 1 ≤ N) :
    ∃ M α : ℝ, 0 ≤ M ∧ 0 < α ∧
      ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, (gCircle (2 * Real.pi * (j : ℝ) / N) : ℂ)
          - fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) 0‖
        ≤ 2 * M * Real.exp (-((N : ℝ) * α)) / (1 - Real.exp (-((N : ℝ) * α))) := by
  obtain ⟨M, α, hα, _, hdec⟩ := exists_fourierCoeffOn_gCircle_coe_le
  have hM : 0 ≤ M := M_nonneg_of_hdec hα hdec
  have hser : ∀ x : ℝ, HasSum
      (fun k : ℤ => fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) k *
        cexp ((k : ℂ) * (x : ℂ) * I)) ((gCircle x : ℂ)) := by
    have hinst : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    intro x
    exact @OnlineZetaJ3G.hser_gCircle _ x
  have hcons := TrapzAliasing.norm_trapz_sub_fourierCoeffOn_zero_le
    (fun t => (gCircle t : ℂ)) N hN M α hM hα hdec hser
  exact ⟨M, α, hM, hα, hcons⟩

/-- `circleMap C R θ` is the repository circle `circleZ` at the real parameter `θ`. -/
lemma circleMap_C_R_eq_circleZ (θ : ℝ) : circleMap C R θ = circleZ (θ : ℂ) := by
  simp only [circleMap, circleZ]
  ring_nf

/-- **D16d bridge (Jensen ↔ Fourier).**  The Jensen circle mean of `log‖ffun‖` around `C`
equals the `0`-th Fourier coefficient of the quadrature integrand `gCircle`.  This lets the
D15i-6 trapezoid/aliasing error bound — which controls exactly this coefficient — certify
the upper bound on the Jensen mean `A`.  NO RH CLAIM. -/
lemma circleAverage_log_norm_eq_fourierCoeffOn_zero :
    (Real.circleAverage (fun s => Real.log ‖ffun s‖) C R : ℂ)
      = fourierCoeffOn Real.two_pi_pos (fun t => (gCircle t : ℂ)) 0 := by
  rw [Real.circleAverage_def]
  have hcm : ∀ θ : ℝ, (Real.log ‖ffun (circleMap C R θ)‖ : ℂ) = (gCircle θ : ℂ) := by
    intro θ; simp only [gCircle, circleMap_C_R_eq_circleZ]
  rw [intervalIntegral.integral_congr (fun θ _ => hcm θ)]
  rw [fourierCoeffOn_eq_integral (fun t => (gCircle t : ℂ)) 0 Real.two_pi_pos]
  simp only [sub_zero, neg_zero, fourier_zero, one_smul, inv_eq_one_div]

/-- **D16d-step2 (trapz → circleAverage).**  The trapezoid sum approximates the Jensen circle
mean with the explicit aliasing error from `trapz_gCircle_error`, rewritten through the D16d
bridge.  This is the link the D16d numeric assembly uses to transfer a certified quadrature
value onto the analytic circle mean.  NO RH CLAIM. -/
lemma norm_trapz_sub_circleAverage_le (N : ℕ) (hN : 1 ≤ N) :
    ∃ M α : ℝ, 0 ≤ M ∧ 0 < α ∧
      ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, (gCircle (2 * Real.pi * (j : ℝ) / N) : ℂ)
          - (Real.circleAverage (fun s => Real.log ‖ffun s‖) C R : ℂ)‖
        ≤ 2 * M * Real.exp (-((N : ℝ) * α)) / (1 - Real.exp (-((N : ℝ) * α))) := by
  obtain ⟨M, α, hM, hα, herr⟩ := trapz_gCircle_error N hN
  rw [← circleAverage_log_norm_eq_fourierCoeffOn_zero] at herr
  exact ⟨M, α, hM, hα, herr⟩

end OnlineZetaJ3G
