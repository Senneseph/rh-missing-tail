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
    bound `D` on `h′`, which the Cauchy estimate supplies in D15b.

No `sorry`, no new axioms.
-/
import RhAttack.OnlineZetaJ3H
import RhAttack.OnlineZetaAnnulusBound
import RhAttack.J3Shift

open Complex OnlineZetaPoleRemoved OnlineZetaDiskGeom OnlineZetaJ3H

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

end OnlineZetaJ3G
