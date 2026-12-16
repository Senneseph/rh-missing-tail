import Mathlib
import RhAttack.OnlineZetaGammaBound

open Real Complex

namespace OnlineZetaJ1Engine

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false
set_option linter.style.setOption false
set_option maxHeartbeats 1600000

/-!
### Constants (exact rationals, emitted by the J1-D8a constant script)

`t_lo`/`t_hi` bracket the band heights `tauIn`/`tauOut`; `P = ∏_{k<50} (k² + t_lo²)`;
`S_lit ≥ exp(1391/2000)` via `Real.exp_bound'`; `FAC = (1 + 1/e)/2` upper-bounds
`cosh(y)/exp(y)` for `y ≥ 1`; `CHI = FAC · S_lit^64 ≥ cosh(π·t)` for `t ≤ t_hi`;
`Glo ≤ ‖Gamma s‖` on the band via the reflection formula
`Gamma s · Gamma (1-s) = π / sin(π s)`.
-/

noncomputable def t_lo : ℝ := 141199499053 / 10000000000
noncomputable def t_hi : ℝ := 141676583 / 10000000
noncomputable def P : ℝ := ∏ k ∈ Finset.range 50, ((k:ℝ)^2 + t_lo^2)
noncomputable def S_lit : ℝ := 250589 / 125000
noncomputable def FAC : ℝ := 37182818283 / 54365636566
noncomputable def CHI : ℝ := (127031228573061768218919569421431177847469590731257798865386611694792193845119862435393055069246895150225454935656957654057644198770688887896046583109476759150938151514119363269176619887104100388631245942047234287284957735557182481952729241509794446847955094558003228710176550836333241718803649973119332414482376374746428521680494500389542871442533702881003:ℝ) / (8660945585686126998129126199092093771219363705010900104947698032856089275693097148105235993811192284899322380020691980462288483977317810058593750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)
noncomputable def Glo : ℝ := 37759884935897 / 10000000000000000000000000
noncomputable def Pil : ℝ := 157079632679489661923 / 50000000000000000000
noncomputable def Elo : ℝ := 27182818283 / 10000000000
noncomputable def nfact : ℝ := (Nat.factorial 50)
noncomputable def xexp : ℝ := 1391 / 2000

lemma t_lo_pos : 0 < t_lo := by norm_num [t_lo]
lemma one_le_t_lo : 1 ≤ t_lo := by norm_num [t_lo]
lemma one_le_t_hi : 1 ≤ t_hi := by norm_num [t_hi]
lemma t_lo_le_t_hi : t_lo ≤ t_hi := by norm_num [t_lo, t_hi]
lemma xexp_le_one : xexp ≤ 1 := by norm_num [xexp]
lemma xexp_nonneg : 0 ≤ xexp := by norm_num [xexp]
lemma Elo_pos : 0 < Elo := by norm_num [Elo]
lemma FAC_nonneg : 0 ≤ FAC := by norm_num [FAC]
lemma S_lit_pos : 0 < S_lit := by norm_num [S_lit]
lemma CHI_pos : 0 < CHI := by norm_num [CHI]
lemma Glo_nonneg : 0 ≤ Glo := by norm_num [Glo]
lemma P_pos : 0 < P := by
  apply Finset.prod_pos
  intro k _
  nlinarith [sq_nonneg ((k:ℝ)), t_lo_pos]
lemma pi_t_hi_le : π * t_hi ≤ (64:ℕ) * xexp := by
  have h1 : π * t_hi ≤ 3.14159265358979323847 * t_hi :=
    mul_le_mul_of_nonneg_right Real.pi_lt_d20.le (by linarith [one_le_t_hi])
  have h2 : (3.14159265358979323847:ℝ) * t_hi ≤ (64:ℕ) * xexp := by
    norm_num [t_hi, xexp]
  exact h1.trans h2

/-! ### Step 1: ‖sin(π s)‖² ≤ cosh(π s.im)² -/

lemma norm_sin_pi_mul_sq_le (s : ℂ) :
    ‖Complex.sin ((π:ℂ) * s)‖^2 ≤ Real.cosh (π * s.im)^2 := by
  have hform : (π:ℂ) * s = (↑(π * s.re) : ℂ) + (↑(π * s.im) : ℂ) * Complex.I := by
    apply Complex.ext_iff.mpr
    constructor
    · simp [Complex.mul_re, Complex.mul_im]
    · simp [Complex.mul_re, Complex.mul_im]
  rw [hform, Complex.sin_add_mul_I,
    ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
    ← Complex.ofReal_sinh]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, sub_zero, add_zero, zero_add, sub_self, mul_one]
  have h1 : Real.sin (π * s.re) ^ 2 + Real.cos (π * s.re) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have h2 : Real.cosh (π * s.im) ^ 2 = Real.sinh (π * s.im) ^ 2 + 1 :=
    Real.cosh_sq _
  have key : Real.sin (π * s.re) * Real.cosh (π * s.im)
      * (Real.sin (π * s.re) * Real.cosh (π * s.im))
      + Real.cos (π * s.re) * Real.sinh (π * s.im)
        * (Real.cos (π * s.re) * Real.sinh (π * s.im))
      = Real.sinh (π * s.im) ^ 2
        * (Real.sin (π * s.re) ^ 2 + Real.cos (π * s.re) ^ 2)
        + Real.sin (π * s.re) ^ 2 := by
    linear_combination (Real.sin (π * s.re)) ^ 2 * h2
  rw [key, h1, h2]
  ring_nf
  linarith [Real.sin_sq_add_cos_sq (π * s.re), sq_nonneg (Real.cos (π * s.re))]

/-! ### Step 1b: exp(1391/2000) ≤ S_lit and cosh(π t) ≤ CHI -/

lemma exp_xexp_le_S : Real.exp xexp ≤ S_lit := by
  have h := Real.exp_bound' (x := xexp) (by norm_num [xexp])
    (by norm_num [xexp]) (n := 30) (by norm_num)
  have h2 : ∑ m ∈ Finset.range 30, xexp ^ m / (m.factorial : ℝ)
      + xexp ^ 30 * ((30:ℝ) + 1) / ((Nat.factorial 30 : ℝ) * (30:ℝ)) ≤ S_lit := by
    norm_num [xexp, S_lit]
  linarith

lemma cosh_pi_le_CHI {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ t_hi) :
    Real.cosh (π * t) ≤ CHI := by
  have hpi : (0:ℝ) < π := Real.pi_pos
  have h1 : Real.cosh (π * t) ≤ Real.cosh (π * t_hi) := by
    rw [Real.cosh_le_cosh,
      abs_of_nonneg (mul_nonneg hpi.le (by linarith)),
      abs_of_nonneg (mul_nonneg hpi.le (by linarith [one_le_t_hi]))]
    exact mul_le_mul_of_nonneg_left ht2 hpi.le
  have h2 : Real.cosh (π * t_hi) ≤ FAC * Real.exp (π * t_hi) := by
    have h3 : Elo * Real.exp (-(π * t_hi)) < Real.exp (π * t_hi) := by
      have h5 : Real.exp (π * t_hi) * Real.exp (-(π * t_hi)) = 1 := by
        rw [← Real.exp_add]
        simp
      have h6 : Elo < Real.exp (π * t_hi) * Real.exp (π * t_hi) := by
        have e2 : Real.exp (π * t_hi) * Real.exp (π * t_hi)
            = Real.exp (2 * (π * t_hi)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [e2]
        have h7 : Real.exp (1:ℝ) < Real.exp (2 * (π * t_hi)) := by
          apply Real.exp_lt_exp.mpr
          have hpi1 : (1:ℝ) < π := by linarith [Real.pi_gt_d20]
          have hthi1 : (1:ℝ) ≤ t_hi := one_le_t_hi
          nlinarith [Real.pi_gt_d20]
        have hE : Elo < Real.exp (1:ℝ) := by
          rw [show Elo = (2.7182818283:ℝ) by norm_num [Elo]]
          exact Real.exp_one_gt_d9
        linarith
      have hpos : (0:ℝ) < Real.exp (-(π * t_hi)) := Real.exp_pos _
      have hstep : Elo * Real.exp (-(π * t_hi))
          < (Real.exp (π * t_hi) * Real.exp (π * t_hi)) * Real.exp (-(π * t_hi)) :=
        mul_lt_mul_of_pos_right h6 hpos
      have hstep2 : (Real.exp (π * t_hi) * Real.exp (π * t_hi))
          * Real.exp (-(π * t_hi)) = Real.exp (π * t_hi) := by
        rw [mul_assoc, mul_comm (Real.exp (π * t_hi)) (Real.exp (-(π * t_hi))),
          ← mul_assoc, h5, one_mul]
      linarith
    have h4 : Real.exp (-(π * t_hi)) ≤ Real.exp (π * t_hi) / Elo :=
      ((lt_div_iff₀ Elo_pos).mpr (by rw [mul_comm]; exact h3)).le
    have h8 : (2:ℝ) * FAC = 1 + 1 / Elo := by norm_num [FAC, Elo]
    rw [Real.cosh_eq]
    calc (Real.exp (π * t_hi) + Real.exp (-(π * t_hi))) / 2
      _ ≤ (Real.exp (π * t_hi) + Real.exp (π * t_hi) / Elo) / 2 := by gcongr
      _ = (1 + 1 / Elo) * Real.exp (π * t_hi) / 2 := by
        field_simp
      _ = FAC * Real.exp (π * t_hi) := by rw [← h8]; ring
  have h9 : Real.exp (π * t_hi) ≤ Real.exp ((64:ℕ) * xexp) :=
    Real.exp_le_exp_of_le pi_t_hi_le
  have h10 : Real.exp ((64:ℕ) * xexp) = Real.exp xexp ^ 64 :=
    Real.exp_nat_mul xexp 64
  have h11 : Real.exp xexp ^ 64 ≤ S_lit ^ 64 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) exp_xexp_le_S 64
  calc Real.cosh (π * t) ≤ Real.cosh (π * t_hi) := h1
  _ ≤ FAC * Real.exp (π * t_hi) := h2
  _ ≤ FAC * Real.exp ((64:ℕ) * xexp) :=
    mul_le_mul_of_nonneg_left h9 FAC_nonneg
  _ = FAC * (Real.exp xexp ^ 64) := by rw [h10]
  _ ≤ FAC * S_lit ^ 64 := mul_le_mul_of_nonneg_left h11 FAC_nonneg
  _ = CHI := by norm_num [FAC, S_lit, CHI]

/-! ### Step 2: the Gamma recurrence and its norm bound -/

lemma gamma_one_sub_prod (s : ℂ) (hs : s.im ≠ 0) :
    ∀ (n : ℕ),
      Complex.Gamma (1 - s) * ∏ k ∈ Finset.range n, (((k:ℂ) + 1) - s)
        = Complex.Gamma ((n:ℂ) + 1 - s) := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have hne : ((m:ℂ) + 1) - s ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp [Complex.sub_im] at him
      exact hs (by linarith)
    rw [mul_comm, ← Complex.Gamma_add_one (((m:ℂ) + 1) - s) hne]
    congr 1
    push_cast
    ring

lemma norm_Gamma_one_sub_mul_prod_le {s : ℂ} (hs : s.im ≠ 0) (hs0 : 0 ≤ s.re)
    (hs1 : s.re ≤ 1) (n : ℕ) (hn : 2 ≤ n) :
    ‖Complex.Gamma (1 - s)‖ * ∏ k ∈ Finset.range n, ‖((k:ℂ) + 1) - s‖
      ≤ (n.factorial : ℝ) := by
  have hid := gamma_one_sub_prod s hs n
  have h1 : ‖Complex.Gamma (1 - s)‖ * ∏ k ∈ Finset.range n, ‖((k:ℂ) + 1) - s‖
      = ‖Complex.Gamma (1 - s) * ∏ k ∈ Finset.range n, (((k:ℂ) + 1) - s)‖ := by
    rw [norm_mul, norm_prod]
  rw [h1, hid]
  have hn' : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hre : ((n:ℂ) + 1 - s).re = (n:ℝ) + 1 - s.re := by simp
  have hpos : (0:ℝ) < (n:ℝ) + 1 - s.re := by linarith
  have h2 : ‖Complex.Gamma ((n:ℂ) + 1 - s)‖ ≤ Real.Gamma ((n:ℝ) + 1 - s.re) :=
    OnlineZetaGammaBound.cGammaLeRealGammaRe (z := (n:ℂ) + 1 - s) (by rwa [hre])
  have h3 : Real.Gamma ((n:ℝ) + 1 - s.re) ≤ Real.Gamma ((n:ℝ) + 1) :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn
      (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have h4 : Real.Gamma ((n:ℝ) + 1) = (n.factorial : ℝ) :=
    Real.Gamma_nat_eq_factorial n
  linarith

/-! ### Step 3: P ≤ (∏_{k<50} ‖(k+1)-s‖)² -/

lemma P_le_prod_sq {s : ℂ} (hs1 : s.re ≤ 1) (htlo : t_lo ≤ s.im) :
    P ≤ (∏ k ∈ Finset.range 50, ‖((k:ℂ) + 1) - s‖)^2 := by
  rw [pow_two, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    have : (0:ℝ) ≤ t_lo^2 := by positivity
    nlinarith [sq_nonneg ((i:ℝ))]
  · intro i _
    have h1 : ‖((i:ℂ) + 1) - s‖ * ‖((i:ℂ) + 1) - s‖ = ‖((i:ℂ) + 1) - s‖^2 := by
      ring
    rw [h1, Complex.sq_norm, Complex.normSq_apply]
    have hre : (((i:ℂ) + 1) - s).re = (i:ℝ) + 1 - s.re := by simp
    have him : (((i:ℂ) + 1) - s).im = -s.im := by simp
    rw [hre, him]
    have h2 : (i:ℝ)^2 ≤ ((i:ℝ) + 1 - s.re)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : t_lo^2 ≤ (-s.im)^2 := by
      have h4 : t_lo ≤ s.im := htlo
      have h5 : (0:ℝ) ≤ t_lo := le_of_lt t_lo_pos
      have h6 : t_lo^2 ≤ s.im^2 := pow_le_pow_left₀ h5 h4 2
      have h7 : (-s.im)^2 = s.im^2 := by ring
      linarith
    linarith

/-! ### Step 4: assembly — the reflection Gamma lower bound -/

theorem norm_Gamma_lower_J1in {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re ≤ 1)
    (htlo : t_lo ≤ s.im) (hthi : s.im ≤ t_hi) : Glo ≤ ‖Complex.Gamma s‖ := by
  have him_ne : s.im ≠ 0 := by linarith [t_lo_pos, htlo]
  have hsin : Complex.sin ((π:ℂ) * s) ≠ 0 := by
    intro hz
    rw [Complex.sin_eq_zero_iff] at hz
    rcases hz with ⟨k, hk⟩
    have hks : s = (k:ℂ) := by
      apply mul_right_cancel₀ (a := s) (b := (π:ℂ)) (c := (k:ℂ))
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · calc s * (π:ℂ) = (π:ℂ) * s := mul_comm _ _
        _ = (k:ℂ) * (π:ℂ) := by rw [hk]
    have him : s.im = 0 := by rw [hks]; simp
    exact absurd him him_ne
  have hnorm : ‖Complex.Gamma s‖ * ‖Complex.Gamma (1 - s)‖
      = π / ‖Complex.sin ((π:ℂ) * s)‖ := by
    have h := congrArg (norm : ℂ → ℝ) (Complex.Gamma_mul_Gamma_one_sub s)
    rw [norm_mul, norm_div] at h
    rwa [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at h
  have hsin2 : ‖Complex.sin ((π:ℂ) * s)‖^2 ≤ CHI^2 := by
    have h1 := norm_sin_pi_mul_sq_le s
    have h2 : Real.cosh (π * s.im) ≤ CHI :=
      cosh_pi_le_CHI (by linarith [one_le_t_lo, htlo]) hthi
    have h3 : 0 ≤ Real.cosh (π * s.im) := (Real.cosh_pos _).le
    have h4 : Real.cosh (π * s.im) * Real.cosh (π * s.im) ≤ CHI * CHI :=
      mul_self_le_mul_self h3 h2
    nlinarith
  have hB : ‖Complex.Gamma (1 - s)‖^2 * P ≤ nfact^2 := by
    have h1 := norm_Gamma_one_sub_mul_prod_le him_ne hs0.le hs1 50 (by norm_num)
    have h2 := P_le_prod_sq hs1 htlo
    have h3 : 0 ≤ ‖Complex.Gamma (1 - s)‖ := norm_nonneg _
    have h4 : 0 ≤ ∏ k ∈ Finset.range 50, ‖((k:ℂ) + 1) - s‖ :=
      Finset.prod_nonneg (fun i _ => norm_nonneg _)
    have h5 : 0 ≤ (Nat.factorial 50 : ℝ) := by exact_mod_cast Nat.zero_le _
    have h6 : (‖Complex.Gamma (1 - s)‖
        * ∏ k ∈ Finset.range 50, ‖((k:ℂ) + 1) - s‖)^2 ≤ (Nat.factorial 50:ℝ)^2 :=
      pow_le_pow_left₀ (mul_nonneg h3 h4) h1 2
    have h7 : ‖Complex.Gamma (1 - s)‖^2 * P
        ≤ ‖Complex.Gamma (1 - s)‖^2
          * (∏ k ∈ Finset.range 50, ‖((k:ℂ) + 1) - s‖)^2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h8 : ‖Complex.Gamma (1 - s)‖^2
        * (∏ k ∈ Finset.range 50, ‖((k:ℂ) + 1) - s‖)^2
        = (‖Complex.Gamma (1 - s)‖
          * ∏ k ∈ Finset.range 50, ‖((k:ℂ) + 1) - s‖)^2 := by ring
    have h9 : ‖Complex.Gamma (1 - s)‖^2 * P ≤ (Nat.factorial 50 : ℝ)^2 := by
      linarith
    exact h9
  have hne1 : ‖Complex.sin ((π:ℂ) * s)‖ ≠ 0 := norm_ne_zero_iff.mpr hsin
  have hne2 : ‖Complex.Gamma (1 - s)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply Complex.Gamma_ne_zero
    intro m hm
    have : s.im = 0 := by
      have him := congrArg Complex.im hm
      simp at him
      linarith
    exact absurd this him_ne
  have hbig : (Glo:ℝ)^2 ≤ (Pil:ℝ)^2 * P / (CHI^2 * nfact^2) := by
    rw [le_div_iff₀ (by
      have : (0:ℝ) < CHI^2 * nfact^2 := by norm_num [CHI, nfact]
      exact this)]
    norm_num [Glo, Pil, P, CHI, nfact, t_lo]
  have hfinal : π^2 / (‖Complex.sin ((π:ℂ) * s)‖^2 * ‖Complex.Gamma (1 - s)‖^2)
      = ‖Complex.Gamma s‖^2 := by
    have h1 : ‖Complex.Gamma s‖
        = π / (‖Complex.sin ((π:ℂ) * s)‖ * ‖Complex.Gamma (1 - s)‖) := by
      field_simp [hne1, hne2] at hnorm ⊢
      linear_combination hnorm
    rw [h1, div_pow]
    congr 1
    ring
  have hpi : Pil ≤ π := by
    rw [show Pil = (3.14159265358979323846:ℝ) by norm_num [Pil]]
    linarith [Real.pi_gt_d20]
  have hD : (0:ℝ) < CHI^2 * nfact^2 := by norm_num [CHI, nfact]
  have hbig' : (Glo:ℝ)^2 * (CHI^2 * nfact^2) ≤ (Pil:ℝ)^2 * P :=
    (le_div_iff₀ hD).mp hbig
  have hE : (Pil:ℝ)^2 * P * (‖Complex.sin ((π:ℂ) * s)‖^2
      * ‖Complex.Gamma (1 - s)‖^2) ≤ π^2 * (CHI^2 * nfact^2) := by
    have hp2 : (Pil:ℝ)^2 ≤ π^2 := by
      have h1 : (0:ℝ) ≤ Pil := by norm_num [Pil]
      nlinarith
    have hP2 : P * (‖Complex.sin ((π:ℂ) * s)‖^2
        * ‖Complex.Gamma (1 - s)‖^2) ≤ CHI^2 * nfact^2 := by
      have h1 : P * (‖Complex.sin ((π:ℂ) * s)‖^2
          * ‖Complex.Gamma (1 - s)‖^2)
          = ‖Complex.sin ((π:ℂ) * s)‖^2 * (‖Complex.Gamma (1 - s)‖^2 * P) := by
        ring
      rw [h1]
      have h2 : ‖Complex.sin ((π:ℂ) * s)‖^2 * (‖Complex.Gamma (1 - s)‖^2 * P)
          ≤ ‖Complex.sin ((π:ℂ) * s)‖^2 * nfact^2 :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      have h3 : ‖Complex.sin ((π:ℂ) * s)‖^2 * nfact^2
          ≤ CHI^2 * nfact^2 :=
        mul_le_mul_of_nonneg_right hsin2 (by positivity)
      linarith
    have hre : (Pil:ℝ)^2 * P * (‖Complex.sin ((π:ℂ) * s)‖^2
        * ‖Complex.Gamma (1 - s)‖^2)
        = (Pil:ℝ)^2 * (P * (‖Complex.sin ((π:ℂ) * s)‖^2
          * ‖Complex.Gamma (1 - s)‖^2)) := by ring
    rw [hre]
    exact mul_le_mul hp2 hP2
      (mul_nonneg (le_of_lt P_pos) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (sq_nonneg _)
  have hF : (Glo:ℝ)^2 * (‖Complex.sin ((π:ℂ) * s)‖^2
      * ‖Complex.Gamma (1 - s)‖^2) ≤ π^2 := by
    have h1 : (Glo:ℝ)^2 * (CHI^2 * nfact^2)
        * (‖Complex.sin ((π:ℂ) * s)‖^2 * ‖Complex.Gamma (1 - s)‖^2)
        ≤ (Pil:ℝ)^2 * P
          * (‖Complex.sin ((π:ℂ) * s)‖^2 * ‖Complex.Gamma (1 - s)‖^2) :=
      mul_le_mul_of_nonneg_right hbig'
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have h2 : (Glo:ℝ)^2 * (CHI^2 * nfact^2)
        * (‖Complex.sin ((π:ℂ) * s)‖^2 * ‖Complex.Gamma (1 - s)‖^2)
        ≤ π^2 * (CHI^2 * nfact^2) := le_trans h1 hE
    have h3 : (Glo:ℝ)^2 * (‖Complex.sin ((π:ℂ) * s)‖^2
        * ‖Complex.Gamma (1 - s)‖^2) * (CHI^2 * nfact^2)
        ≤ π^2 * (CHI^2 * nfact^2) := by
      rw [show (Glo:ℝ)^2 * (‖Complex.sin ((π:ℂ) * s)‖^2
          * ‖Complex.Gamma (1 - s)‖^2) * (CHI^2 * nfact^2)
          = (Glo:ℝ)^2 * (CHI^2 * nfact^2)
            * (‖Complex.sin ((π:ℂ) * s)‖^2 * ‖Complex.Gamma (1 - s)‖^2) by ring]
      exact h2
    exact le_of_mul_le_mul_right h3 hD
  have hchain : (Glo:ℝ)^2 ≤ π^2
      / (‖Complex.sin ((π:ℂ) * s)‖^2 * ‖Complex.Gamma (1 - s)‖^2) :=
    (le_div_iff₀ (mul_pos
      (sq_pos_of_ne_zero hne1) (sq_pos_of_ne_zero hne2))).mpr hF
  rw [hfinal] at hchain
  have h1 : |(Glo:ℝ)| ≤ |‖Complex.Gamma s‖| := sq_le_sq.mp hchain
  rwa [abs_of_nonneg Glo_nonneg, abs_of_nonneg (norm_nonneg _)] at h1


/-! ### J1-out extension: the same reflection bound up to t_hi2 = 142/10 -/

noncomputable def t_hi2 : ℝ := 71 / 5
noncomputable def xexp2 : ℝ := 279 / 400
noncomputable def S_lit2 : ℝ := 80349 / 40000
noncomputable def CHI2 : ℝ := (3083846624293095701481012847651802074351704530369805984640026061089132149376187716399072137350559114764671479222576973171758945203549817350959294407383842080271030087000461315931958386466569833504957320364948124108523496178951599891471473835384528055797291526055426425654268375750296258448329222894830338583154385233529999083:ℝ) / (184996674898420009603002935595484332267687337000960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)
noncomputable def Glo2 : ℝ := 16611811990177 / 5000000000000000000000000

lemma one_le_t_hi2 : 1 ≤ t_hi2 := by norm_num [t_hi2]
lemma CHI2_pos : 0 < CHI2 := by norm_num [CHI2]
lemma Glo2_nonneg : 0 ≤ Glo2 := by norm_num [Glo2]
lemma S_lit2_pos : 0 < S_lit2 := by norm_num [S_lit2]

lemma pi_t_hi2_le : π * t_hi2 ≤ (64:ℕ) * xexp2 := by
  have h1 : π * t_hi2 ≤ 3.14159265358979323847 * t_hi2 :=
    mul_le_mul_of_nonneg_right Real.pi_lt_d20.le (by linarith [one_le_t_hi2])
  have h2 : (3.14159265358979323847:ℝ) * t_hi2 ≤ (64:ℕ) * xexp2 := by
    norm_num [t_hi2, xexp2]
  exact h1.trans h2

lemma exp_xexp2_le_S2 : Real.exp xexp2 ≤ S_lit2 := by
  have h := Real.exp_bound' (x := xexp2) (by norm_num [xexp2])
    (by norm_num [xexp2]) (n := 30) (by norm_num)
  have h2 : ∑ m ∈ Finset.range 30, xexp2 ^ m / (m.factorial : ℝ)
      + xexp2 ^ 30 * ((30:ℝ) + 1) / ((Nat.factorial 30 : ℝ) * (30:ℝ)) ≤ S_lit2 := by
    norm_num [xexp2, S_lit2]
  linarith

lemma cosh_pi_le_CHI2 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ t_hi2) :
    Real.cosh (π * t) ≤ CHI2 := by
  have hpi : (0:ℝ) < π := Real.pi_pos
  have h1 : Real.cosh (π * t) ≤ Real.cosh (π * t_hi2) := by
    rw [Real.cosh_le_cosh,
      abs_of_nonneg (mul_nonneg hpi.le (by linarith)),
      abs_of_nonneg (mul_nonneg hpi.le (by linarith [one_le_t_hi2]))]
    exact mul_le_mul_of_nonneg_left ht2 hpi.le
  have h2 : Real.cosh (π * t_hi2) ≤ FAC * Real.exp (π * t_hi2) := by
    have h3 : Elo * Real.exp (-(π * t_hi2)) < Real.exp (π * t_hi2) := by
      have h5 : Real.exp (π * t_hi2) * Real.exp (-(π * t_hi2)) = 1 := by
        rw [← Real.exp_add]
        simp
      have h6 : Elo < Real.exp (π * t_hi2) * Real.exp (π * t_hi2) := by
        have e2 : Real.exp (π * t_hi2) * Real.exp (π * t_hi2)
            = Real.exp (2 * (π * t_hi2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [e2]
        have h7 : Real.exp (1:ℝ) < Real.exp (2 * (π * t_hi2)) := by
          apply Real.exp_lt_exp.mpr
          have hpi1 : (1:ℝ) < π := by linarith [Real.pi_gt_d20]
          have hthi1 : (1:ℝ) ≤ t_hi2 := one_le_t_hi2
          nlinarith [Real.pi_gt_d20]
        have hE : Elo < Real.exp (1:ℝ) := by
          rw [show Elo = (2.7182818283:ℝ) by norm_num [Elo]]
          exact Real.exp_one_gt_d9
        linarith
      have hpos : (0:ℝ) < Real.exp (-(π * t_hi2)) := Real.exp_pos _
      have hstep : Elo * Real.exp (-(π * t_hi2))
          < (Real.exp (π * t_hi2) * Real.exp (π * t_hi2)) * Real.exp (-(π * t_hi2)) :=
        mul_lt_mul_of_pos_right h6 hpos
      have hstep2 : (Real.exp (π * t_hi2) * Real.exp (π * t_hi2))
          * Real.exp (-(π * t_hi2)) = Real.exp (π * t_hi2) := by
        rw [mul_assoc, mul_comm (Real.exp (π * t_hi2)) (Real.exp (-(π * t_hi2))),
          ← mul_assoc, h5, one_mul]
      linarith
    have h4 : Real.exp (-(π * t_hi2)) ≤ Real.exp (π * t_hi2) / Elo :=
      ((lt_div_iff₀ Elo_pos).mpr (by rw [mul_comm]; exact h3)).le
    have h8 : (2:ℝ) * FAC = 1 + 1 / Elo := by norm_num [FAC, Elo]
    rw [Real.cosh_eq]
    calc (Real.exp (π * t_hi2) + Real.exp (-(π * t_hi2))) / 2
      _ ≤ (Real.exp (π * t_hi2) + Real.exp (π * t_hi2) / Elo) / 2 := by gcongr
      _ = (1 + 1 / Elo) * Real.exp (π * t_hi2) / 2 := by
        field_simp
      _ = FAC * Real.exp (π * t_hi2) := by rw [← h8]; ring
  have h9 : Real.exp (π * t_hi2) ≤ Real.exp ((64:ℕ) * xexp2) :=
    Real.exp_le_exp_of_le pi_t_hi2_le
  have h10 : Real.exp ((64:ℕ) * xexp2) = Real.exp xexp2 ^ 64 :=
    Real.exp_nat_mul xexp2 64
  have h11 : Real.exp xexp2 ^ 64 ≤ S_lit2 ^ 64 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) exp_xexp2_le_S2 64
  calc Real.cosh (π * t) ≤ Real.cosh (π * t_hi2) := h1
  _ ≤ FAC * Real.exp (π * t_hi2) := h2
  _ ≤ FAC * Real.exp ((64:ℕ) * xexp2) :=
    mul_le_mul_of_nonneg_left h9 FAC_nonneg
  _ = FAC * (Real.exp xexp2 ^ 64) := by rw [h10]
  _ ≤ FAC * S_lit2 ^ 64 := mul_le_mul_of_nonneg_left h11 FAC_nonneg
  _ = CHI2 := by norm_num [FAC, S_lit2, CHI2]

theorem norm_Gamma_lower_J1out {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re ≤ 1)
    (htlo : t_lo ≤ s.im) (hthi : s.im ≤ t_hi2) : Glo2 ≤ ‖Complex.Gamma s‖ := by
  have him_ne : s.im ≠ 0 := by linarith [t_lo_pos, htlo]
  have hsin : Complex.sin ((π:ℂ) * s) ≠ 0 := by
    intro hz
    rw [Complex.sin_eq_zero_iff] at hz
    rcases hz with ⟨k, hk⟩
    have hks : s = (k:ℂ) := by
      apply mul_right_cancel₀ (a := s) (b := (π:ℂ)) (c := (k:ℂ))
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · calc s * (π:ℂ) = (π:ℂ) * s := mul_comm _ _
        _ = (k:ℂ) * (π:ℂ) := by rw [hk]
    have him : s.im = 0 := by rw [hks]; simp
    exact absurd him him_ne
  have hnorm : ‖Complex.Gamma s‖ * ‖Complex.Gamma (1 - s)‖
      = π / ‖Complex.sin ((π:ℂ) * s)‖ := by
    have h := congrArg (norm : ℂ → ℝ) (Complex.Gamma_mul_Gamma_one_sub s)
    rw [norm_mul, norm_div] at h
    rwa [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at h
  have hsin2 : ‖Complex.sin ((π:ℂ) * s)‖^2 ≤ CHI2^2 := by
    have h1 := norm_sin_pi_mul_sq_le s
    have h2 : Real.cosh (π * s.im) ≤ CHI2 :=
      cosh_pi_le_CHI2 (by linarith [one_le_t_lo, htlo]) hthi
    have h3 : 0 ≤ Real.cosh (π * s.im) := (Real.cosh_pos _).le
    have h4 : Real.cosh (π * s.im) * Real.cosh (π * s.im) ≤ CHI2 * CHI2 :=
      mul_self_le_mul_self h3 h2
    nlinarith
  have hB : ‖Complex.Gamma (1 - s)‖^2 * P ≤ nfact^2 := by
    have h1 := norm_Gamma_one_sub_mul_prod_le him_ne hs0.le hs1 50 (by norm_num)
    have h2 := P_le_prod_sq hs1 htlo
    have h3 : 0 ≤ ‖Complex.Gamma (1 - s)‖ := norm_nonneg _
    have h4 : 0 ≤ ∏ k ∈ Finset.range 50, ‖((k:ℂ) + 1) - s‖ :=
      Finset.prod_nonneg (fun i _ => norm_nonneg _)
    have h5 : 0 ≤ (Nat.factorial 50 : ℝ) := by exact_mod_cast Nat.zero_le _
    have h6 : (‖Complex.Gamma (1 - s)‖
        * ∏ k ∈ Finset.range 50, ‖((k:ℂ) + 1) - s‖)^2 ≤ (Nat.factorial 50:ℝ)^2 :=
      pow_le_pow_left₀ (mul_nonneg h3 h4) h1 2
    have h7 : ‖Complex.Gamma (1 - s)‖^2 * P
        ≤ ‖Complex.Gamma (1 - s)‖^2
          * (∏ k ∈ Finset.range 50, ‖((k:ℂ) + 1) - s‖)^2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h8 : ‖Complex.Gamma (1 - s)‖^2
        * (∏ k ∈ Finset.range 50, ‖((k:ℂ) + 1) - s‖)^2
        = (‖Complex.Gamma (1 - s)‖
          * ∏ k ∈ Finset.range 50, ‖((k:ℂ) + 1) - s‖)^2 := by ring
    have h9 : ‖Complex.Gamma (1 - s)‖^2 * P ≤ (Nat.factorial 50 : ℝ)^2 := by
      linarith
    exact h9
  have hne1 : ‖Complex.sin ((π:ℂ) * s)‖ ≠ 0 := norm_ne_zero_iff.mpr hsin
  have hne2 : ‖Complex.Gamma (1 - s)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply Complex.Gamma_ne_zero
    intro m hm
    have : s.im = 0 := by
      have him := congrArg Complex.im hm
      simp at him
      linarith
    exact absurd this him_ne
  have hbig : (Glo2:ℝ)^2 ≤ (Pil:ℝ)^2 * P / (CHI2^2 * nfact^2) := by
    rw [le_div_iff₀ (by
      have : (0:ℝ) < CHI2^2 * nfact^2 := by norm_num [CHI2, nfact]
      exact this)]
    norm_num [Glo2, Pil, P, CHI2, nfact, t_lo]
  have hfinal : π^2 / (‖Complex.sin ((π:ℂ) * s)‖^2 * ‖Complex.Gamma (1 - s)‖^2)
      = ‖Complex.Gamma s‖^2 := by
    have h1 : ‖Complex.Gamma s‖
        = π / (‖Complex.sin ((π:ℂ) * s)‖ * ‖Complex.Gamma (1 - s)‖) := by
      field_simp [hne1, hne2] at hnorm ⊢
      linear_combination hnorm
    rw [h1, div_pow]
    congr 1
    ring
  have hpi : Pil ≤ π := by
    rw [show Pil = (3.14159265358979323846:ℝ) by norm_num [Pil]]
    linarith [Real.pi_gt_d20]
  have hD : (0:ℝ) < CHI2^2 * nfact^2 := by norm_num [CHI2, nfact]
  have hbig' : (Glo2:ℝ)^2 * (CHI2^2 * nfact^2) ≤ (Pil:ℝ)^2 * P :=
    (le_div_iff₀ hD).mp hbig
  have hE : (Pil:ℝ)^2 * P * (‖Complex.sin ((π:ℂ) * s)‖^2
      * ‖Complex.Gamma (1 - s)‖^2) ≤ π^2 * (CHI2^2 * nfact^2) := by
    have hp2 : (Pil:ℝ)^2 ≤ π^2 := by
      have h1 : (0:ℝ) ≤ Pil := by norm_num [Pil]
      nlinarith
    have hP2 : P * (‖Complex.sin ((π:ℂ) * s)‖^2
        * ‖Complex.Gamma (1 - s)‖^2) ≤ CHI2^2 * nfact^2 := by
      have h1 : P * (‖Complex.sin ((π:ℂ) * s)‖^2
          * ‖Complex.Gamma (1 - s)‖^2)
          = ‖Complex.sin ((π:ℂ) * s)‖^2 * (‖Complex.Gamma (1 - s)‖^2 * P) := by
        ring
      rw [h1]
      have h2 : ‖Complex.sin ((π:ℂ) * s)‖^2 * (‖Complex.Gamma (1 - s)‖^2 * P)
          ≤ ‖Complex.sin ((π:ℂ) * s)‖^2 * nfact^2 :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      have h3 : ‖Complex.sin ((π:ℂ) * s)‖^2 * nfact^2
          ≤ CHI2^2 * nfact^2 :=
        mul_le_mul_of_nonneg_right hsin2 (by positivity)
      linarith
    have hre : (Pil:ℝ)^2 * P * (‖Complex.sin ((π:ℂ) * s)‖^2
        * ‖Complex.Gamma (1 - s)‖^2)
        = (Pil:ℝ)^2 * (P * (‖Complex.sin ((π:ℂ) * s)‖^2
          * ‖Complex.Gamma (1 - s)‖^2)) := by ring
    rw [hre]
    exact mul_le_mul hp2 hP2
      (mul_nonneg (le_of_lt P_pos) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (sq_nonneg _)
  have hF : (Glo2:ℝ)^2 * (‖Complex.sin ((π:ℂ) * s)‖^2
      * ‖Complex.Gamma (1 - s)‖^2) ≤ π^2 := by
    have h1 : (Glo2:ℝ)^2 * (CHI2^2 * nfact^2)
        * (‖Complex.sin ((π:ℂ) * s)‖^2 * ‖Complex.Gamma (1 - s)‖^2)
        ≤ (Pil:ℝ)^2 * P
          * (‖Complex.sin ((π:ℂ) * s)‖^2 * ‖Complex.Gamma (1 - s)‖^2) :=
      mul_le_mul_of_nonneg_right hbig'
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have h2 : (Glo2:ℝ)^2 * (CHI2^2 * nfact^2)
        * (‖Complex.sin ((π:ℂ) * s)‖^2 * ‖Complex.Gamma (1 - s)‖^2)
        ≤ π^2 * (CHI2^2 * nfact^2) := le_trans h1 hE
    have h3 : (Glo2:ℝ)^2 * (‖Complex.sin ((π:ℂ) * s)‖^2
        * ‖Complex.Gamma (1 - s)‖^2) * (CHI2^2 * nfact^2)
        ≤ π^2 * (CHI2^2 * nfact^2) := by
      rw [show (Glo2:ℝ)^2 * (‖Complex.sin ((π:ℂ) * s)‖^2
          * ‖Complex.Gamma (1 - s)‖^2) * (CHI2^2 * nfact^2)
          = (Glo2:ℝ)^2 * (CHI2^2 * nfact^2)
            * (‖Complex.sin ((π:ℂ) * s)‖^2 * ‖Complex.Gamma (1 - s)‖^2) by ring]
      exact h2
    exact le_of_mul_le_mul_right h3 hD
  have hchain : (Glo2:ℝ)^2 ≤ π^2
      / (‖Complex.sin ((π:ℂ) * s)‖^2 * ‖Complex.Gamma (1 - s)‖^2) :=
    (le_div_iff₀ (mul_pos
      (sq_pos_of_ne_zero hne1) (sq_pos_of_ne_zero hne2))).mpr hF
  rw [hfinal] at hchain
  have h1 : |(Glo2:ℝ)| ≤ |‖Complex.Gamma s‖| := sq_le_sq.mp hchain
  rwa [abs_of_nonneg Glo2_nonneg, abs_of_nonneg (norm_nonneg _)] at h1

end OnlineZetaJ1Engine
