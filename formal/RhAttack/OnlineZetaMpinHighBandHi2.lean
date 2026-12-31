import RhAttack.OnlineZetaArcMain
import RhAttack.OnlineZetaEta6
import RhAttack.OnlineZetaGammaUpperBand
import RhAttack.OnlineZetaAnnulusBound
import RhAttack.OnlineZetaPoleRemoved
import RhAttack.OnlineZetaDiskGeom
import RhAttack.OnlineZetaMpinHighBandHi

open Complex Real OnlineZetaDiskGeom

namespace OnlineZetaMpinHighBandHi2

lemma im_lt_1417_100_hi {s : ℂ} (hs : s ∈ Metric.sphere C R) (him : (1411 : ℝ) / 100 ≤ s.im) :
    s.im < 1417/100 := by
  have hsq := OnlineZetaArcMain.sphere_sq hs
  have h1 : 0 ≤ s.im - T02 := by
    have hT : T02 = 707 / 100 := by norm_num [T02, T0]
    rw [hT]
    linarith
  have h2 : (s.im - T02)^2 ≤ R^2 := by linarith [sq_nonneg (s.re - 1/2)]
  have h3 : s.im - T02 ≤ R := by nlinarith [h1, h2, R_pos]
  have hT02 : T02 = 707/100 := by norm_num [T02, T0]
  have := R_lt_71
  linarith

/-! ## 3. per-piece tau-membership (exact squared checks) -/

lemma one_sub_two_cpow_ne_zero_hi {s : ℂ} (hs : s ∈ Metric.sphere C R)
    (him : (1411 : ℝ) / 100 ≤ s.im) :
    1 - (2:ℂ)^(1-s) ≠ 0 := by
  intro h
  have h2 : (2:ℂ)^(1-s) = 1 := (sub_eq_zero.mp h).symm
  have hlog : Complex.log (2:ℂ) = (Real.log 2 : ℂ) := by
    apply Complex.ext
    · rw [Complex.log_re, Complex.ofReal_re]
      congr 1
      rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2:ℝ))]
    · rw [Complex.log_im, Complex.ofReal_im]
      rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num]
      exact Complex.arg_ofReal_of_nonneg (by norm_num)
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0), hlog] at h2
  rw [Complex.exp_eq_one_iff] at h2
  obtain ⟨n, hn⟩ := h2
  have hpi : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
      = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hpi] at hn
  have him3 := congr_arg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
    Complex.sub_re, Complex.one_im, Complex.one_re, Complex.I_re, Complex.I_im] at him3
  ring_nf at him3
  have hsim : s.im < 1417/100 := im_lt_1417_100_hi hs him
  have hlo : (9.7:ℝ) < s.im * Real.log 2 := by
    have h1 : (1411/100:ℝ) * Real.log 2 ≤ s.im * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by simpa using him)
        (by linarith [Real.log_two_gt_d9])
    linarith [Real.log_two_gt_d9]
  have hhi : s.im * Real.log 2 < (9.83:ℝ) := by
    have h1 : s.im * Real.log 2 < (1417/100:ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_right hsim (by linarith [Real.log_two_gt_d9])
    linarith [Real.log_two_lt_d9]
  have hneq : s.im * Real.log 2 = -(n:ℝ) * (2 * Real.pi) := by linarith
  have hpi1 : 2 * Real.pi < (6.2832:ℝ) := by linarith [Real.pi_lt_d20]
  have hpi2 : (12.5663:ℝ) < 4 * Real.pi := by linarith [Real.pi_gt_d20]
  by_cases hn0 : 0 ≤ n
  · have hnp : -(n:ℝ) * (2 * Real.pi) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg
      · have hnn : (0:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn0
        linarith
      · linarith [Real.pi_pos]
    linarith
  · have hn1 : n ≤ -1 := by omega
    rcases eq_or_lt_of_le hn1 with hq | hq
    · subst hq
      simp only [Int.cast_neg, Int.cast_one] at hneq
      linarith
    · have hn2 : n ≤ -2 := by omega
      have hge : (4:ℝ) * Real.pi ≤ -(n:ℝ) * (2 * Real.pi) := by
        have h1 : (2:ℝ) ≤ -(n:ℝ) := by
          have hcn : (n:ℝ) ≤ -2 := by exact_mod_cast hn2
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1
          (by linarith [Real.pi_pos] : (0:ℝ) ≤ 2 * Real.pi)
        linarith
      linarith

/-! ## 8. separation at K = 50 -/



lemma final_comparison_hi :
    (3.1415 : ℝ) / ((Nat.factorial 14 : ℝ) / (1411 / 100 : ℝ) ^ 14
      * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2)) > (40 : ℝ) / 10 ^ 15 := by
  norm_num
theorem norm_Gamma_upper_band_hi {s : ℂ} (hs : 0 < s.re) (hσ : s.re ≤ 1)
    (ht1 : (1411 / 100 : ℝ) ≤ s.im) (ht2 : s.im ≤ (709 / 50 : ℝ)) :
    ‖Complex.Gamma s‖ > (40 : ℝ) / 10 ^ 15 := by
  have ht : 0 < s.im := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1411 / 100) ht1
  -- `sin (π s) ≠ 0` since `s.im ≠ 0`
  have hsin0 : Complex.sin ((π : ℂ) * s) ≠ 0 := by
    intro hsin
    rw [Complex.sin_eq_zero_iff] at hsin
    obtain ⟨k, hk⟩ := hsin
    have hk' : (π : ℂ) * s = (π : ℂ) * (k : ℂ) := by rw [hk, mul_comm]
    have hsk : s = (k : ℂ) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)) hk'
    have him : s.im = 0 := by rw [hsk, Complex.intCast_im]
    linarith
  -- Reflection: `‖Γ s‖ * ‖Γ (1−s)‖ * ‖sin (π s)‖ = π`
  have hnorm_refl : ‖Complex.Gamma s‖ * ‖Complex.Gamma (1 - s)‖
      * ‖Complex.sin ((π : ℂ) * s)‖ = Real.pi := by
    have h1 : ‖Complex.Gamma s‖ * ‖Complex.Gamma (1 - s)‖
        = ‖(π : ℂ) / Complex.sin ((π : ℂ) * s)‖ := by
      rw [← norm_mul, Complex.Gamma_mul_Gamma_one_sub]
    have h2 : ‖Complex.sin ((π : ℂ) * s)‖ ≠ 0 := norm_ne_zero_iff.mpr hsin0
    rw [h1, norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
    field_simp
  -- Recurrence bound: `‖Γ (1−s)‖ ≤ 14!/(1414/100)^14`
  have hrec : Complex.Gamma ((1 - s) + ((14 : ℕ) : ℂ))
      = (∏ k ∈ Finset.range 14, ((1 - s) + (k : ℂ))) * Complex.Gamma (1 - s) :=
    OnlineZetaGammaUpperBand.Gamma_add_nat_mul (1 - s) (fun m hcon => by
      have him : ((1 - s) + (m : ℂ)).im = -s.im := by simp
      have h0 : ((1 - s) + (m : ℂ)).im = (0 : ℂ).im := by rw [hcon]
      simp at h0
      linarith) 14
  have hcast : (1 - s) + ((14 : ℕ) : ℂ) = (15 : ℂ) - s := by push_cast; ring
  have hnorm_rec : ‖Complex.Gamma ((15 : ℂ) - s)‖
      = (∏ k ∈ Finset.range 14, ‖((1 - s) + (k : ℂ))‖) * ‖Complex.Gamma (1 - s)‖ := by
    rw [hcast] at hrec
    rw [hrec, norm_mul, norm_prod]
  have hprod : (1411 / 100 : ℝ) ^ 14
      ≤ ∏ k ∈ Finset.range 14, ‖((1 - s) + (k : ℂ))‖ := by
    calc (1411 / 100 : ℝ) ^ 14
        = ∏ k ∈ Finset.range 14, (1411 / 100 : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ k ∈ Finset.range 14, ‖((1 - s) + (k : ℂ))‖ :=
          Finset.prod_le_prod (fun _ _ => by norm_num) (fun k _ => by
            have him : ((1 - s) + (k : ℂ)).im = -s.im := by simp
            calc (1411 / 100 : ℝ) ≤ s.im := ht1
              _ = |(-s.im : ℝ)| := by rw [abs_neg, abs_of_pos ht]
              _ = |((1 - s) + (k : ℂ)).im| := by rw [him]
              _ ≤ ‖((1 - s) + (k : ℂ))‖ :=
                RCLike.abs_im_le_norm ((1 - s) + (k : ℂ)))
  have hcg : ‖Complex.Gamma ((15 : ℂ) - s)‖ ≤ Real.Gamma (15 - s.re) := by
    have hz : 0 < ((15 : ℂ) - s).re := by
      have : ((15 : ℂ) - s).re = (15 : ℝ) - s.re := by simp
      linarith
    simpa using OnlineZetaGammaBound.cGammaLeRealGammaRe (z := (15 : ℂ) - s) hz
  have hrg : Real.Gamma (15 - s.re) ≤ (Nat.factorial 14 : ℝ) := OnlineZetaGammaUpperBand.gamma15_le s.re hs hσ
  have hU2 : ‖Complex.Gamma (1 - s)‖ ≤ (Nat.factorial 14 : ℝ) / (1411 / 100 : ℝ) ^ 14 := by
    have hpos : (0 : ℝ) < (1411 / 100 : ℝ) ^ 14 := by positivity
    have key : ‖Complex.Gamma (1 - s)‖ * (1411 / 100 : ℝ) ^ 14
        ≤ (Nat.factorial 14 : ℝ) := by
      calc ‖Complex.Gamma (1 - s)‖ * (1411 / 100 : ℝ) ^ 14
          ≤ ‖Complex.Gamma (1 - s)‖
            * (∏ k ∈ Finset.range 14, ‖((1 - s) + (k : ℂ))‖) :=
              mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ = ‖Complex.Gamma ((15 : ℂ) - s)‖ := by rw [mul_comm, hnorm_rec]
        _ ≤ Real.Gamma (15 - s.re) := hcg
        _ ≤ (Nat.factorial 14 : ℝ) := hrg
    exact (le_div_iff₀ hpos).mpr key
  -- Sine bound
  have hsin_le : ‖Complex.sin ((π : ℂ) * s)‖
      ≤ ((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2 :=
    OnlineZetaGammaUpperBand.norm_sin_pi_mul_le s ht ht2
  -- Combine: `π ≤ ‖Γ s‖ * (U₂ * U₁)`
  have hcomb : Real.pi ≤ ‖Complex.Gamma s‖
      * ((Nat.factorial 14 : ℝ) / (1411 / 100 : ℝ) ^ 14
        * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2)) := by
    have ha : ‖Complex.Gamma (1 - s)‖ * ‖Complex.sin ((π : ℂ) * s)‖
        ≤ ((Nat.factorial 14 : ℝ) / (1411 / 100 : ℝ) ^ 14)
          * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2) :=
      mul_le_mul hU2 hsin_le (norm_nonneg _) (by positivity)
    have h2 : ‖Complex.Gamma s‖ * (‖Complex.Gamma (1 - s)‖
          * ‖Complex.sin ((π : ℂ) * s)‖)
        ≤ ‖Complex.Gamma s‖ * ((Nat.factorial 14 : ℝ) / (1411 / 100 : ℝ) ^ 14
          * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2)) :=
      mul_le_mul_of_nonneg_left ha (norm_nonneg _)
    rw [← hnorm_refl, mul_assoc]
    exact h2
  have hU2U1pos : (0 : ℝ) < (Nat.factorial 14 : ℝ) / (1411 / 100 : ℝ) ^ 14
      * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2) := by positivity
  have hge : Real.pi / ((Nat.factorial 14 : ℝ) / (1411 / 100 : ℝ) ^ 14
      * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2)) ≤ ‖Complex.Gamma s‖ :=
    (div_le_iff₀ hU2U1pos).mpr hcomb
  calc (40 : ℝ) / 10 ^ 15
    _ < (3.1415 : ℝ) / ((Nat.factorial 14 : ℝ) / (1411 / 100 : ℝ) ^ 14
        * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2)) := final_comparison_hi
    _ ≤ Real.pi / ((Nat.factorial 14 : ℝ) / (1411 / 100 : ℝ) ^ 14
        * (((2.7182818286 : ℝ) ^ 44 * (867 / 500) + 1) / 2)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right Real.pi_gt_d4.le
          (inv_nonneg.mpr hU2U1pos.le)
    _ ≤ ‖Complex.Gamma s‖ := hge

/-- Widened `im_le_709_50`: only `T02 ≤ Im s` is needed for the upper branch. -/
lemma im_le_709_50_hi {s : ℂ} (hs : s ∈ Metric.sphere C R)
    (him : (1411 : ℝ) / 100 ≤ s.im) :
    s.im ≤ 709 / 50 := by
  have hsq := OnlineZetaArcMain.sphere_sq hs
  have h1 : 0 ≤ s.im - T02 := by
    have hT : T02 = 707 / 100 := by norm_num [T02, T0]
    rw [hT]
    linarith
  have h2 : (s.im - T02)^2 ≤ R^2 := by linarith [sq_nonneg (s.re - 1/2)]
  have h3 : s.im - T02 ≤ R := by nlinarith [h1, h2, R_pos]
  have hT02 : T02 = 707 / 100 := by norm_num [T02, T0]
  have := R_lt_71
  linarith

lemma norm_zeta_ge_high_band_hi {s : ℂ} (hs : s ∈ Metric.sphere C R)
    (hσ : 0 < s.re) (hσ1 : s.re ≤ 1) (him : (1411 : ℝ) / 100 ≤ s.im) :
    ‖riemannZeta s‖ ≥ 1 / 3000 := by
  have hE : ‖OnlineZetaEta6.etaEuler s 50‖ ≥ 1 / 100 :=
    OnlineZetaMpinHighBandHi.norm_etaEuler_arc_hi s hs hσ hσ1 him
  have hden : 1 - (2 : ℂ) ^ (1 - s) ≠ 0 :=
    one_sub_two_cpow_ne_zero_hi hs him
  have hEb := OnlineZetaEta6.etaEuler_engine_bound s hσ hσ1 50 hden
  have hbnd : ‖OnlineZetaEta6.etaEuler s 50 / (1 - (2 : ℂ) ^ (1 - s))‖
      ≥ ‖OnlineZetaEta6.etaEuler s 50‖ / ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
    rw [Complex.norm_div]
  have htri : ‖OnlineZetaEta6.etaEuler s 50 / (1 - (2 : ℂ) ^ (1 - s))‖
      ≤ ‖riemannZeta s‖
        + ‖riemannZeta s - OnlineZetaEta6.etaEuler s 50 / (1 - (2 : ℂ) ^ (1 - s))‖ := by
    have hcb : riemannZeta s
        - (riemannZeta s - OnlineZetaEta6.etaEuler s 50 / (1 - (2 : ℂ) ^ (1 - s)))
        = OnlineZetaEta6.etaEuler s 50 / (1 - (2 : ℂ) ^ (1 - s)) := by ring
    have h := norm_sub_le (riemannZeta s)
      (riemannZeta s - OnlineZetaEta6.etaEuler s 50 / (1 - (2 : ℂ) ^ (1 - s)))
    rw [hcb] at h
    exact h
  have hDhi : ‖1 - (2 : ℂ) ^ (1 - s)‖ ≤ 3 := by
    have h1 : ‖1 - (2 : ℂ) ^ (1 - s)‖ ≤ 1 + ‖(2 : ℂ) ^ (1 - s)‖ := by
      have h := norm_sub_le (1 : ℂ) ((2 : ℂ) ^ (1 - s))
      rwa [norm_one] at h
    have h2 : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
      have hb : (2 : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; ring
      rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      simp
    rw [h2] at h1
    have h3 : (2 : ℝ) ^ (1 - s.re) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : 1 - s.re ≤ 1)
      rwa [show (2 : ℝ) ^ (1 : ℝ) = 2 by norm_num] at h
    linarith
  have herrD : (1 / 2 : ℝ) ^ 50 * (1 / (s.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
        / ‖Complex.Gamma s‖ ≤ 18 / 2000 := by
    have hG : ‖Complex.Gamma s‖ > 40 / 10 ^ 15 := by
      have him' : (1411 : ℝ) / 100 ≤ s.im := him
      have h2 := im_le_709_50_hi hs him
      exact norm_Gamma_upper_band_hi hσ hσ1 him' h2
    have h1 : 1 / (s.re + ((50 : ℕ) : ℝ)) < 1 / 50 := by
      have h50 : ((50 : ℕ) : ℝ) = (50 : ℝ) := by norm_num
      rw [h50]
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    have hexp : Real.exp (-1) < (0.3678794412 : ℝ) := Real.exp_neg_one_lt_d9
    have hnum : (1 / 2 : ℝ) ^ 50 * (1 / (s.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
        < (1 / 2 : ℝ) ^ 50 * ((1 : ℝ) / 50 + 0.3678794412) :=
      mul_lt_mul_of_pos_left (add_lt_add h1 hexp) (by positivity)
    have hden2 : (1 / 2 : ℝ) ^ 50 * ((1 : ℝ) / 50 + 0.3678794412) / (40 / 10 ^ 15 : ℝ)
        ≤ 18 / 2000 := by norm_num
    calc (1 / 2 : ℝ) ^ 50 * (1 / (s.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
          / ‖Complex.Gamma s‖
        ≤ (1 / 2 : ℝ) ^ 50 * ((1 : ℝ) / 50 + 0.3678794412) / ‖Complex.Gamma s‖ := by
          apply div_le_div_of_nonneg_right (le_of_lt hnum) (le_trans (norm_nonneg _) (by linarith))
      _ ≤ (1 / 2 : ℝ) ^ 50 * ((1 : ℝ) / 50 + 0.3678794412) / (40 / 10 ^ 15 : ℝ) := by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_lt hG)
      _ ≤ 18 / 2000 := hden2
  have hzeta : ‖riemannZeta s‖ ≥ ‖OnlineZetaEta6.etaEuler s 50‖ / ‖1 - (2 : ℂ) ^ (1 - s)‖
      - (1 / 2 : ℝ) ^ 50 * (1 / (s.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
        / (‖Complex.Gamma s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖) := by
    linarith [hEb, hbnd, htri]
  have hDpos : 0 < ‖1 - (2 : ℂ) ^ (1 - s)‖ := norm_pos_iff.mpr hden
  have hprod : ‖riemannZeta s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖ ≥ 1 / 1000 := by
    have h1 : ‖riemannZeta s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖
        ≥ ‖OnlineZetaEta6.etaEuler s 50‖
          - (1 / 2 : ℝ) ^ 50 * (1 / (s.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
            / ‖Complex.Gamma s‖ := by
      have h2 := mul_le_mul_of_nonneg_right hzeta (le_of_lt hDpos)
      have hcast : (1 / 2 : ℝ) ^ 50 * (1 / (s.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
            / (‖Complex.Gamma s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖) * ‖1 - (2 : ℂ) ^ (1 - s)‖
          = (1 / 2 : ℝ) ^ 50 * (1 / (s.re + ((50 : ℕ) : ℝ)) + Real.exp (-1))
            / ‖Complex.Gamma s‖ := by
        field_simp
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hDpos), hcast] at h2
      exact h2
    linarith [h1, hE, herrD]
  calc (1 : ℝ) / 3000 = (1 / 1000 : ℝ) / 3 := by norm_num
    _ ≤ ‖riemannZeta s‖ * ‖1 - (2 : ℂ) ^ (1 - s)‖ / 3 := by linarith [hprod]
    _ ≤ ‖riemannZeta s‖ := by
        rw [mul_div_assoc]
        have h : ‖1 - (2 : ℂ) ^ (1 - s)‖ / 3 ≤ 1 := by linarith [hDhi]
        calc ‖riemannZeta s‖ * (‖1 - (2 : ℂ) ^ (1 - s)‖ / 3)
            ≤ ‖riemannZeta s‖ * 1 := by
              apply mul_le_mul_of_nonneg_left h (norm_nonneg _)
          _ = ‖riemannZeta s‖ := mul_one _

/-- **High-band absolute m-pinning at the GAP edge.**  For `s ∈ Metric.sphere C R`,
`0 < Re s ≤ 1` and `1411/100 ≤ Im s`, `‖ffun s‖ ≥ 1411/300000`.

From `norm_zeta_ge_high_band_hi` (`‖ζ s‖ ≥ 1/3000`) and `‖s - 1‖ ≥ |s.im - 1.im|
= s.im ≥ 1411/100` via `abs_im_le_norm`. -/
lemma norm_ffun_ge_high_band_abs_hi {s : ℂ} (hs : s ∈ Metric.sphere C R)
    (hσ : 0 < s.re) (hσ1 : s.re ≤ 1) (him : (1411 : ℝ) / 100 ≤ s.im) :
    ‖OnlineZetaPoleRemoved.ffun s‖ ≥ (1411 : ℝ) / 300000 := by
  have h1 : s ≠ 1 := by
    intro h
    rw [h] at him
    norm_num at him
  have hz := norm_zeta_ge_high_band_hi hs hσ hσ1 him
  have hsub : (1411 : ℝ) / 100 ≤ ‖s - 1‖ := by
    have hle : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
    have him' : (s - 1).im = s.im := by simp
    rw [him'] at hle
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s.im)] at hle
    linarith
  have hffun : ‖OnlineZetaPoleRemoved.ffun s‖
      = ‖s - 1‖ * ‖riemannZeta s‖ := by
    rw [OnlineZetaPoleRemoved.ffun_eq_off_one h1, norm_mul]
  rw [hffun]
  calc (1411 : ℝ) / 300000 = (1 / 3000) * (1411 / 100) := by norm_num
    _ ≤ ‖riemannZeta s‖ * (1411 / 100) := mul_le_mul_of_nonneg_right hz (by norm_num)
    _ ≤ ‖riemannZeta s‖ * ‖s - 1‖ := mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
    _ = ‖s - 1‖ * ‖riemannZeta s‖ := by ring

end OnlineZetaMpinHighBandHi2
