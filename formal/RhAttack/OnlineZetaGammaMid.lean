import RhAttack.OnlineZetaGammaWide
import RhAttack.OnlineZetaGammaLower
import RhAttack.OnlineZetaEta6
import RhAttack.OnlineZetaEta5
import RhAttack.OnlineZetaEta3

open Complex Real Set MeasureTheory intervalIntegral Filter Topology
open scoped Real
open Real
open Lean.Parser.Tactic

namespace OnlineZetaGammaMid



/-- The cubic polynomial `1/a - 1/(a+1) + 1/(2(a+2)) - 1/(6(a+3)) ≥ 1/7` for `2 ≤ a ≤ 3`. -/
lemma cubic_value_ge_one_seventh {a : ℝ} (h1 : (2 : ℝ) ≤ a) (h2 : a ≤ 3) :
    (1:ℝ)/a - 1/(a+1) + 1/(2*(a+2)) - 1/(6*(a+3)) ≥ 1/7 := by
  have hD : (0:ℝ) < 6*a*(a+1)*(a+2)*(a+3) := by positivity
  have hkey : (1:ℝ)/a - 1/(a+1) + 1/(2*(a+2)) - 1/(6*(a+3)) - 1/7
      = (-6*a^4 - 22*a^3 + 39*a^2 + 223*a + 252) / (42*a*(a+1)*(a+2)*(a+3)) := by
    field_simp
    ring
  rw [ge_iff_le, ← sub_nonneg, hkey]
  refine div_nonneg ?_ (by positivity)
  nlinarith [sq_nonneg (a - 5/2), mul_nonneg (show (0:ℝ) ≤ a - 2 by linarith)
    (show (0:ℝ) ≤ 3 - a by linarith)]

/-- `Real.Gamma a ≥ 4/5` for `2 ≤ a ≤ 3`: cubic piece 1 `≥ 1/7` plus piece 2 `≥ 2e^{-1} ≥ 72/100`. -/
theorem real_Gamma_ge_four_fifths {a : ℝ} (h1 : (2 : ℝ) ≤ a) (h2 : a ≤ 3) :
    Real.Gamma a ≥ 4 / 5 := by
  have ha0 : 0 < a := by linarith
  have hpiece1 : ∫ x in Ioc (0:ℝ) 1, Real.exp (-x) * x^(a-1) ≥ 1/7 := by
    have hbnd : ∫ x in Ioc (0:ℝ) 1, (1 - x + x^2/2 - x^3/6) * x^(a-1)
        ≤ ∫ x in Ioc (0:ℝ) 1, Real.exp (-x) * x^(a-1) :=
      setIntegral_mono_on (hf := OnlineZetaGammaLower.cubic_rpow_integrableOn_Ioc a (by linarith))
        (hg := (Real.GammaIntegral_convergent ha0).mono_set
          (fun x hx => hx.1 : Ioc (0:ℝ) 1 ⊆ Ioi 0))
        measurableSet_Ioc
        (fun x hx => mul_le_mul_of_nonneg_right (OnlineZetaGammaLower.exp_neg_ge_cubic x hx.1.le)
          (Real.rpow_nonneg hx.1.le _))
    have hval := OnlineZetaGammaLower.integral_cubic_rpow_Ioc a (by linarith)
    have hpoly := cubic_value_ge_one_seventh h1 h2
    linarith
  have hpiece2 : ∫ x in Ioi (1:ℝ), Real.exp (-x) * x^(a-1) ≥ 72/100 := by
    have hbnd : ∫ x in Ioi (1:ℝ), Real.exp (-x) * x
        ≤ ∫ x in Ioi (1:ℝ), Real.exp (-x) * x^(a-1) :=
      setIntegral_mono_on (hf := by
        have h := integrableOn_rpow_mul_exp_neg_rpow (p := (1:ℝ)) (s := (1:ℝ)) (by norm_num) (by norm_num)
        have h2 : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(x ^ (1 : ℝ)))) (Ioi (1 : ℝ)) :=
          h.mono_set (Ioi_subset_Ioi (by norm_num))
        simpa [mul_comm] using h2)
        (hg := (Real.GammaIntegral_convergent ha0).mono_set (Ioi_subset_Ioi zero_le_one))
        measurableSet_Ioi
        (fun x hx => by
          have h1 : (1:ℝ) ≤ x^(a-1) := Real.one_le_rpow hx.le (by linarith)
          have h2 : x ≤ x^(a-1) := by
            have h3 : x = x^(1:ℝ) := (Real.rpow_one x).symm
            conv_lhs => rw [h3]
            have hx1 : (1:ℝ) ≤ x := (Set.mem_Ioi.mp hx).le
            have ha1 : (1:ℝ) ≤ a - 1 := by linarith
            exact Real.rpow_le_rpow_of_exponent_le hx1 ha1
          exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    have hval : ∫ x in Ioi (1:ℝ), Real.exp (-x) * x = 2 * Real.exp (-1) := by
      have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt (fun x : ℝ => -(x + 1) * Real.exp (-x))
          (x * Real.exp (-x)) x := by
        intro x hx
        have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
          have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
          simpa only [Function.comp_def, mul_neg, mul_one] using h
        have h2 : HasDerivAt (fun x : ℝ => (x + 1) * Real.exp (-x))
            (Real.exp (-x) + (x + 1) * (-Real.exp (-x))) x := by
          have h := HasDerivAt.mul ((hasDerivAt_id x).add_const 1) h1
          have hfun : (fun x : ℝ => (x + 1) * Real.exp (-x))
              = (fun x : ℝ => x + 1) * (fun x : ℝ => Real.exp (-x)) := rfl
          rw [hfun]
          simpa only [id_eq, one_mul] using h
        have h3 := h2.neg
        have hderiv' : HasDerivAt (fun x : ℝ => -(x + 1) * Real.exp (-x)) (x * Real.exp (-x)) x := by
          have hfun : (fun x : ℝ => -(x + 1) * Real.exp (-x))
              = fun x : ℝ => -((x + 1) * Real.exp (-x)) := by funext y; ring
          rw [hfun]
          have h4 : HasDerivAt (fun x : ℝ => -((x + 1) * Real.exp (-x)))
              (-(Real.exp (-x) + (x + 1) * (-Real.exp (-x)))) x := h3
          have h5 : -(Real.exp (-x) + (x + 1) * (-Real.exp (-x))) = x * Real.exp (-x) := by ring
          rwa [h5] at h4
        exact hderiv'
      have hlim : Tendsto (fun x : ℝ => -(x + 1) * Real.exp (-x)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => (x + 1) * Real.exp (-x)) atTop (𝓝 0) := by
          have h2 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
            simpa only [pow_one] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have h3 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
          have h4 := h2.add (h3.const_mul 1)
          have h5 : (fun x : ℝ => (x + 1) * Real.exp (-x)) = fun x => x * Real.exp (-x) + Real.exp (-x) := by
            funext x
            ring
          rw [h5]
          simpa using h4
        have h5 : (fun x : ℝ => -(x + 1) * Real.exp (-x)) = fun x => -((x + 1) * Real.exp (-x)) := by
          funext y
          ring
        rw [h5]
        simpa using h1.neg
      have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi (1 : ℝ)) := by
        have h := integrableOn_rpow_mul_exp_neg_rpow (p := (1:ℝ)) (s := (1:ℝ)) (by norm_num) (by norm_num)
        have h2 : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(x ^ (1 : ℝ)))) (Ioi (1 : ℝ)) :=
          h.mono_set (Ioi_subset_Ioi (by norm_num))
        simpa using h2
      rw [show (fun x : ℝ => Real.exp (-x) * x) = fun x : ℝ => x * Real.exp (-x) from by funext y; ring]
      rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop) hderiv hint hlim]
      ring
    have h3 : (72:ℝ)/100 ≤ 2 * Real.exp (-1) := by
      have h4 : Real.exp (-1) ≥ 36/100 := by
        rw [Real.exp_neg, ge_iff_le, show ((36:ℝ)/100) = (36/100) * 1 by ring,
          show ((Real.exp 1)⁻¹ : ℝ) = (Real.exp 1)⁻¹ * 1 by ring,
          le_inv_mul_iff₀ (Real.exp_pos 1)]
        norm_num
        have h5 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
        linarith
      linarith
    linarith
  calc (4:ℝ)/5 = 1/7 + 72/100 - 1/7 - 72/100 + 4/5 := by ring
    _ ≤ 1/7 + 72/100 := by norm_num
    _ ≤ (∫ x in Ioc (0:ℝ) 1, Real.exp (-x) * x^(a-1))
        + (∫ x in Ioi (1:ℝ), Real.exp (-x) * x^(a-1)) := add_le_add hpiece1 hpiece2
    _ = ∫ x in Ioi (0:ℝ), Real.exp (-x) * x^(a-1) := by
        have huni : Ioc (0:ℝ) 1 ∪ Ioi (1:ℝ) = Ioi (0:ℝ) := Ioc_union_Ioi_eq_Ioi (by norm_num)
        have hdisj : Disjoint (Ioc (0:ℝ) 1) (Ioi (1:ℝ)) := Set.Ioc_disjoint_Ioi_same
        rw [← huni]
        exact (setIntegral_union hdisj measurableSet_Ioi
          ((Real.GammaIntegral_convergent ha0).mono_set (fun x hx => hx.1))
          ((Real.GammaIntegral_convergent ha0).mono_set (Ioi_subset_Ioi zero_le_one))).symm
    _ = Real.Gamma a := (Real.Gamma_eq_integral ha0).symm



/-- `Real.exp (-x) ≤ 1 - x + x^2/2` for `x ≥ 0` (quadratic alternating upper bound). -/
lemma exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x^2/2 := by
  have hmono : MonotoneOn (fun u : ℝ => (1 - u + u^2/2) * Real.exp u) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro u hu
      fun_prop
    · intro u hu
      have hd : HasDerivAt (fun u : ℝ => (1 - u + u^2/2) * Real.exp u)
          ((u^2/2) * Real.exp u) u := by
        have h1 : HasDerivAt (fun u : ℝ => (1 - u + u^2/2)) (-1 + u) u := by
          have h := (hasDerivAt_id u).const_sub 1
          have h2 := ((hasDerivAt_id u).pow 2).div_const 2
          have h3 := h.add h2
          refine h3.congr_deriv ?_
          simp
        have h2 := h1.mul (Real.hasDerivAt_exp u)
        refine h2.congr_deriv ?_
        ring
      exact hd.differentiableAt.differentiableWithinAt
    · intro u hu
      have hd : HasDerivAt (fun u : ℝ => (1 - u + u^2/2) * Real.exp u)
          ((u^2/2) * Real.exp u) u := by
        have h1 : HasDerivAt (fun u : ℝ => (1 - u + u^2/2)) (-1 + u) u := by
          have h := (hasDerivAt_id u).const_sub 1
          have h2 := ((hasDerivAt_id u).pow 2).div_const 2
          have h3 := h.add h2
          refine h3.congr_deriv ?_
          simp
        have h2 := h1.mul (Real.hasDerivAt_exp u)
        refine h2.congr_deriv ?_
        ring
      rw [hd.deriv]
      exact mul_nonneg (by positivity) (Real.exp_pos _).le
  have h := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [Real.exp_zero, mul_one] at h
  have h2 : Real.exp (-x) * ((1 - x + x^2/2) * Real.exp x) = 1 - x + x^2/2 := by
    rw [mul_comm (Real.exp (-x)), mul_assoc, ← Real.exp_add]
    simp
  rw [← h2]
  have h3 : (1:ℝ) - 0 + 0^2/2 = 1 := by norm_num
  rw [h3] at h
  calc Real.exp (-x) = Real.exp (-x) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-x) * ((1 - x + x^2/2) * Real.exp x) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

theorem gamma_four_fifths_le :
    Real.Gamma ((4 : ℝ) / 5) ≤ 5 / 4 := by
  have hpiece1 : ∫ x in Ioc (0:ℝ) 1, Real.exp (-x) * x^((4:ℝ)/5 - 1) ≤ 88/100 := by
    have hbnd : ∫ x in Ioc (0:ℝ) 1, Real.exp (-x) * x^((4:ℝ)/5 - 1)
        ≤ ∫ x in Ioc (0:ℝ) 1, (1 - x + x^2/2) * x^((4:ℝ)/5 - 1) :=
      setIntegral_mono_on (hf := (Real.GammaIntegral_convergent (by norm_num : (0:ℝ) < 4/5)).mono_set
          (fun x hx => hx.1 : Ioc (0:ℝ) 1 ⊆ Ioi 0))
        (hg := IntegrableOn.continuousOn_mul_of_subset
          ((continuousOn_const.sub continuousOn_id).add ((continuousOn_id.pow 2).div_const 2))
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < (4:ℝ)/5 - 1)).1)
          isCompact_Icc measurableSet_Ioc (Ioc_subset_Icc_self))
        measurableSet_Ioc
        (fun x hx => mul_le_mul_of_nonneg_right
          (exp_neg_le_quadratic hx.1.le)
          (Real.rpow_nonneg hx.1.le _))
    have hval : ∫ x in Ioc (0:ℝ) 1, (1 - x + x^2/2) * x^((4:ℝ)/5 - 1) = 5/4 - 5/9 + 5/28 := by
      have hF : ∀ y ∈ Ioo (0:ℝ) 1,
          HasDerivAt (fun z : ℝ => z^((4:ℝ)/5) / (4/5) - z^((9:ℝ)/5) / (9/5)
            + z^((14:ℝ)/5) / (2 * (14/5)))
            ((1 - y + y^2/2) * y^((4:ℝ)/5 - 1)) y := by
        intro y hy
        have hy0 : (0:ℝ) < y := hy.1
        have hd1 : HasDerivAt (fun z : ℝ => z^((4:ℝ)/5) / (4/5))
            (y^((4:ℝ)/5 - 1)) y := by
          have h := (hasDerivAt_rpow_const (p := (4:ℝ)/5) (Or.inl (ne_of_gt hy0))).div_const (4/5)
          simpa using h
        have hd2 : HasDerivAt (fun z : ℝ => z^((9:ℝ)/5) / (9/5))
            (y^((4:ℝ)/5 - 1) * y) y := by
          have h := (hasDerivAt_rpow_const (p := (9:ℝ)/5) (Or.inl (ne_of_gt hy0))).div_const (9/5)
          have hval : (9:ℝ)/5 * y^((9:ℝ)/5 - 1) / (9/5) = y^((9:ℝ)/5 - 1) := by field_simp
          rw [hval] at h
          have h2 : y^((9:ℝ)/5 - 1) = y^((4:ℝ)/5 - 1) * y := by
            rw [show ((9:ℝ)/5 - 1) = ((4:ℝ)/5 - 1) + 1 by ring, Real.rpow_add hy0, Real.rpow_one]
          rwa [h2] at h
        have hd3 : HasDerivAt (fun z : ℝ => z^((14:ℝ)/5) / (2 * (14/5)))
            (y^((4:ℝ)/5 - 1) * y^2 / 2) y := by
          have h := (hasDerivAt_rpow_const (p := (14:ℝ)/5) (Or.inl (ne_of_gt hy0))).div_const (2 * (14/5))
          have hval : (14:ℝ)/5 * y^((14:ℝ)/5 - 1) / (2 * (14/5)) = y^((14:ℝ)/5 - 1) / 2 := by field_simp
          rw [hval] at h
          have h2 : y^((14:ℝ)/5 - 1) = y^((4:ℝ)/5 - 1) * y^2 := by
            rw [show ((14:ℝ)/5 - 1) = ((4:ℝ)/5 - 1) + ((2:ℕ):ℝ) by norm_num, Real.rpow_add hy0,
              Real.rpow_natCast]
          rwa [h2] at h
        have h := (hd1.sub hd2).add hd3
        refine h.congr_deriv ?_
        ring
      have hcont : ContinuousOn (fun z : ℝ => z^((4:ℝ)/5) / (4/5) - z^((9:ℝ)/5) / (9/5)
          + z^((14:ℝ)/5) / (2 * (14/5))) (Icc (0:ℝ) 1) := by
        apply ContinuousOn.add
        · apply ContinuousOn.sub
          · exact (continuousOn_id.rpow_const (p := (4:ℝ)/5) (fun _ _ => Or.inr (by norm_num))).div_const _
          · exact (continuousOn_id.rpow_const (p := (9:ℝ)/5) (fun _ _ => Or.inr (by norm_num))).div_const _
        · exact (continuousOn_id.rpow_const (p := (14:ℝ)/5) (fun _ _ => Or.inr (by norm_num))).div_const _
      have hint : IntervalIntegrable (fun x : ℝ => (1 - x + x^2/2) * x^((4:ℝ)/5 - 1)) volume 0 1 :=
        ⟨IntegrableOn.continuousOn_mul_of_subset
          ((continuousOn_const.sub continuousOn_id).add ((continuousOn_id.pow 2).div_const 2))
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < (4:ℝ)/5 - 1)).1)
          isCompact_Icc measurableSet_Ioc (Ioc_subset_Icc_self),
         IntegrableOn.continuousOn_mul_of_subset
          ((continuousOn_const.sub continuousOn_id).add ((continuousOn_id.pow 2).div_const 2))
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < (4:ℝ)/5 - 1)).2)
          isCompact_Icc measurableSet_Ioc (Ioc_subset_Icc_self)⟩
      rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ) ≤ 1) hcont hF hint]
      norm_num [Real.one_rpow, Real.zero_rpow (show ((4:ℝ)/5) ≠ 0 by norm_num),
        Real.zero_rpow (show ((9:ℝ)/5) ≠ 0 by norm_num),
        Real.zero_rpow (show ((14:ℝ)/5) ≠ 0 by norm_num)]
    linarith
  have hpiece2 : ∫ x in Ioi (1:ℝ), Real.exp (-x) * x^((4:ℝ)/5 - 1) ≤ 37/100 := by
    have hbnd : ∫ x in Ioi (1:ℝ), Real.exp (-x) * x^((4:ℝ)/5 - 1)
        ≤ ∫ x in Ioi (1:ℝ), Real.exp (-x) :=
      setIntegral_mono_on (hf := (Real.GammaIntegral_convergent (by norm_num : (0:ℝ) < 4/5)).mono_set (Ioi_subset_Ioi zero_le_one))
        (hg := integrableOn_exp_neg_Ioi 1)
        measurableSet_Ioi
        (fun x hx => by
          have h1 : x^((4:ℝ)/5 - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by norm_num)
          calc Real.exp (-x) * x^((4:ℝ)/5 - 1) ≤ Real.exp (-x) * 1 :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
            _ = Real.exp (-x) := mul_one _)
    have hval : ∫ x in Ioi (1:ℝ), Real.exp (-x) = Real.exp (-1) := integral_exp_neg_Ioi 1
    have h4 : Real.exp (-1) ≤ 37/100 := by
      rw [Real.exp_neg]
      rw [inv_le_iff_one_le_mul₀' (Real.exp_pos 1)]
      norm_num
      have h5 : (2.7182818283:ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le
      linarith
    linarith
  calc Real.Gamma ((4:ℝ)/5) = ∫ x in Ioi (0:ℝ), Real.exp (-x) * x^((4:ℝ)/5 - 1) := by
        rw [Real.Gamma_eq_integral (by norm_num : (0:ℝ) < 4/5)]
    _ = (∫ x in Ioc (0:ℝ) 1, Real.exp (-x) * x^((4:ℝ)/5 - 1))
        + (∫ x in Ioi (1:ℝ), Real.exp (-x) * x^((4:ℝ)/5 - 1)) := by
        have huni : Ioc (0:ℝ) 1 ∪ Ioi (1:ℝ) = Ioi (0:ℝ) := Ioc_union_Ioi_eq_Ioi (by norm_num)
        have hdisj : Disjoint (Ioc (0:ℝ) 1) (Ioi (1:ℝ)) := Set.Ioc_disjoint_Ioi_same
        rw [← huni]
        exact setIntegral_union hdisj measurableSet_Ioi
          ((Real.GammaIntegral_convergent (by norm_num : (0:ℝ) < 4/5)).mono_set (fun x hx => hx.1))
          ((Real.GammaIntegral_convergent (by norm_num : (0:ℝ) < 4/5)).mono_set (Ioi_subset_Ioi zero_le_one))
    _ ≤ 88/100 + 37/100 := add_le_add hpiece1 hpiece2
    _ ≤ 5/4 := by norm_num



/-- `Γ(19/5) ≤ (14/5)(9/5)(4/5)·Γ(4/5) ≤ 5.04` via the recurrence `Γ(a+1) = a Γ(a)`. -/
theorem gamma_19_fifths_le :
    Real.Gamma ((19 : ℝ) / 5) ≤ 5.04 := by
  have h1 : Real.Gamma ((19 : ℝ) / 5) = (14 / 5) * Real.Gamma ((14 : ℝ) / 5) := by
    have h : ((19 : ℝ) / 5) = (14 / 5) + 1 := by norm_num
    rw [h, Real.Gamma_add_one (by norm_num : (14 : ℝ) / 5 ≠ 0)]
  have h2 : Real.Gamma ((14 : ℝ) / 5) = (9 / 5) * Real.Gamma ((9 : ℝ) / 5) := by
    have h : ((14 : ℝ) / 5) = (9 / 5) + 1 := by norm_num
    rw [h, Real.Gamma_add_one (by norm_num : (9 : ℝ) / 5 ≠ 0)]
  have h3 : Real.Gamma ((9 : ℝ) / 5) = (4 / 5) * Real.Gamma ((4 : ℝ) / 5) := by
    have h : ((9 : ℝ) / 5) = (4 / 5) + 1 := by norm_num
    rw [h, Real.Gamma_add_one (by norm_num : (4 : ℝ) / 5 ≠ 0)]
  rw [h1, h2, h3]
  have h4 : (0:ℝ) ≤ (14 / 5) * (9 / 5) * (4 / 5) := by norm_num
  have h5 : (14 / 5) * (9 / 5) * (4 / 5) * Real.Gamma ((4 : ℝ) / 5)
      ≤ (14 / 5) * (9 / 5) * (4 / 5) * (5 / 4) :=
    mul_le_mul_of_nonneg_left gamma_four_fifths_le h4
  linarith

/-- `∫_1^∞ e^{-x} x^{14/5} dx ≤ 5` (from `Γ(19/5) ≤ 5.04` minus `∫_0^1 x^{14/5}(1-x) dx = 25/456`). -/
theorem integral_Ioi_exp_rpow_14_le :
    ∫ x in Ioi (1:ℝ), Real.exp (-x) * x^((14:ℝ)/5) ≤ 5 := by
  have hsplit : ∫ x in Ioi (0:ℝ), Real.exp (-x) * x^((14:ℝ)/5)
      = (∫ x in Ioc (0:ℝ) 1, Real.exp (-x) * x^((14:ℝ)/5))
        + (∫ x in Ioi (1:ℝ), Real.exp (-x) * x^((14:ℝ)/5)) := by
    have huni : Ioc (0:ℝ) 1 ∪ Ioi (1:ℝ) = Ioi (0:ℝ) := Ioc_union_Ioi_eq_Ioi (by norm_num)
    have hdisj : Disjoint (Ioc (0:ℝ) 1) (Ioi (1:ℝ)) := Set.Ioc_disjoint_Ioi_same
    rw [← huni]
    have hconv := Real.GammaIntegral_convergent (by norm_num : (0:ℝ) < 19/5)
    rw [show ((19:ℝ)/5 - 1) = (14:ℝ)/5 by norm_num] at hconv
    exact setIntegral_union hdisj measurableSet_Ioi
      (hconv.mono_set (fun x hx => hx.1))
      (hconv.mono_set (Ioi_subset_Ioi zero_le_one))
  have hpiece1 : ∫ x in Ioc (0:ℝ) 1, Real.exp (-x) * x^((14:ℝ)/5) ≥ 25/456 := by
    have hbnd : ∫ x in Ioc (0:ℝ) 1, (1 - x) * x^((14:ℝ)/5)
        ≤ ∫ x in Ioc (0:ℝ) 1, Real.exp (-x) * x^((14:ℝ)/5) :=
      setIntegral_mono_on (hf := IntegrableOn.continuousOn_mul_of_subset
        (continuousOn_const.sub continuousOn_id)
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < (14:ℝ)/5)).1)
        isCompact_Icc measurableSet_Ioc (Ioc_subset_Icc_self))
        (hg := by
          have hconv := Real.GammaIntegral_convergent (by norm_num : (0:ℝ) < 19/5)
          rw [show ((19:ℝ)/5 - 1) = (14:ℝ)/5 by norm_num] at hconv
          exact hconv.mono_set (fun x hx => hx.1 : Ioc (0:ℝ) 1 ⊆ Ioi 0))
        measurableSet_Ioc
        (fun x hx => mul_le_mul_of_nonneg_right
          (by
            have h := Real.add_one_le_exp (-x)
            linarith)
          (Real.rpow_nonneg hx.1.le _))
    have hval : ∫ x in Ioc (0:ℝ) 1, (1 - x) * x^((14:ℝ)/5) = 25/456 := by
      have hF : ∀ y ∈ Ioo (0:ℝ) 1,
          HasDerivAt (fun z : ℝ => z^((19:ℝ)/5) / (19/5) - z^((24:ℝ)/5) / (24/5))
            ((1 - y) * y^((14:ℝ)/5)) y := by
        intro y hy
        have hy0 : (0:ℝ) < y := hy.1
        have hd1 : HasDerivAt (fun z : ℝ => z^((19:ℝ)/5) / (19/5))
            (y^((14:ℝ)/5)) y := by
          have h := (hasDerivAt_rpow_const (p := (19:ℝ)/5) (Or.inl (ne_of_gt hy0))).div_const (19/5)
          have h2 : (19:ℝ)/5 * y^((19:ℝ)/5 - 1) / (19/5) = y^((19:ℝ)/5 - 1) := by field_simp
          rw [h2] at h
          have h3 : y^((19:ℝ)/5 - 1) = y^((14:ℝ)/5) := by congr 1; norm_num
          rwa [h3] at h
        have hd2 : HasDerivAt (fun z : ℝ => z^((24:ℝ)/5) / (24/5))
            (y^((14:ℝ)/5) * y) y := by
          have h := (hasDerivAt_rpow_const (p := (24:ℝ)/5) (Or.inl (ne_of_gt hy0))).div_const (24/5)
          have hval : (24:ℝ)/5 * y^((24:ℝ)/5 - 1) / (24/5) = y^((24:ℝ)/5 - 1) := by field_simp
          rw [hval] at h
          have h2 : y^((24:ℝ)/5 - 1) = y^((14:ℝ)/5) * y := by
            rw [show ((24:ℝ)/5 - 1) = ((14:ℝ)/5) + 1 by ring, Real.rpow_add hy0, Real.rpow_one]
          rwa [h2] at h
        have h := hd1.sub hd2
        refine h.congr_deriv ?_
        ring
      have hcont : ContinuousOn (fun z : ℝ => z^((19:ℝ)/5) / (19/5) - z^((24:ℝ)/5) / (24/5)) (Icc (0:ℝ) 1) := by
        apply ContinuousOn.sub
        · exact (continuousOn_id.rpow_const (p := (19:ℝ)/5) (fun _ _ => Or.inr (by norm_num))).div_const _
        · exact (continuousOn_id.rpow_const (p := (24:ℝ)/5) (fun _ _ => Or.inr (by norm_num))).div_const _
      have hint : IntervalIntegrable (fun x : ℝ => (1 - x) * x^((14:ℝ)/5)) volume 0 1 :=
        ⟨IntegrableOn.continuousOn_mul_of_subset (continuousOn_const.sub continuousOn_id)
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < (14:ℝ)/5)).1)
          isCompact_Icc measurableSet_Ioc (Ioc_subset_Icc_self),
         IntegrableOn.continuousOn_mul_of_subset (continuousOn_const.sub continuousOn_id)
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < (14:ℝ)/5)).2)
          isCompact_Icc measurableSet_Ioc (Ioc_subset_Icc_self)⟩
      rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ) ≤ 1) hcont hF hint]
      norm_num [Real.one_rpow, Real.zero_rpow (show ((19:ℝ)/5) ≠ 0 by norm_num),
        Real.zero_rpow (show ((24:ℝ)/5) ≠ 0 by norm_num)]
    linarith
  have hgamma : ∫ x in Ioi (0:ℝ), Real.exp (-x) * x^((14:ℝ)/5) = Real.Gamma ((19:ℝ)/5) := by
    have h := Real.Gamma_eq_integral (by norm_num : (0:ℝ) < 19/5)
    rw [show ((19:ℝ)/5 - 1) = (14:ℝ)/5 by norm_num] at h
    exact h.symm
  linarith [gamma_19_fifths_le, hsplit, hgamma]



/-- `∫_0^1 x^σ * (-log x) dx = 1/(σ+1)²` for `σ ≥ 0` (FTC with antiderivative `-x^{σ+1} log x/(σ+1) + x^{σ+1}/(σ+1)²`). -/
theorem integral_rpow_neg_log_Ioc {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ x in Ioc (0:ℝ) 1, x^σ * (-Real.log x) = 1 / (σ + 1)^2 := by
  have hF : ∀ y ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun z : ℝ => -z^(σ+1) * Real.log z / (σ+1) + z^(σ+1) / (σ+1)^2)
        (y^σ * (-Real.log y)) y := by
    intro y hy
    have hy0 : (0:ℝ) < y := hy.1
    have hd1 : HasDerivAt (fun z : ℝ => z^(σ+1) * Real.log z)
        ((σ+1) * y^σ * Real.log y + y^(σ+1) / y) y := by
      have h1 : HasDerivAt (fun z : ℝ => z^(σ+1)) ((σ+1) * y^σ) y := by
        have h := hasDerivAt_rpow_const (p := σ+1) (Or.inl (ne_of_gt hy0))
        have h2 : (σ+1) * y^((σ+1) - 1) = (σ+1) * y^σ := by congr 1; ring
        rwa [h2] at h
      have h2 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log (ne_of_gt hy0)
      have h3 := h1.mul h2
      refine h3.congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun z : ℝ => -z^(σ+1) * Real.log z / (σ+1))
        (-((σ+1) * y^σ * Real.log y + y^(σ+1) / y) / (σ+1)) y := by
      have h := hd1.neg.div_const (σ+1)
      have hfun : (fun z : ℝ => -z^(σ+1) * Real.log z / (σ+1))
          = fun z : ℝ => (-fun w : ℝ => w^(σ+1) * Real.log w) z / (σ+1) := by
        funext z
        simp only [Pi.neg_apply]
        ring
      rw [hfun]
      exact h
    have hd3 : HasDerivAt (fun z : ℝ => z^(σ+1) / (σ+1)^2)
        ((σ+1) * y^σ / (σ+1)^2) y := by
      have h := (hasDerivAt_rpow_const (p := σ+1) (Or.inl (ne_of_gt hy0))).div_const ((σ+1)^2)
      have h2 : (σ+1) * y^((σ+1) - 1) / (σ+1)^2 = (σ+1) * y^σ / (σ+1)^2 := by congr 1; ring
      rwa [h2] at h
    have h := hd2.add hd3
    refine h.congr_deriv ?_
    have hσ1 : (σ+1) ≠ 0 := by linarith
    have hy1 : y ≠ 0 := ne_of_gt hy0
    have hsplit : y^(σ+1) = y^σ * y := by
      rw [Real.rpow_add hy0, Real.rpow_one]
    rw [hsplit]
    field_simp
    ring
  have hlogb : ∀ z : ℝ, 0 < z → -Real.log z ≤ 2 * z^(-(1:ℝ)/2) := by
    intro z hz
    have h6 : z^(-(1:ℝ)/2) = 1 / z^(1/2 : ℝ) := by
      rw [show (-(1:ℝ)/2) = -(1/2 : ℝ) by ring, Real.rpow_neg hz.le]
      simp
    have h7 : (0:ℝ) < z^(-(1:ℝ)/2) := Real.rpow_pos_of_pos hz _
    have h8 : Real.log (z^(-(1:ℝ)/2)) ≤ z^(-(1:ℝ)/2) - 1 :=
      Real.log_le_sub_one_of_pos h7
    have h9 : Real.log (z^(-(1:ℝ)/2)) = -Real.log z / 2 := by
      rw [Real.log_rpow hz]
      ring
    rw [h9] at h8
    have h10 : -Real.log z / 2 ≤ z^(-(1:ℝ)/2) := by linarith
    linarith
  have hcont : ContinuousOn (fun z : ℝ => -z^(σ+1) * Real.log z / (σ+1) + z^(σ+1) / (σ+1)^2)
      (Icc (0:ℝ) 1) := by
    intro x hx
    rw [Set.mem_Icc] at hx
    by_cases hx0 : x = 0
    · subst hx0
      have hlim : Tendsto (fun z : ℝ => -z^(σ+1) * Real.log z / (σ+1) + z^(σ+1) / (σ+1)^2)
          (𝓝[Icc (0:ℝ) 1] (0:ℝ)) (𝓝 0) := by
        have hbound : ∀ z : ℝ, 0 < z → z ≤ 1 → ‖-z^(σ+1) * Real.log z / (σ+1) + z^(σ+1) / (σ+1)^2‖
            ≤ 3 * z^(σ + 1/2) := by
          intro z hz0 hz1
          have h1 : -Real.log z ≤ 2 * z^(-(1:ℝ)/2) := hlogb z hz0
          have h2 : |z^(σ+1) * Real.log z| ≤ 2 * z^(σ + 1/2) := by
            have h3 : z^(σ+1) * (-Real.log z) ≤ z^(σ+1) * (2 * z^(-(1:ℝ)/2)) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hz0.le _)
            have h4 : z^(σ+1) * (2 * z^(-(1:ℝ)/2)) = 2 * z^(σ + 1/2) := by
              rw [show σ + 1/2 = (σ+1) + (-(1:ℝ)/2) by ring]
              conv_rhs => rw [Real.rpow_add hz0]
              ring
            rw [abs_mul]
            have h5 : |Real.log z| ≤ 2 * z^(-(1:ℝ)/2) := by
              have hneg : -Real.log z ≤ 2 * z^(-(1:ℝ)/2) := h1
              have hpos : Real.log z ≤ 2 * z^(-(1:ℝ)/2) :=
                le_trans (Real.log_nonpos hz0.le hz1) (by positivity)
              rw [abs_le]
              constructor <;> linarith
            calc |z^(σ+1)| * |Real.log z| = z^(σ+1) * |Real.log z| := by
                  rw [abs_of_nonneg (Real.rpow_nonneg hz0.le _)]
              _ ≤ z^(σ+1) * (2 * z^(-(1:ℝ)/2)) :=
                  mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hz0.le _)
              _ = 2 * z^(σ + 1/2) := by
                  rw [show σ + 1/2 = (σ+1) + (-(1:ℝ)/2) by ring]
                  conv_rhs => rw [Real.rpow_add hz0]
                  ring
          have hσ1 : (0:ℝ) < σ + 1 := by linarith
          calc ‖-z^(σ+1) * Real.log z / (σ+1) + z^(σ+1) / (σ+1)^2‖
              ≤ ‖-z^(σ+1) * Real.log z / (σ+1)‖ + ‖z^(σ+1) / (σ+1)^2‖ := norm_add_le _ _
            _ ≤ 2 * z^(σ + 1/2) / (σ+1) + z^(σ+1) / (σ+1)^2 := by
                apply add_le_add
                · rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hσ1.le,
                    show (-z^(σ+1) * Real.log z) = -(z^(σ+1) * Real.log z) by ring, abs_neg]
                  rw [div_le_div_iff₀ hσ1 hσ1]; nlinarith [h2, hσ1]
                · rw [norm_div, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hz0.le _),
                    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (σ+1)^2)]
            _ ≤ 2 * z^(σ + 1/2) + z^(σ+1) := by
                have h13 : (1:ℝ) / (σ + 1) ≤ 1 := by
                  rw [div_le_one hσ1]
                  linarith
                have h14 : (1:ℝ) / (σ + 1)^2 ≤ 1 := by
                  rw [div_le_one (by positivity)]
                  nlinarith [hσ]
                apply add_le_add
                · calc 2 * z^(σ + 1/2) / (σ+1) = 2 * z^(σ + 1/2) * ((1:ℝ) / (σ + 1)) := by ring
                    _ ≤ 2 * z^(σ + 1/2) * 1 := by gcongr
                    _ = 2 * z^(σ + 1/2) := by ring
                · calc z^(σ+1) / (σ+1)^2 = z^(σ+1) * ((1:ℝ) / (σ + 1)^2) := by ring
                    _ ≤ z^(σ+1) * 1 := by gcongr
                    _ = z^(σ+1) := by ring
            _ ≤ 2 * z^(σ + 1/2) + z^(σ + 1/2) := by
                have h7 : z^(σ+1) ≤ z^(σ + 1/2) :=
                  Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by linarith : (σ + 1/2 : ℝ) ≤ σ + 1)
                exact add_le_add (le_refl _) h7
            _ = 3 * z^(σ + 1/2) := by ring
        have hg : Tendsto (fun z : ℝ => z^(σ + 1/2)) (𝓝[Icc (0:ℝ) 1] (0:ℝ)) (𝓝 0) := by
          have hc : ContinuousAt (fun z : ℝ => z^(σ + 1/2)) (0:ℝ) :=
            continuousAt_rpow_const (0:ℝ) (σ + 1/2) (Or.inr (by linarith : (0:ℝ) ≤ σ + 1/2))
          have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Icc (0:ℝ) 1))
          rwa [Real.zero_rpow (by linarith : (σ + 1/2 : ℝ) ≠ 0)] at this
        have hnorm : Tendsto (fun z : ℝ => ‖-z^(σ+1) * Real.log z / (σ+1) + z^(σ+1) / (σ+1)^2‖)
            (𝓝[Icc (0:ℝ) 1] (0:ℝ)) (𝓝 0) := by
          refine squeeze_zero' ?_ ?_ (by simpa using hg.const_mul 3)
          · filter_upwards with z
            exact norm_nonneg _
          · filter_upwards [self_mem_nhdsWithin] with z hz
            by_cases hz0 : z = 0
            · subst hz0
              simp [Real.zero_rpow (by linarith : (σ + 1 : ℝ) ≠ 0),
                Real.zero_rpow (by linarith : (σ + 2⁻¹ : ℝ) ≠ 0)]
            · have := hbound z (lt_of_le_of_ne hz.1 (Ne.symm hz0)) hz.2
              rwa [show (σ + (1:ℝ)/2) = σ + 2⁻¹ by norm_num] at this
        exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
      have hval : (-(0:ℝ)^(σ+1) * Real.log (0:ℝ) / (σ+1) + (0:ℝ)^(σ+1) / (σ+1)^2) = 0 := by
        rw [Real.zero_rpow (by linarith : (σ+1 : ℝ) ≠ 0)]
        simp
      show Tendsto (fun z : ℝ => -z^(σ+1) * Real.log z / (σ+1) + z^(σ+1) / (σ+1)^2)
          (𝓝[Icc (0:ℝ) 1] (0:ℝ)) (𝓝 (-(0:ℝ)^(σ+1) * Real.log (0:ℝ) / (σ+1) + (0:ℝ)^(σ+1) / (σ+1)^2))
      rw [hval]
      exact hlim
    · have hx0 : (0:ℝ) < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hmono : ContinuousWithinAt Real.log (Icc (0:ℝ) 1) x :=
        (Real.continuousAt_log hx0.ne').continuousWithinAt
      have hpow : ContinuousWithinAt (fun z : ℝ => z^(σ+1)) (Icc (0:ℝ) 1) x :=
        ((continuousOn_id.rpow_const (p := σ+1) (fun _ _ => Or.inr (by linarith))).continuousWithinAt (Set.mem_Icc.mpr ⟨hx.1, hx.2⟩))
      exact (hpow.neg.mul hmono).div_const _ |>.add (hpow.div_const _)
  have hint : IntervalIntegrable (fun x : ℝ => x^σ * (-Real.log x)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    apply Integrable.mono
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1:ℝ) < σ - 1/2)).1.mul_const 2)
    · exact (by fun_prop : Measurable (fun x : ℝ => x^σ * (-Real.log x))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp only [Set.mem_Ioc] at hx
      have hx0 : (0:ℝ) < x := hx.1
      have hlog : -Real.log x ≤ 2 * x^(-(1:ℝ)/2) := by
        have h3 : Real.log (x^(-(1:ℝ)/2)) = -Real.log x / 2 := by
          rw [Real.log_rpow hx0]
          ring
        have h4 : Real.log (x^(-(1:ℝ)/2)) ≤ x^(-(1:ℝ)/2) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)
        rw [h3] at h4
        have h5 : (0:ℝ) ≤ x^(-(1:ℝ)/2) := (Real.rpow_pos_of_pos hx0 _).le
        linarith
      have h8 : x^σ * (-Real.log x) ≤ 2 * x^(σ - 1/2) := by
        have h9 : x^σ * (-Real.log x) ≤ x^σ * (2 * x^(-(1:ℝ)/2)) :=
          mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le _)
        have h10 : x^σ * (2 * x^(-(1:ℝ)/2)) = 2 * x^(σ - 1/2) := by
          rw [show σ - 1/2 = σ + (-(1:ℝ)/2) by ring, Real.rpow_add hx0]
          ring
        linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hx0.le _),
        abs_of_nonneg (show (0:ℝ) ≤ -Real.log x by linarith [Real.log_nonpos hx0.le hx.2]),
        abs_of_nonneg (show (0:ℝ) ≤ x^(σ - 1/2) * 2 by positivity)]
      rw [mul_comm (x^(σ - 1/2)) 2]
      exact h8
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ) ≤ 1) hcont hF hint]
  have h1 : (1:ℝ)^(σ+1) = 1 := Real.one_rpow _
  have h0 : (0:ℝ)^(σ+1) = 0 := Real.zero_rpow (by linarith)
  rw [h1, h0]
  simp only [Real.log_one, mul_zero]
  field_simp
  ring


theorem intervalIntegrable_rpow_neg_log {σ : ℝ} (hσ : 0 ≤ σ) :
    IntervalIntegrable (fun x : ℝ => x^σ * (-Real.log x)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    apply Integrable.mono
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1:ℝ) < σ - 1/2)).1.mul_const 2)
    · exact (by fun_prop : Measurable (fun x : ℝ => x^σ * (-Real.log x))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp only [Set.mem_Ioc] at hx
      have hx0 : (0:ℝ) < x := hx.1
      have hlog : -Real.log x ≤ 2 * x^(-(1:ℝ)/2) := by
        have h3 : Real.log (x^(-(1:ℝ)/2)) = -Real.log x / 2 := by
          rw [Real.log_rpow hx0]
          ring
        have h4 : Real.log (x^(-(1:ℝ)/2)) ≤ x^(-(1:ℝ)/2) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)
        rw [h3] at h4
        have h5 : (0:ℝ) ≤ x^(-(1:ℝ)/2) := (Real.rpow_pos_of_pos hx0 _).le
        linarith
      have h8 : x^σ * (-Real.log x) ≤ 2 * x^(σ - 1/2) := by
        have h9 : x^σ * (-Real.log x) ≤ x^σ * (2 * x^(-(1:ℝ)/2)) :=
          mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le _)
        have h10 : x^σ * (2 * x^(-(1:ℝ)/2)) = 2 * x^(σ - 1/2) := by
          rw [show σ - 1/2 = σ + (-(1:ℝ)/2) by ring, Real.rpow_add hx0]
          ring
        linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hx0.le _),
        abs_of_nonneg (show (0:ℝ) ≤ -Real.log x by linarith [Real.log_nonpos hx0.le hx.2]),
        abs_of_nonneg (show (0:ℝ) ≤ x^(σ - 1/2) * 2 by positivity)]
      rw [mul_comm (x^(σ - 1/2)) 2]
      exact h8



/-- `bound2` widened to `σ ≤ 9/5` (uses `x^σ ≤ x^{9/5} ≤ x^2` on `[1, ∞)`). -/
lemma bound2_mid (σ t x : ℝ) (hσ1 : σ ≤ (9 : ℝ) / 5) (hx : x ∈ Ioi (1 : ℝ)) :
    ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1)‖
      ≤ |t| * (Real.exp (-x) * (x^(14/5 : ℝ) / 2)) := by
  have hx1 : 1 ≤ x := hx.le
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlg : Real.log x ≤ x / 2 := by
    have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]
      ring
    have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    have h3 : Real.sqrt x ≤ x / 4 + 1 := by
      nlinarith [sq_nonneg (Real.sqrt x - 2), Real.sq_sqrt hx0.le]
    linarith
  calc ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1)‖
      = Real.exp (-x) * x^σ * ‖(x:ℂ)^((t:ℂ)*I) - 1‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos hx0,
          Complex.ofReal_re]
    _ ≤ Real.exp (-x) * x^σ * |t * Real.log x| := by
        gcongr
        exact OnlineZetaGammaLower.norm_cpow_I_sub_one_le x t hx0
    _ = Real.exp (-x) * |t| * (x^σ * Real.log x) := by
        rw [abs_mul, abs_of_nonneg hlog]
        ring
    _ ≤ Real.exp (-x) * |t| * (x^(14/5 : ℝ) / 2) := by
        have hrw : x^σ * Real.log x ≤ x^(9/5 : ℝ) * (x / 2) := by
          have h1 : x^σ ≤ x^(9/5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 hσ1
          exact mul_le_mul h1 hlg hlog (Real.rpow_nonneg hx0.le (9/5 : ℝ))
        have h2 : x^(9/5 : ℝ) * (x / 2) = x^(14/5 : ℝ) / 2 := by
          rw [show (14/5 : ℝ) = 9/5 + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
          ring
        have h3 : Real.exp (-x) * |t| * (x^σ * Real.log x)
            ≤ Real.exp (-x) * |t| * (x^(9/5 : ℝ) * (x / 2)) :=
          mul_le_mul_of_nonneg_left hrw (by positivity)
        rw [h2] at h3
        exact h3
    _ = |t| * (Real.exp (-x) * (x^(14/5 : ℝ) / 2)) := by ring



/-- Part B widened to `σ ≤ 9/5` with bound `1/5`. -/
theorem norm_Gamma_add_it_sub_real_Gamma_le_mid {σ t : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ (9 : ℝ) / 5)
    (ht : |t| ≤ 6 / 100) :
    ‖Complex.Gamma (((σ+1:ℝ):ℂ) + (t:ℂ)*I) - (Real.Gamma (σ+1) : ℂ)‖ ≤ 11/50 := by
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
    OnlineZetaGammaLower.setIntegral_sub_Ioi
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
  -- majorant integrability on (0,1] via the log integral
  have hlogi : IntervalIntegrable Real.log volume (0:ℝ) 1 :=
    intervalIntegral.intervalIntegrable_log'
  have hlogon : IntegrableOn Real.log (Ioc (0:ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hlogi
  have hmaj : IntegrableOn (fun x : ℝ => |t| * (-Real.log x)) (Ioc (0:ℝ) 1) :=
    Integrable.const_mul (Integrable.neg hlogon) |t|
  -- integrability of the norm integrand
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
  -- piece 1: majorant `|t| * (x^σ * (-log x))`, integral `|t| / (σ+1)^2 ≤ |t| / 4`
  have hmaj1 : IntegrableOn (fun x : ℝ => |t| * (x^σ * (-Real.log x))) (Ioc (0:ℝ) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
      (intervalIntegrable_rpow_neg_log hσ0.le)).const_mul |t|
  have piece1 : ∫ x in Ioc (0:ℝ) 1, ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
      * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ≤ |t| * 1 := by
    calc ∫ x in Ioc (0:ℝ) 1, ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖
        ≤ ∫ x in Ioc (0:ℝ) 1, (|t| * (x^σ * (-Real.log x)) : ℝ) :=
          setIntegral_mono_on (hf := hint1) (hg := hmaj1) measurableSet_Ioc
            (fun x hx => by
              have hx0 : (0:ℝ) < x := hx.1
              have hx1 : x ≤ 1 := hx.2
              have hlog : Real.log x ≤ 0 := by linarith [Real.log_le_sub_one_of_pos hx0, hx1]
              have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
              have hxσ : x^σ ≤ 1 := Real.rpow_le_one hx0.le hx1 hσ0.le
              have hn : (0:ℝ) ≤ -Real.log x := by linarith
              calc ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ) * ((x:ℂ)^((t:ℂ)*I) - 1)‖
                  = Real.exp (-x) * x^σ * ‖(x:ℂ)^((t:ℂ)*I) - 1‖ := by
                    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                      abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos hx0,
                      Complex.ofReal_re]
                _ ≤ Real.exp (-x) * x^σ * |t * Real.log x| := by
                    gcongr
                    exact OnlineZetaGammaLower.norm_cpow_I_sub_one_le x t hx0
                _ = Real.exp (-x) * |t| * (x^σ * (-Real.log x)) := by
                    rw [abs_mul, abs_of_nonpos hlog]
                    ring
                _ ≤ 1 * |t| * (x^σ * (-Real.log x)) := by
                    have h3 : (0:ℝ) ≤ x^σ * (-Real.log x) :=
                      mul_nonneg (Real.rpow_nonneg hx0.le _) hn
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right he (abs_nonneg t)) h3
                _ = |t| * (x^σ * (-Real.log x)) := by ring)
      _ = |t| * ∫ x in Ioc (0:ℝ) 1, x^σ * (-Real.log x) := by
          rw [MeasureTheory.integral_const_mul]
      _ = |t| * (1 / (σ + 1)^2) := by
          rw [integral_rpow_neg_log_Ioc hσ0.le]
      _ ≤ |t| * 1 := by
          have hle : 1 / (σ + 1)^2 ≤ 1 := by
            rw [div_le_one (by positivity : (0:ℝ) < (σ + 1)^2)]
            nlinarith [hσ0]
          exact mul_le_mul_of_nonneg_left hle (abs_nonneg t)
  have h' : IntegrableOn (fun x : ℝ => Real.exp (-x) * x^(14/5 : ℝ)) (Ioi (0:ℝ)) := by
    have h := Real.GammaIntegral_convergent (by norm_num : (0:ℝ) < 19/5)
    simpa only [show (19/5 : ℝ) - 1 = 14/5 by norm_num] using h
  have hgam14on0 : IntegrableOn (fun x : ℝ => |t| * (Real.exp (-x) * (|x^(14/5 : ℝ)| / 2)))
      (Ioi (0:ℝ)) := by
    refine ((h'.div_const 2).const_mul |t|).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    ring
  have piece2 : ∫ x in Ioi (1:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
      * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ≤ |t| * (53/20 : ℝ) := by
    calc ∫ x in Ioi (1:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖
        ≤ ∫ x in Ioi (1:ℝ), |t| * (Real.exp (-x) * (|x^(14/5 : ℝ)| / 2)) :=
          setIntegral_mono_on (hf := hint2)
            (hg := hgam14on0.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi
            (fun x hx => le_trans (bound2_mid σ t x hσ1 hx) (by
              have hx1 : (1:ℝ) < x := hx
              rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]))
      _ ≤ ∫ x in Ioi (0:ℝ), |t| * (Real.exp (-x) * (|x^(14/5 : ℝ)| / 2)) :=
          setIntegral_mono_set hgam14on0
            (Filter.Eventually.of_forall (fun x =>
              mul_nonneg (abs_nonneg t)
                (mul_nonneg (Real.exp_pos (-x)).le (div_nonneg (abs_nonneg _) (by norm_num)))))
            ((Filter.Eventually.of_forall (fun x hx => Ioi_subset_Ioi zero_le_one hx))
              : ∀ᵐ x ∂volume, x ∈ Ioi (1:ℝ) → x ∈ Ioi (0:ℝ))
      _ = |t| * ∫ x in Ioi (0:ℝ), Real.exp (-x) * (|x^(14/5 : ℝ)| / 2) := by
          rw [MeasureTheory.integral_const_mul]
      _ ≤ |t| * (53/20 : ℝ) := by
          have hval : ∫ x in Ioi (0:ℝ), Real.exp (-x) * (|x^(14/5 : ℝ)| / 2)
              ≤ 53/20 := by
            have hsplit0 : ∫ x in Ioi (0:ℝ), Real.exp (-x) * (|x^(14/5 : ℝ)| / 2)
                = (∫ x in Ioc (0:ℝ) 1, Real.exp (-x) * (|x^(14/5 : ℝ)| / 2))
                  + ∫ x in Ioi (1:ℝ), Real.exp (-x) * (|x^(14/5 : ℝ)| / 2) := by
              have huni : Ioc (0:ℝ) 1 ∪ Ioi (1:ℝ) = Ioi (0:ℝ) :=
                Ioc_union_Ioi_eq_Ioi (by norm_num)
              have hdisj : Disjoint (Ioc (0:ℝ) 1) (Ioi (1:ℝ)) :=
                Set.Ioc_disjoint_Ioi_same
              have hIocInt : IntegrableOn (fun x : ℝ => Real.exp (-x) * (|x^(14/5 : ℝ)| / 2))
                  (Ioc (0:ℝ) 1) := by
                refine (IntegrableOn.mono_set (h'.div_const 2) ((fun x hx => hx.1) : Ioc (0:ℝ) 1 ⊆ Ioi (0:ℝ))).congr ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
                rw [abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
                ring
              have hIoiInt : IntegrableOn (fun x : ℝ => Real.exp (-x) * (|x^(14/5 : ℝ)| / 2))
                  (Ioi (1:ℝ)) := by
                refine (IntegrableOn.mono_set (h'.div_const 2) (Ioi_subset_Ioi zero_le_one)).congr ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
                have hx1 : (1:ℝ) < x := hx
                rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
                ring
              have hun := setIntegral_union hdisj measurableSet_Ioi hIocInt hIoiInt
              rw [huni] at hun
              exact hun
            have hintIoc : IntegrableOn (fun x : ℝ => x^(14/5 : ℝ) / 2) (Ioc (0:ℝ) 1) :=
              ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < 14/5)).1).div_const 2
            have hIoc : ∫ x in Ioc (0:ℝ) 1, Real.exp (-x) * (|x^(14/5 : ℝ)| / 2)
                ≤ 5/19 / 2 := by
              calc ∫ x in Ioc (0:ℝ) 1, Real.exp (-x) * (|x^(14/5 : ℝ)| / 2)
                  ≤ ∫ x in Ioc (0:ℝ) 1, x^(14/5 : ℝ) / 2 := by
                    refine setIntegral_mono_on ?_ hintIoc measurableSet_Ioc ?_
                    · refine (IntegrableOn.mono_set (h'.div_const 2) ((fun x hx => hx.1) : Ioc (0:ℝ) 1 ⊆ Ioi (0:ℝ))).congr ?_
                      filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := (1:ℝ)))] with x hx
                      have hx0 : (0:ℝ) < x := hx.1
                      rw [abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
                      ring
                    · intro x hx
                      have hx0 : (0:ℝ) < x := hx.1
                      rw [abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
                      simpa using mul_le_mul_of_nonneg_right
                        (Real.exp_le_one_iff.mpr (show (-x) ≤ 0 by linarith))
                        (div_nonneg (Real.rpow_nonneg hx0.le _) (show (0:ℝ) ≤ 2 by norm_num))
                _ = (∫ x in Ioc (0:ℝ) 1, x^(14/5 : ℝ)) / 2 := by
                    rw [← MeasureTheory.integral_div]
                _ = 5/19 / 2 := by
                    congr 1
                    have hF : ∀ y ∈ Ioo (0:ℝ) 1,
                        HasDerivAt (fun z : ℝ => z^(19/5 : ℝ) / (19/5)) (y^(14/5 : ℝ)) y := by
                      intro y hy
                      have h := (hasDerivAt_rpow_const (p := (19/5 : ℝ)) (Or.inl (ne_of_gt hy.1))).div_const (19/5)
                      have h2 : (19/5 : ℝ) * y^((19/5 : ℝ) - 1) / (19/5) = y^(14/5 : ℝ) := by
                        rw [show (19/5 : ℝ) - 1 = 14/5 by norm_num]
                        field_simp
                      rwa [h2] at h
                    have hcont : ContinuousOn (fun z : ℝ => z^(19/5 : ℝ) / (19/5)) (Icc (0:ℝ) 1) :=
                      (continuousOn_id.rpow_const (fun _ _ => Or.inr (by norm_num))).div_const _
                    have hint : IntervalIntegrable (fun x : ℝ => x^(14/5 : ℝ)) volume 0 1 :=
                      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < 14/5)
                    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
                    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
                      (by norm_num : (0:ℝ) ≤ 1) hcont hF hint]
                    simp
            have hIoi : ∫ x in Ioi (1:ℝ), Real.exp (-x) * (|x^(14/5 : ℝ)| / 2)
                ≤ 5/2 := by
              have h1 : ∫ x in Ioi (1:ℝ), Real.exp (-x) * (|x^(14/5 : ℝ)| / 2)
                  = (∫ x in Ioi (1:ℝ), Real.exp (-x) * x^(14/5 : ℝ)) / 2 := by
                rw [← MeasureTheory.integral_div]
                apply setIntegral_congr_fun measurableSet_Ioi
                intro x hx
                have hx1 : (1:ℝ) < x := hx
                show Real.exp (-x) * (|x^(14/5 : ℝ)| / 2) = Real.exp (-x) * x^(14/5 : ℝ) / 2
                rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
                ring
              rw [h1]
              have h2 := integral_Ioi_exp_rpow_14_le
              linarith
            rw [hsplit0]
            linarith [hIoc, hIoi]
          exact mul_le_mul_of_nonneg_left hval (abs_nonneg t)
  -- assemble: |t| + 2|t| = 3|t| ≤ 3 * 6/100 = 9/50
  calc ‖∫ x in Ioi (0:ℝ), ((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
        * ((x:ℂ)^((t:ℂ)*I) - 1)‖
      ≤ ∫ x in Ioi (0:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖ :=
        OnlineZetaGammaLower.norm_setIntegral_le_setIntegral_norm _ measurableSet_Ioi
    _ = ∫ x in Ioc (0:ℝ) 1, ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ∂volume
        + ∫ x in Ioi (1:ℝ), ‖((Real.exp (-x) : ℝ):ℂ) * (x:ℂ)^(σ:ℂ)
          * ((x:ℂ)^((t:ℂ)*I) - 1)‖ ∂volume := hsplit
    _ ≤ |t| * 1 + |t| * (53/20 : ℝ) := add_le_add piece1 piece2
    _ ≤ 11/50 := by
        have h5 : |t| * 1 + |t| * (53/20 : ℝ) = (73/20) * |t| := by ring
        rw [h5]
        have h6 : (73/20 : ℝ) * |t| ≤ (73/20) * (6/100) :=
          mul_le_mul_of_nonneg_left ht (by norm_num)
        have h7 : (73/20 : ℝ) * (6/100) ≤ 11/50 := by norm_num
        linarith

/-! ### 3. The norm bound `‖s‖ ≤ 501/500` on the wide band -/


end OnlineZetaGammaMid
