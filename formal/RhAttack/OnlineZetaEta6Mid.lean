import RhAttack.OnlineZetaGammaMid
import RhAttack.OnlineZetaEta6
import RhAttack.OnlineZetaEta5
import RhAttack.OnlineZetaEta3
import RhAttack.OnlineZetaEtaUpperBand
import RhAttack.OnlineZetaPoleRemoved
import RhAttack.OnlineZetaAnnulusBound
import RhAttack.OnlineZetaEta4

open Complex Real Set MeasureTheory intervalIntegral Filter Topology
open scoped Real
open Real
open Lean.Parser.Tactic

namespace OnlineZetaEta6Mid

/-- `etaRemK_norm_bound` for `1 ≤ Re s ≤ 9/5`: the `(1, ∞)` majorant is
`e^{(4/5)(x-1)} · e^{-x}` (from `x^{sig-1} ≤ e^{(4/5)(x-1)}`), so the right
integral is `5 * e^{-1}` instead of `e^{-1}`. -/
theorem etaRemK_norm_bound_mid (hs : (1 : ℝ) ≤ s.re) (hσ : s.re ≤ (9 : ℝ) / 5) (K : ℕ) :
    ‖OnlineZetaEta6.etaRemK s K‖ ≤ (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + (9 / 5 : ℝ) * Real.exp (-1)) := by
  set sig := s.re with hσdef
  have hp : -1 < sig + (K : ℝ) - 1 := by linarith
  -- The pointwise remainder density (without the 2^{-K} factor).
  set bK := fun x : ℝ => x ^ (sig - 1) * Real.exp (-x) * (1 - Real.exp (-x)) ^ K /
      (1 + Real.exp (-x)) with hbK
  -- The explicit majorant: `t^{sig+K-1}` on `[0,1]`, `e^{-t}` on `(1, ∞)`.
  set M := (Ioc (0 : ℝ) 1).indicator (fun x : ℝ => x ^ (sig + (K : ℝ) - 1)) +
      (Ioi (1 : ℝ)).indicator (fun x : ℝ => (1 + (4 / 5 : ℝ) * (x - 1)) * Real.exp (-x)) with hM
  set S1 := Icc (0 : ℝ) 1 ∩ Ioi (0 : ℝ) with hS1
  have hS1eq : S1 = Ioc (0 : ℝ) 1 := by
    ext x
    constructor
    · intro h
      have h0 : 0 < x := h.2
      exact ⟨h0, h.1.2⟩
    · intro h
      exact ⟨⟨by linarith [h.1], h.2⟩, h.1⟩
  -- (a) M is integrable.
  have hMInt : Integrable M := by
    set f1 := fun x : ℝ => x ^ (sig + (K : ℝ) - 1) with hf1
    have hMIcc : Integrable ((Ioc (0 : ℝ) 1).indicator f1) := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by norm_num : (0 : ℝ) ≤ 1) :
        IntervalIntegrable f1 volume 0 1 ↔
          IntegrableOn f1 (Ioc (0 : ℝ) 1)).mp
        (intervalIntegral.intervalIntegrable_rpow' hp))
    have hMIoi : Integrable ((Ioi (1 : ℝ)).indicator (fun x : ℝ => (1 + (4 / 5 : ℝ) * (x - 1)) * Real.exp (-x))) := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      have h1 : (fun x : ℝ => (1 + (4 / 5 : ℝ) * (x - 1)) * Real.exp (-x))
          = fun x : ℝ => Real.exp (-x) + (4 / 5 : ℝ) * (x - 1) * Real.exp (-x) := by
        funext x
        ring
      rw [h1]
      have hxe : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi (1 : ℝ)) := by
        have h := integrableOn_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) (s := (1 : ℝ))
          (by norm_num) (by norm_num)
        have h2 : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(x ^ (1 : ℝ)))) (Ioi (1 : ℝ)) :=
          h.mono_set (Ioi_subset_Ioi (by norm_num))
        simpa using h2
      have hsub : (fun x : ℝ => (4 / 5 : ℝ) * (x - 1) * Real.exp (-x))
          = fun x => (4 / 5 : ℝ) * (x * Real.exp (-x) - Real.exp (-x)) := by
        funext x
        ring
      have hsub2 : IntegrableOn (fun x : ℝ => (4 / 5 : ℝ) * (x - 1) * Real.exp (-x)) (Ioi (1 : ℝ)) := by
        have hsub : (fun x : ℝ => (4 / 5 : ℝ) * (x - 1) * Real.exp (-x))
            = fun x => (4 / 5 : ℝ) * (x * Real.exp (-x) - Real.exp (-x)) := by
          funext x
          ring
        rw [hsub]
        exact (hxe.sub (integrableOn_exp_neg_Ioi 1)).const_mul _
      exact (integrableOn_exp_neg_Ioi 1).add hsub2
    dsimp only [M]
    exact hMIcc.add hMIoi
  -- (b) Pointwise: bK ≤ M on `(0, ∞)`.
  have hbM : ∀ x ∈ Ioi (0 : ℝ), bK x ≤ M x := by
    intro x hpos
    by_cases hle : x ≤ 1
    · -- `x ∈ (0, 1]`: majorant is `x^{sig+K-1}`.
      have hA : 0 ≤ 1 - Real.exp (-x) := OnlineZetaEta6.one_sub_exp_neg_nonneg x hpos.le
      have hB : 1 - Real.exp (-x) ≤ x := OnlineZetaEta6.one_sub_exp_neg_le x hpos.le
      have hE : (1 - Real.exp (-x)) ^ K ≤ x ^ K := pow_le_pow_left₀ hA hB K
      have hG : 0 ≤ x ^ (sig - 1) := rpow_nonneg (le_of_lt hpos) _
      have hd : Real.exp (-x) / (1 + Real.exp (-x)) ≤ 1 := by
        apply (div_le_one (by nlinarith [Real.exp_pos (-x)])).2
        nlinarith [Real.exp_pos (-x)]
      have hmid : x ^ (sig - 1) * (Real.exp (-x) / (1 + Real.exp (-x))) *
          (1 - Real.exp (-x)) ^ K ≤ x ^ (sig - 1) * (1 - Real.exp (-x)) ^ K := by
        have hEpos : 0 ≤ (1 - Real.exp (-x)) ^ K := pow_nonneg hA K
        calc x ^ (sig - 1) * (Real.exp (-x) / (1 + Real.exp (-x))) *
            (1 - Real.exp (-x)) ^ K
            _ = x ^ (sig - 1) * ((Real.exp (-x) / (1 + Real.exp (-x))) *
                (1 - Real.exp (-x)) ^ K) := by ring
            _ ≤ x ^ (sig - 1) * (1 * (1 - Real.exp (-x)) ^ K) := by
              apply mul_le_mul_of_nonneg_left
              · apply mul_le_mul_of_nonneg_right hd
                exact hEpos
              · exact hG
            _ = x ^ (sig - 1) * (1 - Real.exp (-x)) ^ K := by ring
      have hfinal : x ^ (sig - 1) * (1 - Real.exp (-x)) ^ K ≤ x ^ (sig + (K : ℝ) - 1) := by
        calc x ^ (sig - 1) * (1 - Real.exp (-x)) ^ K
            _ ≤ x ^ (sig - 1) * x ^ K := by
              apply mul_le_mul_of_nonneg_left hE
              exact hG
            _ = x ^ (sig - 1) * x ^ (K : ℝ) := by
              rw [← Real.rpow_natCast x K]
            _ = x ^ (sig - 1 + (K : ℝ)) := by
              rw [← rpow_add (show 0 < x from hpos)]
            _ = x ^ (sig + (K : ℝ) - 1) := by ring_nf
      have hMval : M x = x ^ (sig + (K : ℝ) - 1) := by
        dsimp only [M]
        have hpos0 : 0 < x := hpos
        have h1 : x ∈ Ioc (0 : ℝ) 1 := ⟨hpos0, hle⟩
        have h2 : x ∉ Ioi (1 : ℝ) := by
          intro h
          have hgt : 1 < x := h
          linarith [hgt, hle]
        simp [h1, h2]
      rw [hMval]
      have hred : x ^ (sig - 1) * Real.exp (-x) * (1 - Real.exp (-x)) ^ K /
          (1 + Real.exp (-x)) =
          x ^ (sig - 1) * (Real.exp (-x) / (1 + Real.exp (-x))) *
            (1 - Real.exp (-x)) ^ K := by
        field_simp
      dsimp only [bK]
      rw [hred]
      calc x ^ (sig - 1) * (Real.exp (-x) / (1 + Real.exp (-x))) *
          (1 - Real.exp (-x)) ^ K
          _ ≤ x ^ (sig - 1) * (1 - Real.exp (-x)) ^ K := hmid
          _ ≤ x ^ (sig + (K : ℝ) - 1) := hfinal
    · -- `x > 1`: majorant is `e^{-x}`.
      have hgt : 1 < x := by
        by_contra hh
        have hle2 : x ≤ 1 := by linarith
        exact hle hle2
      have hA : 0 ≤ 1 - Real.exp (-x) := OnlineZetaEta6.one_sub_exp_neg_nonneg x (by linarith)
      have hC : Real.exp (-x) ≤ 1 := OnlineZetaEta6.exp_neg_le_one x (by linarith)
      have hE : (1 - Real.exp (-x)) ^ K ≤ 1 := by
        have he : 1 - Real.exp (-x) ≤ 1 := by linarith [Real.exp_pos (-x)]
        calc (1 - Real.exp (-x)) ^ K ≤ 1 ^ K := pow_le_pow_left₀ hA he K
          _ = 1 := by simp
      have hF : x ^ (sig - 1) ≤ 1 + (4 / 5 : ℝ) * (x - 1) := by
        have h1 : x ^ (sig - 1) ≤ 1 + (sig - 1) * (x - 1) := by
          have h := rpow_one_add_le_one_add_mul_self (s := x - 1) (p := sig - 1)
            (by linarith) (by linarith) (by linarith)
          rwa [show (1 : ℝ) + (x - 1) = x by ring] at h
        have h2 : 1 + (sig - 1) * (x - 1) ≤ 1 + (4 / 5 : ℝ) * (x - 1) := by
          have h3 : (sig - 1) * (x - 1) ≤ (4 / 5 : ℝ) * (x - 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          linarith
        linarith
      have hmid : (1 - Real.exp (-x)) ^ K / (1 + Real.exp (-x)) ≤
          1 / (1 + Real.exp (-x)) := by
        rw [div_le_iff₀ (by nlinarith [Real.exp_pos (-x)])]
        field_simp
        linarith [hE]
      have hMval : M x = (1 + (4 / 5 : ℝ) * (x - 1)) * Real.exp (-x) := by
        dsimp only [M]
        have h1 : x ∉ Ioc (0 : ℝ) 1 := by
          intro h
          have hle2 : x ≤ 1 := h.2
          linarith [hgt, hle2]
        have h2 : x ∈ Ioi (1 : ℝ) := by exact hgt
        simp [h1, h2]
      rw [hMval]
      have hred : x ^ (sig - 1) * Real.exp (-x) * (1 - Real.exp (-x)) ^ K /
          (1 + Real.exp (-x)) =
          x ^ (sig - 1) * (Real.exp (-x) * ((1 - Real.exp (-x)) ^ K /
            (1 + Real.exp (-x)))) := by
        field_simp
      dsimp only [bK]
      rw [hred]
      calc x ^ (sig - 1) * (Real.exp (-x) * ((1 - Real.exp (-x)) ^ K /
          (1 + Real.exp (-x))))
          _ ≤ x ^ (sig - 1) * (Real.exp (-x) * 1) := by
            apply mul_le_mul_of_nonneg_left
            · apply mul_le_mul_of_nonneg_left
              · rw [div_le_one (by nlinarith [Real.exp_pos (-x)])]
                nlinarith [hE, Real.exp_pos (-x)]
              · exact le_of_lt (Real.exp_pos (-x))
            · apply rpow_nonneg
              linarith [hgt]
          _ ≤ (1 + (4 / 5 : ℝ) * (x - 1)) * Real.exp (-x) := by
            simp only [mul_one]
            exact mul_le_mul_of_nonneg_right hF (Real.exp_pos (-x)).le
  -- (c) Value of the majorant integral: split `(0, ∞)` at `1`.
  have hMval : ∫ x : ℝ in Ioi (0 : ℝ), M x = 1 / (sig + (K : ℝ)) + (9 / 5 : ℝ) * Real.exp (-1) := by
    have hst : Disjoint S1 (Ioi (1 : ℝ)) := by
      rw [Set.disjoint_iff, hS1eq]
      intro x hx
      simp only [Set.mem_empty_iff_false]
      have hmem : 0 < x ∧ x ≤ 1 := hx.1
      linarith [hmem.2, Set.mem_Ioi.mp hx.2]
    have hMs : IntegrableOn M S1 := by
      rw [hS1eq]
      exact hMInt.integrableOn.mono_set (Set.subset_univ _)
    have hMt : IntegrableOn M (Ioi (1 : ℝ)) := hMInt.integrableOn.mono_set (Set.subset_univ _)
    have hu : Ioi (0 : ℝ) = S1 ∪ Ioi (1 : ℝ) := by
      ext x
      by_cases hpos : 0 < x
      · by_cases hle : x ≤ 1
        · constructor
          · intro h
            exact Or.inl (show x ∈ S1 from ⟨⟨h.le, hle⟩, h⟩)
          · intro h
            rcases h with (h1 | h2)
            · exact h1.2
            · exact lt_trans (by norm_num : (0 : ℝ) < 1) (Set.mem_Ioi.mp h2)
        · have hgt : 1 < x := by
            by_contra hh
            have hle2 : x ≤ 1 := by linarith
            exact hle hle2
          constructor
          · intro h
            exact Or.inr hgt
          · intro h
            rcases h with (h1 | h2)
            · exact h1.2
            · exact lt_trans (by norm_num : (0 : ℝ) < 1) (Set.mem_Ioi.mp h2)
      · constructor
        · intro h
          exfalso
          exact hpos h
        · intro h
          rcases h with (h1 | h2)
          · exfalso
            exact hpos h1.2
          · exfalso
            exact hpos (lt_trans (by norm_num : (0 : ℝ) < 1) (Set.mem_Ioi.mp h2))
    rw [hu, setIntegral_union hst measurableSet_Ioi hMs hMt]
    -- Left piece: `∫ in S1, M = ∫₀¹ x^{sig+K-1} = 1/(sig+K)`.
    set f1v := fun x : ℝ => x ^ (sig + (K : ℝ) - 1) with hf1v
    set f2v := fun x : ℝ => (1 + (4 / 5 : ℝ) * (x - 1)) * Real.exp (-x) with hf2v
    have hMsset : MeasurableSet S1 := by
      rw [hS1eq]
      exact measurableSet_Ioc
    have hleftval : ∫ x in S1, M x ∂volume = 1 / (sig + (K : ℝ)) := by
      have hleft : ∫ x in S1, M x ∂volume = ∫ x in S1, f1v x ∂volume :=
        setIntegral_congr_fun hMsset (by
          intro x hx
          dsimp only [M, f1v]
          have hmem : 0 < x ∧ x ≤ 1 := by simpa [hS1eq] using hx
          have h1 : x ∈ Ioc (0 : ℝ) 1 := hmem
          have h2 : x ∉ Ioi (1 : ℝ) := by
            intro h
            linarith [Set.mem_Ioi.mp h, hmem.2]
          simp [h1, h2])
      rw [hleft, hS1eq, ← intervalIntegral.integral_of_le
        (by norm_num : (0 : ℝ) ≤ 1)]
      rw [OnlineZetaEta6.integral_rpow_Icc_0_1 (sig + (K : ℝ) - 1) hp]
      ring
    -- Right piece: `∫ in (1, ∞), M = ∫₁^∞ e^{-x} = e^{-1}`.
    have hrightval : ∫ x in Ioi (1 : ℝ), M x ∂volume = (9 / 5 : ℝ) * Real.exp (-1) := by
      have hright : ∫ x in Ioi (1 : ℝ), M x ∂volume =
          ∫ x in Ioi (1 : ℝ), f2v x ∂volume :=
        setIntegral_congr_fun measurableSet_Ioi (by
          intro x hx
          dsimp only [M, f2v]
          have h1 : x ∉ Ioc (0 : ℝ) 1 := by
            intro h
            have hle : x ≤ 1 := h.2
            linarith [Set.mem_Ioi.mp hx, hle]
          have h2 : x ∈ Ioi (1 : ℝ) := hx
          simp [h1, h2])
      rw [hright]
      have h1 : (fun x : ℝ => (1 + (4 / 5 : ℝ) * (x - 1)) * Real.exp (-x))
          = fun x : ℝ => Real.exp (-x) + (4 / 5 : ℝ) * (x - 1) * Real.exp (-x) := by
        funext x
        ring
      -- h1 already applied
      have h2 : (fun x : ℝ => (1 + (4 / 5 : ℝ) * (x - 1)) * Real.exp (-x))
          = fun x : ℝ => Real.exp (-x) + (4 / 5 : ℝ) * (x - 1) * Real.exp (-x) := by
        funext x
        ring
      have hsub2 : IntegrableOn (fun x : ℝ => (4 / 5 : ℝ) * (x - 1) * Real.exp (-x)) (Ioi (1 : ℝ)) := by
        have hxe : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi (1 : ℝ)) := by
          have h := integrableOn_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) (s := (1 : ℝ))
            (by norm_num) (by norm_num)
          have h2' : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(x ^ (1 : ℝ)))) (Ioi (1 : ℝ)) :=
            h.mono_set (Ioi_subset_Ioi (by norm_num))
          simpa using h2'
        have h6 : (fun x : ℝ => (4 / 5 : ℝ) * (x - 1) * Real.exp (-x))
            = fun x : ℝ => (4 / 5 : ℝ) * (x * Real.exp (-x) - Real.exp (-x)) := by
          funext x
          ring
        rw [h6]
        exact (hxe.sub (integrableOn_exp_neg_Ioi 1)).const_mul _
      rw [h2, integral_add (integrableOn_exp_neg_Ioi 1) hsub2]
      · rw [integral_exp_neg_Ioi 1]
        have h3 : ∫ x : ℝ in Ioi (1 : ℝ), (4 / 5 : ℝ) * (x - 1) * Real.exp (-x)
            = (4 / 5 : ℝ) * Real.exp (-1) := by
          have h4 : (fun x : ℝ => (4 / 5 : ℝ) * (x - 1) * Real.exp (-x))
              = fun x : ℝ => (4 / 5 : ℝ) * (x * Real.exp (-x) - Real.exp (-x)) := by
            funext x
            ring
          rw [h4, MeasureTheory.integral_const_mul]
          have hxe : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi (1 : ℝ)) := by
            have h := integrableOn_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) (s := (1 : ℝ))
              (by norm_num) (by norm_num)
            have h2 : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(x ^ (1 : ℝ)))) (Ioi (1 : ℝ)) :=
              h.mono_set (Ioi_subset_Ioi (by norm_num))
            simpa using h2
          rw [integral_sub hxe (integrableOn_exp_neg_Ioi 1)]
          have h5 : ∫ x : ℝ in Ioi (1 : ℝ), x * Real.exp (-x) = 2 * Real.exp (-1) := by
            have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt (fun x : ℝ => -(x + 1) * Real.exp (-x))
                (x * Real.exp (-x)) x := by
              intro x hx
              have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
                have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
                simpa only [Function.comp_def, mul_neg, mul_one] using h
              have h2 : HasDerivAt (fun x : ℝ => (x + 1) * Real.exp (-x)) (Real.exp (-x) + (x + 1) * (-Real.exp (-x))) x := by
                have h := HasDerivAt.mul ((hasDerivAt_id x).add_const 1) h1
                have hfun : (fun x : ℝ => (x + 1) * Real.exp (-x)) = (fun x : ℝ => x + 1) * (fun x : ℝ => Real.exp (-x)) := rfl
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
                have h2 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) :=
                  by simpa only [pow_one] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
                have h3 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
                have h4 := h2.add (h3.const_mul 1)
                have h5 : (fun x : ℝ => (x + 1) * Real.exp (-x)) = fun x => x * Real.exp (-x) + Real.exp (-x) := by funext x; ring
                rw [h5]
                simpa using h4
              have h5 : (fun x : ℝ => -(x + 1) * Real.exp (-x)) = fun x => -((x + 1) * Real.exp (-x)) := by funext y; ring
              rw [h5]
              simpa using h1.neg
            have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi (1 : ℝ)) := by
              have h := integrableOn_rpow_mul_exp_neg_rpow (p := (1:ℝ)) (s := (1:ℝ)) (by norm_num) (by norm_num)
              have h2 : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(x ^ (1 : ℝ)))) (Ioi (1 : ℝ)) :=
                h.mono_set (Ioi_subset_Ioi (by norm_num))
              simpa using h2
            rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop) hderiv hint hlim]
            ring
          rw [h5, integral_exp_neg_Ioi 1]
          field_simp
          ring
        rw [h3]
        ring
    rw [hleftval, hrightval]
  -- (d) Assemble: norm of the remainder integral → majorant integral.
  have h1 : ‖OnlineZetaEta6.etaRemK s K‖ ≤ ∫ x : ℝ in Ioi (0 : ℝ), ‖(OnlineZetaEta6.etaRemKernel s K) x‖ := by
    have h1a : ‖OnlineZetaEta6.etaRemK s K‖ ≤ ∫ x : ℝ, ‖(Ioi (0 : ℝ)).indicator (OnlineZetaEta6.etaRemKernel s K) x‖ := by
      rw [OnlineZetaEta6.etaRemK, ← MeasureTheory.integral_indicator measurableSet_Ioi]
      exact norm_integral_le_integral_norm (fun x : ℝ =>
        (Ioi (0 : ℝ)).indicator (OnlineZetaEta6.etaRemKernel s K) x)
    have h1b : (∫ x : ℝ, ‖(Ioi (0 : ℝ)).indicator (OnlineZetaEta6.etaRemKernel s K) x‖) =
        (∫ x : ℝ in Ioi (0 : ℝ), ‖(OnlineZetaEta6.etaRemKernel s K) x‖) := by
      have heq : (fun x : ℝ => ‖(Ioi (0 : ℝ)).indicator (OnlineZetaEta6.etaRemKernel s K) x‖) =
          (fun x : ℝ => (Ioi (0 : ℝ)).indicator (fun x : ℝ => ‖(OnlineZetaEta6.etaRemKernel s K) x‖) x) := by
        funext x
        by_cases hx : 0 < x
        · simp [hx, Ioi, Set.indicator]
        · simp [hx, Ioi, Set.indicator]
      rw [heq, MeasureTheory.integral_indicator measurableSet_Ioi]
    calc ‖OnlineZetaEta6.etaRemK s K‖
        _ ≤ ∫ x : ℝ, ‖(Ioi (0 : ℝ)).indicator (OnlineZetaEta6.etaRemKernel s K) x‖ := h1a
        _ = ∫ x : ℝ in Ioi (0 : ℝ), ‖(OnlineZetaEta6.etaRemKernel s K) x‖ := by rw [h1b]
  have hf : IntegrableOn (fun x : ℝ => ‖(OnlineZetaEta6.etaRemKernel s K) x‖) (Ioi (0 : ℝ)) :=
    (OnlineZetaEta6.etaRemKernel_integrableOn s (by linarith : (0 : ℝ) < s.re) K).integrable.norm
  have hg : IntegrableOn (fun x : ℝ => (1 / 2 : ℝ) ^ K * M x) (Ioi (0 : ℝ)) :=
    (hMInt.const_mul ((1 / 2 : ℝ) ^ K)).integrableOn.mono_set (Set.subset_univ _)
  have hle : ∫ x : ℝ in Ioi (0 : ℝ), ‖(OnlineZetaEta6.etaRemKernel s K) x‖ ≤
      ∫ x : ℝ in Ioi (0 : ℝ), (1 / 2 : ℝ) ^ K * M x :=
    setIntegral_mono_on hf hg measurableSet_Ioi (fun x hx => by
      have hnorm := OnlineZetaEta6.etaRemKernel_norm s (by linarith : (0 : ℝ) < s.re) K x hx
      have hnorm2 : ‖(OnlineZetaEta6.etaRemKernel s K) x‖ = (1 / 2 : ℝ) ^ K * bK x := by
        rw [hnorm]
        dsimp only [bK]
        ring
      rw [hnorm2]
      exact mul_le_mul_of_nonneg_left (hbM x hx) (by norm_num))
  have hextr : ∫ x : ℝ in Ioi (0 : ℝ), (1 / 2 : ℝ) ^ K * M x =
      (1 / 2 : ℝ) ^ K * (∫ x : ℝ in Ioi (0 : ℝ), M x) := by
    have hpoint : ∀ x : ℝ, (Ioi (0 : ℝ)).indicator (fun x : ℝ =>
        (1 / 2 : ℝ) ^ K * M x) x = (1 / 2 : ℝ) ^ K *
        (Ioi (0 : ℝ)).indicator (M) x := by
      intro x
      by_cases hx : 0 < x
      · simp [hx, Ioi, Set.indicator]
      · simp [hx, Ioi, Set.indicator]
    have hfun : (fun x : ℝ => (Ioi (0 : ℝ)).indicator (fun x : ℝ =>
        (1 / 2 : ℝ) ^ K * M x) x) =
        (fun x : ℝ => (1 / 2 : ℝ) ^ K * (Ioi (0 : ℝ)).indicator (M) x) := by
      funext x
      by_cases hx : 0 < x
      · simp [hx, Ioi, Set.indicator]
      · simp [hx, Ioi, Set.indicator]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      show ∫ x : ℝ, (Ioi (0 : ℝ)).indicator (fun x : ℝ =>
          (1 / 2 : ℝ) ^ K * M x) x =
          ∫ x : ℝ, (1 / 2 : ℝ) ^ K *
          (Ioi (0 : ℝ)).indicator (M) x from congr_arg
        (fun f : ℝ → ℝ => ∫ x : ℝ, f x) hfun,
      MeasureTheory.integral_const_mul _ _, MeasureTheory.integral_indicator measurableSet_Ioi]
  calc ‖OnlineZetaEta6.etaRemK s K‖
      _ ≤ ∫ x : ℝ in Ioi (0 : ℝ), ‖(OnlineZetaEta6.etaRemKernel s K) x‖ := h1
      _ ≤ ∫ x : ℝ in Ioi (0 : ℝ), (1 / 2 : ℝ) ^ K * M x := hle
      _ = (1 / 2 : ℝ) ^ K * (∫ x : ℝ in Ioi (0 : ℝ), M x) := hextr
      _ = (1 / 2 : ℝ) ^ K * (1 / (sig + (K : ℝ)) + (9 / 5 : ℝ) * Real.exp (-1)) := by rw [hMval]
      _ = (1 / 2 : ℝ) ^ K * (1 / (s.re + (K : ℝ)) + (9 / 5 : ℝ) * Real.exp (-1)) := by
          simp only [hσdef]

/-! ### The engine theorems -/




lemma coeff_one : OnlineZetaEtaUpperBand.etaBinomCoeff 1 4 = 11 / 16 := by
  unfold OnlineZetaEtaUpperBand.etaBinomCoeff
  rw [show (Finset.Ico 1 4 : Finset ℕ) = {1, 2, 3} by decide]
  rw [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2:ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
  norm_num
lemma coeff_two : OnlineZetaEtaUpperBand.etaBinomCoeff 2 4 = 5 / 16 := by
  unfold OnlineZetaEtaUpperBand.etaBinomCoeff
  rw [show (Finset.Ico 2 4 : Finset ℕ) = {2, 3} by decide]
  rw [Finset.sum_insert (by decide : (2:ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
  norm_num
lemma coeff_three : OnlineZetaEtaUpperBand.etaBinomCoeff 3 4 = 1 / 16 := by
  unfold OnlineZetaEtaUpperBand.etaBinomCoeff
  rw [show (Finset.Ico 3 4 : Finset ℕ) = {3} by decide]
  norm_num [Finset.sum_singleton]
lemma coeff_zero : OnlineZetaEtaUpperBand.etaBinomCoeff 0 4 = 15 / 16 := by
  unfold OnlineZetaEtaUpperBand.etaBinomCoeff
  rw [show (Finset.Ico 0 4 : Finset ℕ) = {0, 1, 2, 3} by decide]
  rw [Finset.sum_insert (by decide : (0:ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (1:ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2:ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
  norm_num

lemma norm_cpow_inv_le {n : ℕ} (hn : 0 < n) {s : ℂ} (hσ : (1 : ℝ) ≤ s.re) :
    ‖(1 : ℂ) / (((n : ℝ) : ℂ) ^ s)‖ ≤ 1 / (n : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [norm_div, norm_one]
  have hnorm : ‖(((n : ℝ) : ℂ) ^ s)‖ = (n : ℝ) ^ s.re :=
    Complex.norm_cpow_eq_rpow_re_of_pos hpos s
  rw [hnorm, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ s.re)]
  have h2 : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ s.re :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hσ
  rw [Real.rpow_one] at h2
  rw [mul_comm, one_div, le_mul_inv_iff₀ hpos]
  simpa using h2

lemma etaEuler_four_norm_ge {s : ℂ} (hσ : (1 : ℝ) ≤ s.re) :
    (1 : ℝ) / 4 ≤ ‖OnlineZetaEta6.etaEuler s 4‖ := by
  rw [OnlineZetaEtaUpperBand.etaEuler_eq_sum_binom]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
  have hterm : ∀ j : ℕ, j < 4 →
      ‖(-1 : ℂ) ^ j * (OnlineZetaEtaUpperBand.etaBinomCoeff j 4 : ℂ) *
        (1 / ((((j + 1 : ℝ) : ℂ) ^ s)))‖
        ≤ OnlineZetaEtaUpperBand.etaBinomCoeff j 4 * (1 / (j + 1 : ℝ)) := by
    intro j hj
    have hc : 0 ≤ OnlineZetaEtaUpperBand.etaBinomCoeff j 4 := by
      unfold OnlineZetaEtaUpperBand.etaBinomCoeff
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg _) (by positivity))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
        norm_pow, norm_neg, norm_one, one_pow]
    have h := norm_cpow_inv_le (n := j + 1) (Nat.succ_pos j) hσ
    have hcast : ((((j + 1 : ℕ) : ℝ) : ℂ) ^ s) = (((j + 1 : ℝ) : ℂ) ^ s) := by
      congr 1; norm_num
    rw [hcast] at h
    have h2 : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) = 1 / (j + 1 : ℝ) := by norm_num
    rw [h2] at h
    simpa using mul_le_mul_of_nonneg_left h hc
  -- main term j=0, others bounded above
  have h0 := hterm 0 (by norm_num)
  have h1 := hterm 1 (by norm_num)
  have h2 := hterm 2 (by norm_num)
  have h3 := hterm 3 (by norm_num)
  rw [coeff_zero] at h0; rw [coeff_one] at h1; rw [coeff_two] at h2; rw [coeff_three] at h3
  -- ‖T0‖ ≥ 15/16 * 1 = 15/16; ‖Tj‖ ≤ cj/(j+1)
  have hT0 : (15 : ℝ) / 16 ≤ ‖(-1 : ℂ) ^ 0 * (OnlineZetaEtaUpperBand.etaBinomCoeff 0 4 : ℂ) *
      (1 / ((((0 + 1 : ℝ) : ℂ) ^ s)))‖ := by
    simp only [pow_zero, one_mul]
    rw [show ((0 + 1 : ℝ) : ℂ) = (1 : ℂ) by norm_num]
    simp [coeff_zero]
  calc (1 : ℝ) / 4 ≤ (15 : ℝ) / 16 - (11 / 16) * (1 / 2) - (5 / 16) * (1 / 3) - (1 / 16) * (1 / 4) := by norm_num
    _ ≤ ‖(-1 : ℂ) ^ 0 * (OnlineZetaEtaUpperBand.etaBinomCoeff 0 4 : ℂ) *
          (1 / ((((0 + 1 : ℝ) : ℂ) ^ s)))‖
        - ‖(-1 : ℂ) ^ 1 * (OnlineZetaEtaUpperBand.etaBinomCoeff 1 4 : ℂ) *
          (1 / ((((1 + 1 : ℝ) : ℂ) ^ s)))‖
        - ‖(-1 : ℂ) ^ 2 * (OnlineZetaEtaUpperBand.etaBinomCoeff 2 4 : ℂ) *
          (1 / ((((2 + 1 : ℝ) : ℂ) ^ s)))‖
        - ‖(-1 : ℂ) ^ 3 * (OnlineZetaEtaUpperBand.etaBinomCoeff 3 4 : ℂ) *
          (1 / ((((3 + 1 : ℝ) : ℂ) ^ s)))‖ := by
          have h1' : ‖(-1 : ℂ) ^ 1 * (OnlineZetaEtaUpperBand.etaBinomCoeff 1 4 : ℂ) *
              (1 / ((((1 + 1 : ℝ) : ℂ) ^ s)))‖ ≤ 11 / 32 := by
            have := h1
            norm_num [coeff_one, coeff_two, coeff_three] at this ⊢
            exact this
          have h2' : ‖(-1 : ℂ) ^ 2 * (OnlineZetaEtaUpperBand.etaBinomCoeff 2 4 : ℂ) *
              (1 / ((((2 + 1 : ℝ) : ℂ) ^ s)))‖ ≤ 5 / 48 := by
            have := h2
            norm_num [coeff_one, coeff_two, coeff_three] at this ⊢
            exact this
          have h3' : ‖(-1 : ℂ) ^ 3 * (OnlineZetaEtaUpperBand.etaBinomCoeff 3 4 : ℂ) *
              (1 / ((((3 + 1 : ℝ) : ℂ) ^ s)))‖ ≤ 1 / 64 := by
            have := h3
            norm_num [coeff_one, coeff_two, coeff_three] at this ⊢
            exact this
          linarith [hT0, h1', h2', h3']
    _ ≤ ‖((-1 : ℂ) ^ 0 * (OnlineZetaEtaUpperBand.etaBinomCoeff 0 4 : ℂ) *
          (1 / ((((0 + 1 : ℝ) : ℂ) ^ s))))
        + ((-1 : ℂ) ^ 1 * (OnlineZetaEtaUpperBand.etaBinomCoeff 1 4 : ℂ) *
          (1 / ((((1 + 1 : ℝ) : ℂ) ^ s))))
        + ((-1 : ℂ) ^ 2 * (OnlineZetaEtaUpperBand.etaBinomCoeff 2 4 : ℂ) *
          (1 / ((((2 + 1 : ℝ) : ℂ) ^ s))))
        + ((-1 : ℂ) ^ 3 * (OnlineZetaEtaUpperBand.etaBinomCoeff 3 4 : ℂ) *
          (1 / ((((3 + 1 : ℝ) : ℂ) ^ s))))‖ := by
          have htri : ∀ a b c d : ℂ, ‖a‖ - ‖b‖ - ‖c‖ - ‖d‖ ≤ ‖a + b + c + d‖ := by
            intro a b c d
            have h1 : ‖a‖ ≤ ‖a + b + c + d‖ + ‖b + c + d‖ := by
              have h := norm_add_le (a + b + c + d) (-(b + c + d))
              rw [show a + b + c + d + -(b + c + d) = a by abel] at h
              rw [norm_neg] at h
              exact h
            have h2 : ‖b + c + d‖ ≤ ‖b‖ + ‖c‖ + ‖d‖ := by
              have h := norm_add_le b (c + d)
              rw [show b + (c + d) = b + c + d by ring] at h
              have h' := norm_add_le c d
              linarith
            linarith
          rw [zero_add]
          exact htri _ _ _ _
  simp


/-- `‖Γ s‖ ≥ 1/3` for `1 ≤ Re s ≤ 9/5`, `|Im s| ≤ 6/100` (via `Γ(s+1)`,
Part B mid bound `11/50`, and `Γ(Re+1) ≥ 4/5` for `Re+1 ∈ [2, 14/5]`). -/
theorem norm_Gamma_ge_mid {s : ℂ} (hσ : (1 : ℝ) ≤ s.re) (hσ1 : s.re ≤ (9 : ℝ) / 5)
    (ht : |s.im| ≤ 6 / 100) : (3 : ℝ) / 10 ≤ ‖Complex.Gamma s‖ := by
  have hB : ‖Complex.Gamma (s + 1) - (Real.Gamma (s.re + 1) : ℂ)‖ ≤ 11 / 50 := by
    have hse : s + 1 = ((s.re + 1 : ℝ) : ℂ) + (s.im : ℂ) * I := by
      apply Complex.ext <;> simp
    have hbt := OnlineZetaGammaMid.norm_Gamma_add_it_sub_real_Gamma_le_mid
      (σ := s.re) (t := s.im) (by linarith) (by linarith) ht
    rw [hse]; exact hbt
  have hA : Real.Gamma (s.re + 1) ≥ 4 / 5 :=
    OnlineZetaGammaMid.real_Gamma_ge_four_fifths (by linarith) (by linarith)
  have h3 : ‖Complex.Gamma (s + 1)‖ ≥ 4 / 5 - 11 / 50 := by
    have h4 : ‖(Real.Gamma (s.re + 1) : ℂ)‖ = Real.Gamma (s.re + 1) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h5 : ‖(Real.Gamma (s.re + 1) : ℂ)‖ - ‖Complex.Gamma (s + 1)‖
        ≤ ‖(Real.Gamma (s.re + 1) : ℂ) - Complex.Gamma (s + 1)‖ := norm_sub_norm_le _ _
    have h6 : ‖(Real.Gamma (s.re + 1) : ℂ) - Complex.Gamma (s + 1)‖
        = ‖Complex.Gamma (s + 1) - (Real.Gamma (s.re + 1) : ℂ)‖ := by
      rw [← norm_sub_rev]
    rw [h4] at h5; rw [h6] at h5
    linarith
  have hG1 : Complex.Gamma (s + 1) = (s : ℂ) * Complex.Gamma s := by
    exact Complex.Gamma_add_one s (by intro hz; rw [hz] at hσ; norm_num at hσ)
  have hns : ‖s‖ ≤ 1801 / 1000 := by
    have h1 : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
      rw [Complex.sq_norm]; simp [sq, Complex.normSq_apply]
    have h2 : ‖s‖ ^ 2 ≤ (1801 / 1000 : ℝ) ^ 2 := by
      rw [h1]
      have h3 : s.im ^ 2 ≤ (6 / 100 : ℝ) ^ 2 := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
      nlinarith [sq_nonneg s.re, sq_nonneg s.im]
    have h4 : 0 ≤ ‖s‖ := norm_nonneg _
    nlinarith [h2]
  have hnorm : ‖Complex.Gamma (s + 1)‖ = ‖s‖ * ‖Complex.Gamma s‖ := by
    rw [hG1, norm_mul]
  have hpos : 0 < ‖s‖ := by
    have : (0:ℝ) < s.re := by linarith
    calc (0:ℝ) < s.re := this
      _ ≤ |s.re| := le_abs_self _
      _ ≤ ‖s‖ := Complex.abs_re_le_norm s
  have h5 : (4 / 5 - 11 / 50) / (1801 / 1000) ≤ ‖Complex.Gamma s‖ := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1801 / 1000)]
    have : (4 / 5 - 11 / 50) ≤ (1801 / 1000) * ‖Complex.Gamma s‖ := by
      calc (4 / 5 - 11 / 50) ≤ ‖Complex.Gamma (s + 1)‖ := h3
        _ = ‖s‖ * ‖Complex.Gamma s‖ := hnorm
        _ ≤ (1801 / 1000) * ‖Complex.Gamma s‖ := mul_le_mul_of_nonneg_right hns (norm_nonneg _)
    linarith
  have h6 : (3 : ℝ) / 10 ≤ (4 / 5 - 11 / 50) / (1801 / 1000) := by
    norm_num
  linarith

/-- `‖etaEuler s 4‖ ≥ 1/4` and remainder `≤ 11/200` give `‖η(s)‖ ≥ 1/12`
for `1 ≤ Re s ≤ 9/5`. -/
theorem norm_eta_ge_mid {s : ℂ} (hσ : (1 : ℝ) ≤ s.re) (hσ1 : s.re ≤ (9 : ℝ) / 5)
    (ht : |s.im| ≤ 6 / 100) :
    (1 : ℝ) / 15 ≤ ‖OnlineZetaEta3.etaStrip s‖ := by
  have heq : OnlineZetaEta3.etaStrip s = OnlineZetaEta6.etaEuler s 4 + OnlineZetaEta6.etaRemK s 4 / Complex.Gamma s :=
    OnlineZetaEta6.etaEuler_split (s := s) (by linarith) 4
  have hmain : (1 : ℝ) / 4 ≤ ‖OnlineZetaEta6.etaEuler s 4‖ := etaEuler_four_norm_ge hσ
  have hrem : ‖OnlineZetaEta6.etaRemK s 4‖ ≤ 11 / 200 := by
    have hb := etaRemK_norm_bound_mid hσ hσ1 4
    have hexp : Real.exp (-1) ≤ 37 / 100 := by
      rw [show (-1 : ℝ) = -(1 : ℝ) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
      have := Real.exp_one_gt_d9
      nlinarith
    have h1 : (1 : ℝ) / (s.re + (4 : ℝ)) ≤ 1 / 5 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < s.re + 4)]; nlinarith
    calc ‖OnlineZetaEta6.etaRemK s 4‖ ≤ (1 / 2 : ℝ) ^ 4 * (1 / (s.re + (4 : ℝ)) + (9 / 5 : ℝ) * Real.exp (-1)) := hb
      _ ≤ (1 / 2 : ℝ) ^ 4 * (1 / 5 + (9 / 5 : ℝ) * (37 / 100)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith
      _ ≤ 11 / 200 := by norm_num
  have hremd : ‖OnlineZetaEta6.etaRemK s 4 / Complex.Gamma s‖ ≤ 11 / 60 := by
    have hG := norm_Gamma_ge_mid hσ hσ1 ht
    rw [Complex.norm_div]
    have hb := etaRemK_norm_bound_mid hσ hσ1 4
    have hexp : Real.exp (-1) ≤ 37 / 100 := by
      rw [show (-1 : ℝ) = -(1 : ℝ) by ring, Real.exp_neg,
        inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
      have := Real.exp_one_gt_d9
      nlinarith
    have h1 : (1 : ℝ) / (s.re + (4 : ℝ)) ≤ 1 / 5 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < s.re + 4)]; nlinarith
    have h2 : (3 : ℝ) / 10 ≤ ‖Complex.Gamma s‖ := hG
    have hnum : ‖OnlineZetaEta6.etaRemK s 4‖ ≤ (1 / 2 : ℝ) ^ 4 * (1 / 5 + (9 / 5 : ℝ) * (37 / 100)) := by
      refine le_trans hb ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith
    calc ‖OnlineZetaEta6.etaRemK s 4‖ / ‖Complex.Gamma s‖
        ≤ ((1 / 2 : ℝ) ^ 4 * (1 / 5 + (9 / 5 : ℝ) * (37 / 100))) / ‖Complex.Gamma s‖ :=
          div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ ≤ ((1 / 2 : ℝ) ^ 4 * (1 / 5 + (9 / 5 : ℝ) * (37 / 100))) / (3 / 10) := by
          gcongr
      _ ≤ 11 / 60 := by norm_num
  have htri : ‖OnlineZetaEta6.etaEuler s 4‖ - ‖OnlineZetaEta6.etaRemK s 4 / Complex.Gamma s‖
      ≤ ‖OnlineZetaEta6.etaEuler s 4 + OnlineZetaEta6.etaRemK s 4 / Complex.Gamma s‖ := by
    have h := norm_sub_le (OnlineZetaEta6.etaEuler s 4 + OnlineZetaEta6.etaRemK s 4 / Complex.Gamma s)
      (OnlineZetaEta6.etaRemK s 4 / Complex.Gamma s)
    have he : OnlineZetaEta6.etaEuler s 4 + OnlineZetaEta6.etaRemK s 4 / Complex.Gamma s
        - OnlineZetaEta6.etaRemK s 4 / Complex.Gamma s = OnlineZetaEta6.etaEuler s 4 := by ring
    rw [he] at h
    linarith
  rw [heq]
  have hnum : (1 : ℝ) / 15 ≤ ‖OnlineZetaEta6.etaEuler s 4‖ - ‖OnlineZetaEta6.etaRemK s 4 / Complex.Gamma s‖ := by
    have h1 : (1 : ℝ) / 4 - 11 / 60 ≤ ‖OnlineZetaEta6.etaEuler s 4‖ - ‖OnlineZetaEta6.etaRemK s 4 / Complex.Gamma s‖ := by linarith
    have h2 : (1 : ℝ) / 15 ≤ 1 / 4 - 11 / 60 := by norm_num
    exact le_trans h2 h1
  linarith

/-- `‖ζ s‖ ≥ 1/25` for `1 ≤ Re s ≤ 9/5`, `|Im s| ≤ 6/100`: from `η = (1 - 2^{1-s}) ζ`,
`‖η‖ ≥ 1/15` (K=4), and `‖1 - 2^{1-s}‖ ≤ 3`. -/
theorem norm_zeta_ge_mid {s : ℂ} (hσ : (1 : ℝ) ≤ s.re) (hσ1 : s.re ≤ (9 : ℝ) / 5)
    (ht : |s.im| ≤ 6 / 100) (hs1 : s ≠ 1) : (1 : ℝ) / 45 ≤ ‖riemannZeta s‖ := by
  have hden : 1 - (2 : ℂ) ^ (1 - s) ≠ 0 := by
    intro hz
    have h12 : (2 : ℂ) ^ (1 - s) = 1 := by
      have := sub_eq_zero.mp hz; exact this.symm
    have h14 : ‖(2 : ℂ) ^ (1 - s)‖ = 1 := by rw [h12, norm_one]
    have h15 : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
      have hb : (2 : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; ring
      rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]; simp
    rw [h15] at h14
    have h16 : (1 : ℝ) - s.re = 0 := by
      have h17 : (1 - s.re) * Real.log (2 : ℝ) = 0 * Real.log (2 : ℝ) := by
        have h18 : Real.log ((2 : ℝ) ^ (1 - s.re)) = Real.log ((2 : ℝ) ^ (0 : ℝ)) := by
          rw [h14]; norm_num
        rw [Real.log_rpow (by norm_num : (0:ℝ) < 2), Real.log_rpow (by norm_num : (0:ℝ) < 2)] at h18
        exact h18
      have h19 : Real.log (2 : ℝ) ≠ 0 := Real.log_ne_zero.mpr (by norm_num)
      rcases (mul_eq_mul_right_iff).mp h17 with h | h
      · exact h
      · exact absurd h h19
    have h_eq : s.re = 1 := by linarith
    have h20 : s.im = 0 := by
      have h21 : (2 : ℂ) ^ (1 - s) = Complex.exp ((1 - s) * ((Real.log 2 : ℝ) : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0)]
        congr 1
        have h23 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
          rw [Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]
        rw [h23, mul_comm]
      rw [h21] at h12
      have h22 := (Complex.exp_eq_one_iff).mp h12
      obtain ⟨k, hk⟩ := h22
      have h23 : ((1 - s.re : ℝ) : ℂ) - ((s.im * Real.log 2 : ℝ) : ℂ) * I = (k : ℂ) * (2 * Real.pi * I) := by
        have h24 : (1 - s) * ((Real.log 2 : ℝ) : ℂ) = ((1 - s.re : ℝ) : ℂ) - ((s.im * Real.log 2 : ℝ) : ℂ) * I := by
          apply Complex.ext
          · simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.sub_im, Complex.one_im]
            rw [h_eq]; simp
          · simp only [Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re,
              Complex.I_im, Complex.sub_im]
            ring
        rw [h24] at hk
        exact hk
      have h25 : s.im * Real.log 2 = -2 * k * Real.pi := by
        have h26 := congrArg Complex.im h23
        simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
          Complex.ofReal_re] at h26
        have h27 : (k : ℂ).im = 0 := by norm_num
        rw [h27] at h26
        simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
          Complex.ofReal_re, Complex.sub_im] at h26
        simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
          Complex.ofReal_re, Complex.mul_re] at h26
        have h29 : (2 : ℂ).re = 2 := by norm_num
        have h30 : (2 : ℂ).im = 0 := by norm_num
        rw [h29, h30] at h26
        have h31 : (k : ℂ).re = (k : ℝ) := by simp
        rw [h31] at h26
        ring_nf at h26
        have h32 : s.im * Real.log 2 = -2 * (k : ℝ) * Real.pi := by linarith
        exact h32
      have h28 : |s.im * Real.log 2| ≤ (6 / 100) * (7 / 10) := by
        have h29 : Real.log 2 < 7 / 10 := by
          have := Real.log_two_lt_d9
          norm_num at this ⊢; linarith
        calc |s.im * Real.log 2| = |s.im| * |Real.log 2| := abs_mul _ _
          _ ≤ (6 / 100) * (7 / 10) := by
              rw [abs_of_pos (Real.log_pos (by norm_num))]
              apply mul_le_mul ht (le_of_lt h29) (Real.log_nonneg (by norm_num)) (by norm_num)
      have h30 : |2 * k * Real.pi| ≤ (6 / 100) * (7 / 10) := by
        have h31 : |2 * (k : ℝ) * Real.pi| = |s.im * Real.log 2| := by
          rw [h25]
          rw [show (2 : ℝ) * (k : ℝ) * Real.pi = -(-2 * (k : ℝ) * Real.pi) by ring, abs_neg]
        rw [h31]; exact h28
      have h31 : k = 0 := by
        by_contra hk0
        have h32 : (1:ℝ) ≤ |k| := by exact_mod_cast Int.one_le_abs hk0
        have h33 : |2 * k * Real.pi| ≥ 2 * Real.pi := by
          calc (2:ℝ) * Real.pi = 2 * (1:ℝ) * Real.pi := by ring
            _ ≤ 2 * |k| * Real.pi := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left h32 (by norm_num)
            _ = |2 * k * Real.pi| := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
                  abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.pi)]
                push_cast
                ring
        have h34 : (6 / 100 : ℝ) * (7 / 10) < 2 * Real.pi := by
          have := Real.pi_gt_d4
          norm_num at this ⊢; linarith
        linarith
      subst h31
      simp only [Int.cast_zero, mul_zero, zero_mul] at h25
      have h35 : s.im * Real.log 2 = 0 := by linarith [h25]
      exact (mul_eq_zero.mp h35).resolve_right (Real.log_ne_zero.mpr (by norm_num))
    have : s = (1 : ℂ) := by
      apply Complex.ext
      · simp [h_eq]
      · simp [h20]
    exact hs1 this
  have hDhi : ‖1 - (2 : ℂ) ^ (1 - s)‖ ≤ 3 := by
    have h1 : ‖1 - (2 : ℂ) ^ (1 - s)‖ ≤ 1 + ‖(2 : ℂ) ^ (1 - s)‖ := by
      have h := norm_sub_le (1 : ℂ) ((2 : ℂ) ^ (1 - s))
      rwa [norm_one] at h
    have h2 : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
      have hb : (2 : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; ring
      rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]; simp
    rw [h2] at h1
    have h3 : (2 : ℝ) ^ (1 - s.re) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num : (1 : ℝ) ≤ 2)
        (show 1 - s.re ≤ 1 by linarith)
      rwa [show (2 : ℝ) ^ (1 : ℝ) = 2 by norm_num] at h
    linarith
  have hη := norm_eta_ge_mid hσ hσ1 ht
  have hid : OnlineZetaEta3.etaStrip s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s :=
    OnlineZetaEta4.etaIdentityStrip s (by linarith) hs1
  have hDpos : (0 : ℝ) < ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
    rw [norm_pos_iff]; exact hden
  have hnorm : ‖OnlineZetaEta3.etaStrip s‖ = ‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖riemannZeta s‖ := by
    rw [hid, norm_mul]
  rw [hnorm] at hη
  have h2 : (1 : ℝ) / 45 ≤ (1 / 15) / 3 := by norm_num
  calc (1 : ℝ) / 45 ≤ (1 / 15) / 3 := h2
    _ ≤ ‖riemannZeta s‖ := by
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
        calc (1 : ℝ) / 15 ≤ ‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖riemannZeta s‖ := hη
          _ ≤ 3 * ‖riemannZeta s‖ := mul_le_mul_of_nonneg_right hDhi (norm_nonneg _)
          _ = ‖riemannZeta s‖ * 3 := by ring

/-- `‖ffun s‖ ≥ 1/25` for `1 ≤ Re s ≤ 9/5`, `|Im s| ≤ 6/100`. -/
theorem norm_ffun_ge_mid {s : ℂ} (hσ : (1 : ℝ) ≤ s.re) (hσ1 : s.re ≤ (9 : ℝ) / 5)
    (ht : |s.im| ≤ 6 / 100) : (1 : ℝ) / 45 * ‖s - 1‖ ≤ ‖OnlineZetaPoleRemoved.ffun s‖ := by
  by_cases hs1 : s = 1
  · subst hs1
    simp
  have hff : OnlineZetaPoleRemoved.ffun s = (s - 1) * riemannZeta s :=
    OnlineZetaPoleRemoved.ffun_eq_off_one hs1
  rw [hff, norm_mul]
  have hz := norm_zeta_ge_mid hσ hσ1 ht hs1
  calc (1 : ℝ) / 45 * ‖s - 1‖ = ‖s - 1‖ * (1 / 45 : ℝ) := by ring
    _ ≤ ‖s - 1‖ * ‖riemannZeta s‖ :=
        mul_le_mul_of_nonneg_left hz (norm_nonneg _)

end OnlineZetaEta6Mid
