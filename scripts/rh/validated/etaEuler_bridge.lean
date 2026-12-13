import Mathlib
import RhAttack.OnlineZetaEta6
import RhAttack.OnlineZetaEtaUpperBand
import RhAttack.OnlineZetaArcPieceBase

open Real Complex

noncomputable section

namespace BridgeTest

/-- Bridge: the real part of `etaEuler s 50` is the `sreTerm` sum. -/
theorem etaEuler_re (s : ℂ) :
    (OnlineZetaEta6.etaEuler s 50).re =
      ∑ j ∈ Finset.range 50, OnlineZetaArcPiece.sreTerm j s.re s.im := by
  rw [OnlineZetaEtaUpperBand.etaEuler_eq_sum_binom, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  -- 1 / (n ^ s) = n ^ (-s), with the base put in ((j+1:ℕ):ℝ):ℂ) form
  have h1 : (1 : ℂ) / ((((j + 1 : ℝ) : ℂ) ^ s)) = ((((j + 1 : ℕ) : ℝ) : ℂ) ^ (-s)) := by
    rw [one_div, Complex.cpow_neg]
    norm_cast
  rw [h1]
  -- pull the real coefficient out as a single complex coercion
  have h2 : (-1 : ℂ) ^ j * (OnlineZetaEtaUpperBand.etaBinomCoeff j 50 : ℂ)
      = ((((-1 : ℝ) ^ j * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  simp only [zero_mul, sub_zero]
  rw [OnlineZetaEtaUpperBand.cpow_neg_re (j + 1) (Nat.succ_pos j) s]
  simp only [OnlineZetaArcPiece.sreTerm]
  -- reconcile the log arguments: log ↑(j+1) = log (↑j + 1)
  have h3 : Real.log ((j + 1 : ℕ) : ℝ) = Real.log ((j : ℝ) + 1) := by
    congr 1
    push_cast
    ring
  rw [h3]
  -- reconcile (-s.re) * log  =  -(s.re * log), then close by ring (exp/cos/log as atoms)
  simp only [neg_mul]
  ring

/-- Bridge: the imaginary part of `etaEuler s 50` is the `simTerm` sum. -/
theorem etaEuler_im (s : ℂ) :
    (OnlineZetaEta6.etaEuler s 50).im =
      ∑ j ∈ Finset.range 50, OnlineZetaArcPiece.simTerm j s.re s.im := by
  rw [OnlineZetaEtaUpperBand.etaEuler_eq_sum_binom, Complex.im_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h1 : (1 : ℂ) / ((((j + 1 : ℝ) : ℂ) ^ s)) = ((((j + 1 : ℕ) : ℝ) : ℂ) ^ (-s)) := by
    rw [one_div, Complex.cpow_neg]
    norm_cast
  rw [h1]
  have h2 : (-1 : ℂ) ^ j * (OnlineZetaEtaUpperBand.etaBinomCoeff j 50 : ℂ)
      = ((((-1 : ℝ) ^ j * OnlineZetaEtaUpperBand.etaBinomCoeff j 50 : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [h2, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  simp only [zero_mul]
  rw [OnlineZetaEtaUpperBand.cpow_neg_im (j + 1) (Nat.succ_pos j) s]
  simp only [OnlineZetaArcPiece.simTerm]
  have h3 : Real.log ((j + 1 : ℕ) : ℝ) = Real.log ((j : ℝ) + 1) := by
    congr 1
    push_cast
    ring
  rw [h3]
  -- simTerm has (-1)^(j+1) = (-1)^j * (-1); cpow_neg_im has a leading negation
  have hsign : (-1 : ℝ) ^ (j + 1) = (-1 : ℝ) ^ j * (-1 : ℝ) := by
    rw [pow_succ]
  rw [hsign]
  simp only [neg_mul, mul_neg, mul_one]
  ring

end BridgeTest

end
