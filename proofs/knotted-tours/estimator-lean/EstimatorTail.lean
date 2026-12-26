/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import EmpiricalFourier
import LatticeDensity

/-! # Bias of a Fourier cutoff for a law with stretched exponential decay -/

open MeasureTheory Filter Set LatticeLimit
open scoped Real
namespace DensityEstimate
noncomputable section

variable {C c B : ℝ} {ν : ProbabilityMeasure ℝ}

private theorem integrable_decay (hc : 0 < c) (C : ℝ) :
    Integrable (fun s : ℝ => C * Real.exp (-c * |s| ^ (1/6:ℝ))) := by
  simpa [Real.norm_eq_abs] using integrable_envelope (by norm_num : (0:ℝ) < 1/6) hc C 0

/-- Constant in the integrated tail estimate. -/
def tailCost (C c : ℝ) := ∫ s : ℝ, C * Real.exp (-(c/2) * |s| ^ (1/6:ℝ))

private theorem tail_bound (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {g : ℝ → ℂ} (h : ∀ s, ‖g s‖ ≤ C * Real.exp (-c * |s| ^ (1/6:ℝ))) :
    ‖∫ s in (Icc (-B) B)ᶜ, g s‖ ≤ tailCost C c * Real.exp (-(c/2)*B^(1/6:ℝ)) := by
  have hi := (integrable_decay (half_pos hc) C).mul_const (Real.exp (-(c/2)*B^(1/6:ℝ)))
  rw [tailCost, ← integral_mul_const]
  refine (norm_integral_le_of_norm_le hi.integrableOn ?_).trans
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => by positivity))
  filter_upwards [ae_restrict_mem (measurableSet_Icc.compl)] with s hs
  have hs' : B ≤ |s| := le_of_not_ge fun he => hs (abs_le.mp he)
  refine (h s).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [Real.exp_le_exp]
  nlinarith [Real.rpow_le_rpow hB hs' (by norm_num : (0:ℝ) ≤ 1/6)]

private theorem inverse_wave (ν : ProbabilityMeasure ℝ) (x : ℝ) :
    (density ν x : ℂ) = ∫ s, cyclicChar ν s * wave s (-x) := by
  rw [ofReal_density,Real.fourier_real_eq]
  congr 1
  funext s
  rw [Circle.smul_def,smul_eq_mul,Real.fourierChar_apply,mul_comm]
  unfold wave
  push_cast
  ring_nf

theorem cutoff_error (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h : ∀ s, ‖cyclicChar ν s‖ ≤ C * Real.exp (-c * |s| ^ (1/6:ℝ))) (x : ℝ) :
    ‖cut B (cyclicChar ν) x - (density ν x : ℂ)‖ ≤
      tailCost C c * Real.exp (-(c/2)*B^(1/6:ℝ)) := by
  let g := fun s => cyclicChar ν s * wave s (-x)
  have hg (s : ℝ) : ‖g s‖ ≤ C * Real.exp (-c * |s| ^ (1/6:ℝ)) := by
    rw [show g s = cyclicChar ν s * wave s (-x) from rfl,norm_mul,wave_norm,mul_one]
    exact h s
  have hcont : Continuous (charFun (ν : Measure ℝ)) := continuous_charFun
  have hi : Integrable g :=
    (integrable_decay hc C).mono' (show Continuous g by unfold g cyclicChar wave; fun_prop
      ).aestronglyMeasurable (Eventually.of_forall hg)
  rw [inverse_wave,norm_sub_rev,← integral_add_compl (s := Icc (-B) B) measurableSet_Icc hi]
  unfold cut
  rw [add_sub_cancel_left]
  exact tail_bound hc hC hB hg

end
end DensityEstimate
