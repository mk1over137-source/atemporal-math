/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCommon

@[expose] public section

/-!
# Continuity of the joint reference density
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {g : ℝ}

/-- Density as an element of the space with uniform norm. -/
def ensembleMap (n : ℕ) (u : Ioi (0 : ℝ)) : C(Fin n → Circle, ℝ) :=
  ⟨Sharp.P n u, Sharp.P_continuous n u.property.le⟩

/-- Positivity of the limiting exponent gives joint continuity at coincidences. -/
theorem ensembleMap_cont (n : ℕ) : Continuous (ensembleMap n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  refine continuous_iff_continuousAt.mpr fun ⟨u,y⟩ => ?_
  let g : Ioi (0 : ℝ) × (Fin n → Circle) → ℝ := fun p => p.1
  have hg : Continuous g := continuous_subtypeVal.comp continuous_fst
  have hp : 0 < g (u,y) := u.property
  have hc : Continuous (chordProduct (n := n) (X := Circle)) :=
    continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      (continuous_apply i).dist (continuous_apply j)
  have h₁ := (angleCost_continuousAt n hp.le).comp hg.continuousAt
  have h₂ : ContinuousAt (fun p => ((2 * π) ^ (1 - g p)) ^ n) (u,y) :=
    (continuousAt_const.rpow (continuousAt_const.sub hg.continuousAt)
      (Or.inl two_pi_pos.ne')).pow n
  have h₃ := (hc.comp continuous_snd).continuousAt.rpow
    (continuousAt_const.mul hg.continuousAt) (Or.inr (mul_pos two_pos hp))
  exact ((Real.continuous_exp.continuousAt.comp h₁.neg).div h₂ (by dsimp; positivity)).mul h₃

/-- Uniform convergence of reference densities. -/
theorem ensembleMap_limit (n : ℕ) {γ : ℕ → ℝ} (hp : ∀ j, 0 < γ j)
    (hg : 0 < g) (ht : Tendsto γ atTop (𝓝 g)) :
    Tendsto (fun j => ‖ensembleMap n ⟨γ j, hp j⟩ - ensembleMap n ⟨g, hg⟩‖) atTop (𝓝 0) := by
  have hu : Tendsto (fun j => (⟨γ j,hp j⟩ : Ioi (0 : ℝ))) atTop (𝓝 ⟨g,hg⟩) :=
    tendsto_subtype_rng.mpr ht
  have h := ((ensembleMap_cont n).tendsto ⟨g,hg⟩).comp hu
  exact tendsto_iff_norm_sub_tendsto_zero.mp h

end Thermal.Stability.Rate.Leading
