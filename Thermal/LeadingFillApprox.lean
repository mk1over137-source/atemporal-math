/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFillBounded

@[expose] public section

/-!
# Approximating the tilt without imposing a positive lower bound
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Fill


variable {ν : Measure Circle} {s σ : Circle → ℝ} {n : ℕ} {γ : ℝ}

/-- Truncate the upper tail and add a positive floor tending to zero. -/
def approx (s : Circle → ℝ) (k : ℕ) (z : Circle) :=
  min (s z) (k : ℝ) + ((k : ℝ) + 1)⁻¹

theorem approx_bounded (hm : Measurable s) (hs : ∀ z, 0 ≤ s z) (k : ℕ) :
    BoundedTilt (approx s k) ((k : ℝ) + 1)⁻¹ ((k : ℝ) + 1) := by
  refine ⟨(hm.min measurable_const).add measurable_const, by positivity, ?_, ?_⟩
  · exact fun z => le_add_of_nonneg_left (le_min (hs z) (Nat.cast_nonneg _))
  exact fun _ => add_le_add (min_le_right _ _) (inv_le_one_of_one_le₀ (by linarith))

theorem approx_upper (s : Circle → ℝ) (k : ℕ) (z : Circle) :
    approx s k z ≤ s z + 1 :=
  add_le_add (min_le_left _ _) (inv_le_one_of_one_le₀ (by linarith))

theorem approx_limit (s : Circle → ℝ) (z : Circle) :
    Tendsto (fun k => approx s k z) atTop (𝓝 (s z)) := by
  have h : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hu := h.const_add (s z)
  rw [add_zero] at hu
  refine hu.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (s z))]
    with k hk
  rw [approx, min_eq_left hk]

theorem approx_mass [IsFiniteMeasure ν] (hm : Measurable s) (hs : ∀ z, 0 ≤ s z)
    (hi : Integrable s ν) :
    Tendsto (fun k => ∫ z, approx s k z ∂ν) atTop (𝓝 (∫ z, s z ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => s z + 1)
    (fun k => (approx_bounded hm hs k).meas.aestronglyMeasurable)
    (hi.add (integrable_const 1)) ?_ (ae_of_all _ (approx_limit s))
  intro k
  exact ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg ((approx_bounded hm hs k).positive z).le]
    exact approx_upper s k z

theorem approx_weight [ν.IsHaarMeasure] (n : ℕ) (hγ : 0 ≤ γ) (hg : γ < 1)
    (a : Profile ν σ) (hm : Measurable s) (hs : ∀ z, 0 ≤ s z) (hi : Integrable s ν) :
    Tendsto (fun k => ∫ z, weight ν γ σ (approx s k) z ∂configBase ν n)
      atTop (𝓝 (∫ z, weight ν γ σ s z ∂configBase ν n)) := by
  have hu := weight_integrable n hγ hg.le a (hm.add measurable_const)
    (fun z => add_nonneg (hs z) zero_le_one) (hi.add (integrable_const 1))
  refine tendsto_integral_of_dominated_convergence _ (fun k =>
    (weight_measurable n hγ a.meas (approx_bounded hm hs k).meas).aestronglyMeasurable) hu ?_ ?_
  · intro k
    have ht z := ((approx_bounded hm hs k).positive z).le
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (weight_nonneg ν γ σ ht z)]
      exact weight_mono ν σ hg.le ht (approx_upper s k) z
  refine ae_of_all _ fun z => ?_
  unfold weight
  refine tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => tendsto_const_nhds.mul ?_)
  exact (approx_limit s (z i)).rpow tendsto_const_nhds (Or.inr (sub_pos.mpr hg))

end Thermal.Stability.Rate.Leading.Fill
