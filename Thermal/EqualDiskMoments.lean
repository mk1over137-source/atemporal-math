/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualDiskDefs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section

/-!
# Power moments determine finite measures on the circle
-/

open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Mobius

private def angleCoord : Circle ≃ₜ AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm

private theorem character (k : ℕ) (z : Circle) :
    AddCircle.fourier (k : ℤ) (angleCoord z) = (z : ℂ) ^ k := by
  rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul,
    ← AddCircle.homeomorphCircle_apply one_ne_zero, angleCoord,
    Homeomorph.apply_symm_apply, Circle.coe_zpow, zpow_natCast]

variable {μ ν : Measure Circle}

private theorem equal_fourier
    (h : ∀ k : ℕ, (∫ z, (z : ℂ)^k ∂μ) = ∫ z, (z : ℂ)^k ∂ν) (k : ℤ) :
    (∫ z, AddCircle.fourier k (angleCoord z) ∂μ) =
      ∫ z, AddCircle.fourier k (angleCoord z) ∂ν := by
  cases k with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, character] using h k
  | negSucc k =>
    rw [Int.negSucc_eq, ← Nat.cast_succ]
    simp_rw [AddCircle.fourier_neg, character, integral_conj, h]

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem equal_span
    (h : ∀ k : ℕ, (∫ z, (z : ℂ)^k ∂μ) = ∫ z, (z : ℂ)^k ∂ν)
    (g : C(AddCircle (1 : ℝ), ℂ))
    (hg : g ∈ Submodule.span ℂ (range AddCircle.fourier)) :
    (∫ z, g (angleCoord z) ∂μ) = ∫ z, g (angleCoord z) ∂ν := by
  have hi (η : Measure Circle) [IsFiniteMeasure η] (f : C(AddCircle (1 : ℝ), ℂ)) :
      Integrable (fun z => f (angleCoord z)) η :=
    (f.continuous.comp angleCoord.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, rfl⟩ := hf
    exact equal_fourier h k
  | zero => simp
  | add f g _ _ ef eg =>
    simp only [add_apply, integral_add (hi _ _) (hi _ _), ef, eg]
  | smul a f _ ef =>
    simp only [smul_apply, smul_eq_mul, integral_const_mul, ef]

private theorem integral_limit (η : Measure Circle) [IsFiniteMeasure η]
    {F : ℕ → C(AddCircle (1 : ℝ), ℂ)} {g : C(AddCircle (1 : ℝ), ℂ)}
    (ht : Tendsto F atTop (𝓝 g)) :
    Tendsto (fun i => ∫ z, F i (angleCoord z) ∂η) atTop (𝓝 (∫ z, g (angleCoord z) ∂η)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖ + 1)
    (Eventually.of_forall fun i =>
      ((F i).continuous.comp angleCoord.continuous).aestronglyMeasurable) ?_
    (integrable_const _) (ae_of_all _ fun z => ?_)
  · filter_upwards [ht.norm.eventually (gt_mem_nhds (lt_add_one ‖g‖))] with i hi
    exact ae_of_all _ fun z => ((F i).norm_coe_le_norm (angleCoord z)).trans hi.le
  · exact (ContinuousMap.tendsto_iff_tendstoUniformly.mp ht).tendsto_at _

/-- Equality of nonnegative power moments, including the zeroth one, determines
a finite measure on the circle. Conjugation supplies the negative powers. -/
theorem measure_ext (h : ∀ k : ℕ, (∫ z, (z : ℂ)^k ∂μ) = ∫ z, (z : ℂ)^k ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(AddCircle (1 : ℝ), ℂ) := ⟨fun t => (f (angleCoord.symm t) : ℂ),
    Complex.continuous_ofReal.comp (f.continuous.comp angleCoord.symm.continuous)⟩
  have hg : g ∈ (Submodule.span ℂ (range AddCircle.fourier)).topologicalClosure :=
    by rw [AddCircle.span_fourier_closure_eq_top]; exact Submodule.mem_top
  obtain ⟨F, hF, ht⟩ := mem_closure_iff_seq_limit.mp hg
  have he := tendsto_nhds_unique
    ((integral_limit μ ht).congr' (Eventually.of_forall fun i => equal_span h _ (hF i)))
    (integral_limit ν ht)
  exact Complex.ofReal_injective (by simpa only [g, ContinuousMap.coe_mk,
    Homeomorph.symm_apply_apply, integral_complex_ofReal] using he)

end Thermal.Mobius
