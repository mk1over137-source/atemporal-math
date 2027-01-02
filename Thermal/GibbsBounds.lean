/-
Authors: Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
AI-assisted proof development and formalisation by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.GibbsWeight
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Product measure bounds for the Gibbs reduction

Sufficient conditions covering a finite angle measure, a bounded Vandermonde
factor and a potential bounded from above. No positive lower bound on the
one-body density is needed.
-/

open MeasureTheory Filter Real Topology

namespace Thermal

variable {X : Type*} [MeasurableSpace X] {N : ℕ}
  {ν : Measure X} [SigmaFinite ν]

private theorem product_envelope {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| + ∏ i ∈ s, |b i| ≤
      ∏ i ∈ s, (|b i| + |a i - b i|) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    simp only [← Finset.abs_prod] at ih ⊢
    let A := ∏ j ∈ s, a j
    let B := ∏ j ∈ s, b j
    have hA : |A| ≤ |A - B| + |B| := by simpa using abs_add_le (A - B) B
    have hdiff : |a i * A - b i * B| ≤ |a i - b i| * |A| + |b i| * |A - B| := by
      rw [← abs_mul, ← abs_mul]
      convert abs_add_le ((a i - b i) * A) (b i * (A - B)) using 2
      ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    linarith only [hdiff, mul_le_mul_of_nonneg_left hA (abs_nonneg (a i - b i))]

private theorem tensor_bound {D : (Fin N → X) → ℝ} {C : ℝ}
    (hD : Measurable D) (hC : ∀ x, |D x| ≤ C) {f g : X → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) :
    let μ := Measure.pi (fun _ : Fin N ↦ ν)
    |(∫ x, D x * ∏ j, f (x j) ∂μ) - (∫ x, D x * ∏ j, g (x j) ∂μ)| ≤
      |C| * (((∫ y, |g y| ∂ν) + (∫ y, |f y - g y| ∂ν)) ^ N - (∫ y, |g y| ∂ν) ^ N) := by
  let μ := Measure.pi (fun _ : Fin N ↦ ν)
  let u y := |g y| + |f y - g y|
  have hi : Integrable u ν := hg.abs.add (hf.sub' hg).abs
  have tensor {v : X → ℝ} (hv : Integrable v ν) :
      Integrable (fun x ↦ ∏ j, v (x j)) μ :=
    Integrable.fintype_prod (f := fun _ : Fin N ↦ v) fun _ ↦ hv
  have hD' : ∀ᵐ x ∂μ, ‖D x‖ ≤ C := ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hC x)
  have hF := (tensor hf).bdd_mul hD.aestronglyMeasurable hD'
  have hG := (tensor hg).bdd_mul hD.aestronglyMeasurable hD'
  dsimp only
  rw [← integral_sub hF hG]
  refine le_trans abs_integral_le_integral_abs ?_
  refine le_trans (integral_mono (hF.sub' hG).abs
    (((tensor hi).sub' (tensor hg.abs)).const_mul |C|) ?_) ?_
  · intro x
    dsimp only
    rw [← mul_sub, abs_mul]
    exact mul_le_mul ((hC x).trans (le_abs_self _))
      (le_sub_iff_add_le.mpr (product_envelope Finset.univ (fun i ↦ f (x i))
        (fun i ↦ g (x i)))) (abs_nonneg _) (abs_nonneg _)
  · rw [integral_const_mul, integral_sub (tensor hi) (tensor hg.abs)]
    unfold μ
    rw [integral_fintype_prod_eq_pow, integral_fintype_prod_eq_pow (fun y ↦ |g y|),
      Fintype.card_fin]
    unfold u
    rw [integral_add hg.abs (hf.sub' hg).abs]

/-- Continuity of the weighted product integral under one-body L¹ convergence. -/
theorem tendsto_weighted_product {ι : Type*} {l : Filter ι} {f : ι → X → ℝ}
    {g : X → ℝ} {D : (Fin N → X) → ℝ} {C : ℝ}
    (hf : ∀ i, Integrable (f i) ν) (hg : Integrable g ν)
    (ht : Tendsto (fun i ↦ ∫ y, |f i y - g y| ∂ν) l (𝓝 0))
    (hD : Measurable D) (hC : ∀ x, |D x| ≤ C) :
    Tendsto (fun i ↦ ∫ x, D x * ∏ j, f i (x j) ∂Measure.pi (fun _ : Fin N ↦ ν)) l
      (𝓝 (∫ x, D x * ∏ j, g (x j) ∂Measure.pi (fun _ : Fin N ↦ ν))) := by
  let A := ∫ y, |g y| ∂ν
  have h := (((ht.const_add A).pow N).sub_const (A ^ N)).const_mul |C|
  rw [add_zero, sub_self, mul_zero] at h
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) ?_ h
  intro i
  rw [Real.dist_eq]
  exact tensor_bound hD hC (hf i) hg

end Thermal
