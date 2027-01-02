/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateResidual

@[expose] public section

/-!
# Two different coordinates from every retained branch

Sum the selected coordinate measures before normalizing the law. The
argument works with arbitrary overlap of the branches as long as their
sum is dominated. Each branch can use its own labels.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
variable {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X]

/-- The unnormalized variant of the measure identity in Thermal.PacketMixture. -/
theorem law_sum (μ : Measure X) {p : ι → X → ℝ}
    (hm : ∀ i, Measurable (p i)) (hp : ∀ i x, 0 ≤ p i x) :
    law μ (fun x => ∑ i, p i x) = ∑ i, law μ (p i) := by
  ext s hs
  simp only [law, sum_apply, withDensity_apply _ hs]
  have he (x : X) : ENNReal.ofReal (∑ i, p i x) = ∑ i, ENNReal.ofReal (p i x) :=
    ENNReal.ofReal_sum_of_nonneg fun i _ => hp i x
  simp_rw [he]
  exact lintegral_finsetSum _ fun i _ => (hm i).ennreal_ofReal

variable {n : ℕ} {ν : Measure Circle}
  {U : ι → (Fin n → Circle) → ℝ} {W : (Fin n → Circle) → ℝ}

/-- One coordinate of an unnormalized law. -/
def coord (ν : Measure Circle) (W : (Fin n → Circle) → ℝ) (j : Fin n) : Measure Circle :=
  (law (Measure.pi fun _ => ν) W).map fun y => y j

theorem intensity_sum (ν : Measure Circle)
    (hm : ∀ i, Measurable (U i)) (hp : ∀ i y, 0 ≤ U i y) :
    intensity ν (fun y => ∑ i, U i y) = ∑ i, intensity ν (U i) := by
  unfold intensity
  rw [law_sum _ hm hp]
  simp_rw [Measure.map_finset_sum (measurable_pi_apply _).aemeasurable]
  exact Finset.sum_comm

theorem selected_pair {s t : ι → Fin n} (hne : ∀ i, s i ≠ t i)
    (hm : ∀ i, Measurable (U i)) (hp : ∀ i y, 0 ≤ U i y)
    (h : ∀ᵐ y ∂Measure.pi (fun _ => ν), ∑ i, U i y ≤ W y) :
    (∑ i, coord ν (U i) (s i)) + (∑ i, coord ν (U i) (t i)) ≤ intensity ν W := by
  refine le_trans ?_ (intensity_mono (P := fun y => ∑ i, U i y) h)
  rw [intensity_sum ν hm hp, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_pair (f := coord ν (U i)) (hne i)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)

theorem selected_mass (s : ι → Fin n)
    (hp : ∀ i y, 0 ≤ U i y) (hi : ∀ i, Integrable (U i) (Measure.pi fun _ => ν)) :
    (∑ i, coord ν (U i) (s i)).real Set.univ =
      ∑ i, ∫ y, U i y ∂Measure.pi (fun _ => ν) := by
  have he (i : ι) : coord ν (U i) (s i) Set.univ =
      ENNReal.ofReal (∫ y, U i y ∂Measure.pi (fun _ => ν)) := by
    rw [coord, Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ, Set.preimage_univ,
      law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ (hp i))]
  have hn (i : ι) : 0 ≤ ∫ y, U i y ∂Measure.pi (fun _ => ν) :=
    integral_nonneg (hp i)
  rw [Measure.real, sum_apply]
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i), ENNReal.toReal_ofReal
    (Finset.sum_nonneg (fun i _ => hn i))]

theorem coord_mono {P : (Fin n → Circle) → ℝ} (i : Fin n)
    (h : P ≤ᵐ[Measure.pi (fun _ => ν)] W) : coord ν P i ≤ coord ν W i :=
  Measure.map_mono (withDensity_mono (h.mono fun _ hz => ENNReal.ofReal_le_ofReal hz))
    (measurable_pi_apply i)

/-- All selected coordinates share a reference kernel. The bound uses
the sum of branch coefficients, independent of the other positions. -/
theorem selected_kernel (s : ι → Fin n) {a : ℂ} (ha : ‖a‖ < 1)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {Z C : ℝ}
    (h : ∀ i, coord ν (U i) (s i) ≤ law ν (fun z => r i * K a z))
    (hl : ∑ i, r i ≤ Z * C) :
    ∑ i, coord ν (U i) (s i) ≤ law ν (fun z => Z * (C * K a z)) := by
  refine le_trans (Finset.sum_le_sum (fun i _ => h i)) ?_
  have hm (i : ι) : Measurable (fun z => r i * K a z) :=
    measurable_const.mul (K_continuous ha).measurable
  have hp (i : ι) (z : Circle) : 0 ≤ r i * K a z := mul_nonneg (hr i) (K_pos ha z).le
  rw [← law_sum ν hm hp]
  refine withDensity_mono (ae_of_all _ (fun z => ENNReal.ofReal_le_ofReal ?_))
  dsimp only
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (K_pos ha z).le

/-- A sum of branch masses gives the retained fraction. -/
theorem retained_fraction {Z C A : ℝ} (hZ : 0 < Z) (h : 0 ≤ A) (hz : A ≤ Z)
    {s : ℝ} (he : Z - A ≤ Z * (C * s)) :
    0 ≤ A / Z ∧ A / Z ≤ 1 ∧ 1 - A / Z ≤ C * s := by
  refine ⟨div_nonneg h hZ.le, (div_le_one hZ).mpr hz, ?_⟩
  rw [show 1 - A / Z = (Z - A) / Z by rw [sub_div, div_self hZ.ne'], div_le_iff₀ hZ]
  rwa [mul_comm _ Z]

/-- The two selected coordinates alone suffice for the raw trial. Bounds
on the full weight and its integral have to come from the geometry. -/
theorem rawTrial_of_branches [ν.IsHaarMeasure]
    (hν : ν.real Set.univ = 2 * π) (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) (hg : γ ≤ 1)
    {σ : Circle → ℝ} (hc : Continuous σ) (hs : ∀ z, 0 < σ z) (hσ : (∫ z, σ z ∂ν) = n)
    (hm : Measurable W) (hp : ∀ y, 0 ≤ W y)
    (hw : W ≤ᵐ[Measure.pi (fun _ => ν)] weight ν γ σ σ)
    {Z : ℝ} (hz : (∫ y, W y ∂Measure.pi (fun _ => ν)) = Z) (hZ : 0 < Z)
    {a : ℂ} (ha : ‖a‖ < 1) {x c C : ℝ} (hd : 1 - ‖a‖ ≤ width x) (hC : 0 ≤ C)
    {s t : ι → Fin n} (hne : ∀ i, s i ≠ t i)
    (hM : ∀ i, Measurable (U i)) (hP : ∀ i y, 0 ≤ U i y)
    (h : ∀ᵐ y ∂Measure.pi (fun _ => ν), ∑ i, U i y ≤ W y)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hl : ∑ i, r i ≤ Z * C)
    (h₁ : ∀ i, coord ν (U i) (s i) ≤ law ν (fun z => r i * K a z))
    (h₂ : ∀ i, coord ν (U i) (t i) ≤ law ν (fun z => r i * K (-a) z))
    (he : Z - (∑ i, ∫ y, U i y ∂Measure.pi (fun _ => ν)) ≤ Z * (C * scale γ x))
    (gain : 1 + c * scale γ x - C * loss γ x ≤ exp (threshold n γ) * Z) :
    rawTrial ν n γ c C x := by
  let A := ∑ i, ∫ y, U i y ∂Measure.pi (fun _ => ν)
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => integral_nonneg (hP i)
  have hW := Integrable.of_integral_ne_zero (hz.trans_ne hZ.ne')
  have hi (i : ι) : Integrable (U i) (Measure.pi fun _ => ν) := by
    refine hW.mono' (hM i).aestronglyMeasurable ?_
    filter_upwards [h] with y hy
    rw [Real.norm_of_nonneg (hP i y)]
    exact (Finset.single_le_sum (f := fun j => U j y) (fun j _ => hP j y)
      (Finset.mem_univ i)).trans hy
  have ht : A ≤ Z := by
    unfold A
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    exact (integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) hW h).trans_eq hz
  obtain ⟨h₀, hm', ht'⟩ := retained_fraction hZ hA ht he
  refine rawTrial_of_pieces hν hn hγ hg hc hs hσ hm hp hw hz hZ ha hd hC h₀ hm' ht'
    (selected_pair hne hM hP h) (selected_kernel s ha hr h₁ hl)
    (selected_kernel t (by rwa [norm_neg]) hr h₂ hl) ?_ ?_ gain
  · rw [selected_mass s hP hi, mul_div_cancel₀ _ hZ.ne']
  · rw [selected_mass t hP hi, mul_div_cancel₀ _ hZ.ne']

end Thermal.Stability.Rate
