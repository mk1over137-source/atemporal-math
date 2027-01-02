/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialCenter

@[expose] public section

/-!
# Distributing the exceptional intensity over both reference groups
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {p H K k n : ℝ} {a b : ℂ}
  {f g ρ u v : Circle → ℝ}

/-- Add the fraction k/n of the missing intensity to a group of mass k. -/
def restoreGroup (p k n : ℝ) (f v : Circle → ℝ) (z : Circle) : ℝ :=
  (1 - p) * f z + p * (k / n) * v z

private theorem restore_nonneg (hp : 0 ≤ p) (hq : p ≤ 1) (hk : 0 ≤ k) (hn : 0 ≤ n)
    (hf : ∀ z, 0 ≤ f z) (hv : ∀ z, 0 ≤ v z) (z : Circle) :
    0 ≤ restoreGroup p k n f v z :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hq) (hf z))
    (mul_nonneg (mul_nonneg hp (div_nonneg hk hn)) (hv z))

private theorem restore_mass (hn : 0 < n) (df : Profile ν f) (dv : Profile ν v)
    (hf : (∫ z, f z ∂ν) = k) (hv : (∫ z, v z ∂ν) = n) (p : ℝ) :
    (∫ z, restoreGroup p k n f v z ∂ν) = k := by
  unfold restoreGroup
  rw [integral_add (df.mass.const_mul _) (dv.mass.const_mul _),
    integral_const_mul, integral_const_mul, hf, hv, mul_assoc p, div_mul_cancel₀ _ hn.ne']
  ring

private theorem restore_point {x y r : ℝ} (hp : 0 < p) (hq : p < 1)
    (hk : 0 < k) (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 < r) :
    let z := (1 - p) * x + p * (k / n) * y
    z * log (z / (k * r)) ≤ (1 - p) * (x * log (x / (k * r))) +
      p * (k / n) * (y * log (y / (n * r))) := by
  have hq' := sub_pos.mpr hq
  have ht := pair_log_sum (mul_nonneg hq'.le hx)
    (mul_nonneg (show 0 ≤ p * (k / n) by positivity) hy)
    (mul_pos hq' (mul_pos hk hr)) (mul_pos (mul_pos hp (div_pos hk hn)) (mul_pos hn hr))
  have he : (1 - p) * (k * r) + p * (k / n) * (n * r) = k * r := by field_simp; ring
  rw [he, mul_div_mul_left _ _ hq'.ne', mul_div_mul_left _ _ (by positivity : p * (k / n) ≠ 0),
    mul_assoc (1 - p), mul_assoc (p * (k / n))] at ht
  exact ht

private theorem restore_entropy (hp : 0 < p) (hq : p < 1) (hk : 0 < k)
    (hn : 0 < n) (ha : ‖a‖ < 1) (df : Profile ν f) (dv : Profile ν v)
    (dr : Profile ν (restoreGroup p k n f v)) :
    relative ν (restoreGroup p k n f v) (fun z => k * poissonP a z) ≤
      (1 - p) * relative ν f (fun z => k * poissonP a z) +
        p * (k / n) * relative ν v (fun z => n * poissonP a z) := by
  have hc : Continuous (fun z => k * poissonP a z) :=
    continuous_const.mul (poissonP_continuous ha)
  have h (z) := mul_pos hk (poissonP_pos ha z)
  have hf := relative_integrable df hc h
  have hv := relative_integrable (r := fun z => n * poissonP a z) dv
    (continuous_const.mul (poissonP_continuous ha)) (fun z => mul_pos hn (poissonP_pos ha z))
  unfold relative
  rw [← integral_const_mul, ← integral_const_mul (p * (k / n)),
    ← integral_add (hf.const_mul _) (hv.const_mul _)]
  exact integral_mono (relative_integrable dr hc h) ((hf.const_mul _).add (hv.const_mul _))
    fun z => restore_point hp hq hk hn (df.nn z) (dv.nn z) (poissonP_pos ha z)

private theorem profile_parts [IsFiniteMeasure ν] (d : Profile ν ρ) (hf : Measurable f)
    (hg : Measurable g) (hf' : ∀ z, 0 ≤ f z) (hg' : ∀ z, 0 ≤ g z)
    (he : ∀ᵐ z ∂ν, ρ z = f z + g z) : Profile ν f ∧ Profile ν g := by
  have h : Profile ν (fun z => f z + g z) := by
    refine ⟨hf.add hg, fun z => add_nonneg (hf' z) (hg' z), d.mass.congr he, d.ent.congr ?_⟩
    filter_upwards [he] with z hz
    rw [hz]
  exact ⟨h.subprofile hf hf' fun z => le_add_of_nonneg_right (hg' z),
    h.subprofile hg hg' fun z => le_add_of_nonneg_left (hf' z)⟩

/-- Restore each group proportionally to its total mass. The entropy loss is
at most p times the larger exceptional relative entropy. -/
theorem restore_fit [IsFiniteMeasure ν] (hm : 0 < m) (hp : 0 < p) (hq : p < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (d : Profile ν ρ) (dv : Profile ν v)
    (hv : (∫ z, v z ∂ν) = m + 1) (he : ρ = mix p u v) (fit : pairFit ν m u a b H)
    (h₁ : relative ν v (fun z => (m + 1 : ℝ) * poissonP a z) ≤ K)
    (h₂ : relative ν v (fun z => (m + 1 : ℝ) * poissonP b z) ≤ K) :
    pairFit ν m ρ a b ((1 - p) * H + p * K) := by
  have hn : 0 < (m + 1 : ℝ) := by positivity
  have hm' := (Nat.cast_pos.mpr hm : (0 : ℝ) < m)
  obtain ⟨f, g, df, dg, hf, hg, hu, hh⟩ := fit
  let F := restoreGroup p 1 (m + 1) f v
  let G := restoreGroup p m (m + 1) g v
  have hi : ∀ᵐ z ∂ν, ρ z = F z + G z := by
    filter_upwards [hu] with z hz
    rw [he, mix, hz]
    unfold F G restoreGroup
    field_simp
    ring
  have hf' : Measurable F := (measurable_const.mul df.meas).add (measurable_const.mul dv.meas)
  have hg' : Measurable G := (measurable_const.mul dg.meas).add (measurable_const.mul dv.meas)
  obtain ⟨dF, dG⟩ := profile_parts d hf' hg'
    (restore_nonneg hp.le hq.le zero_le_one hn.le df.nn dv.nn)
    (restore_nonneg hp.le hq.le hm'.le hn.le dg.nn dv.nn) hi
  refine ⟨F, G, dF, dG, restore_mass hn df dv hf hv p, restore_mass hn dg dv hg hv p, hi, ?_⟩
  have hF := restore_entropy hp hq one_pos hn ha df dv dF
  have hG := restore_entropy hp hq hm' hn hb dg dv dG
  simp only [one_mul] at hF
  have hu' : p * (1 / (m + 1 : ℝ)) * K + p * (m / (m + 1 : ℝ)) * K = p * K := by
    field_simp
    ring
  linarith only [hF, hG, hu', mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hq.le),
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ p * (1 / (m + 1 : ℝ))),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ p * (m / (m + 1 : ℝ)))]

end Thermal.Stability.Rate.Leading
