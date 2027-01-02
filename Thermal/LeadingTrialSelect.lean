/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrialDistance
public import Thermal.LeadingTrialCutoff

@[expose] public section

/-!
# Selection of a prescribed mass above the two-cap core
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {s : Circle → ℝ} {γ x z h r : ℝ}
  {B : (Fin (m + 1) → Circle) → ℝ} {E : Set (Fin (m + 1) → Circle)}

/-- An unnormalized density common to the Gibbs weight and the nominal law
at the level of intensities. Its support avoids the region used for the gain. -/
structure TrialCore (ν : Measure Circle) (m : ℕ) (γ x h : ℝ)
    (E : Set (Fin (m + 1) → Circle)) (B : (Fin (m + 1) → Circle) → ℝ) : Prop where
  meas : Measurable B
  nn : ∀ y, 0 ≤ B y
  int : Integrable B (configBase ν (m + 1))
  mass : 1 - h ≤ ∫ y, B y ∂configBase ν (m + 1)
  disjoint : ∀ y ∈ E, B y = 0
  lower : B ≤ᵐ[configBase ν (m + 1)] balancedW ν m γ x (balancedPool m x)
  project : intensity ν B ≤ law ν (balancedPool m x)

theorem balancedPool_pos (m : ℕ) (hx : 0 ≤ x) : ∀ z, 0 < balancedPool m x z :=
  pool_pos m (poleAt_internal hx) (by rw [norm_neg]; exact poleAt_internal hx)

theorem balancedPool_continuous (m : ℕ) (hx : 0 ≤ x) : Continuous (balancedPool m x) :=
  pool_continuous m (poleAt_internal hx) (by rw [norm_neg]; exact poleAt_internal hx)

variable [ν.IsHaarMeasure]

theorem balancedPool_mass (hν : ν.real univ = 2 * π) (m : ℕ) (hx : 0 ≤ x) :
    (∫ z, balancedPool m x z ∂ν) = ((m + 1 : ℕ) : ℝ) := by
  rw [balancedPool, pool_mass hν m (poleAt_internal hx) (by rw [norm_neg]; exact poleAt_internal hx),
    Nat.cast_add, Nat.cast_one]

theorem TrialCore.mass_le_one (d : TrialCore ν m γ x h E B)
    (hν : ν.real univ = 2 * π) (hx : 0 ≤ x) :
    (∫ y, B y ∂configBase ν (m + 1)) ≤ 1 := by
  have ds := profile_continuous ν (balancedPool_continuous m hx) fun z => (balancedPool_pos m hx z).le
  obtain ⟨u, du, hu, hl⟩ := submeasure_profile ds d.project
  have ht := projected_mass d.nn d.int
  rw [← hu, law_mass du.nn du.mass] at ht
  have hh := integral_mono du.mass ds.mass hl
  rw [balancedPool_mass hν m hx, ht] at hh
  exact (mul_le_iff_le_one_right (by positivity : 0 < ((m + 1 : ℕ) : ℝ))).mp hh

theorem TrialCore.selection (d : TrialCore ν m γ x h E B)
    (hν : ν.real univ = 2 * π) (hx : 0 ≤ x) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hs : tiltBounds (balancedPool m x) s) (hE : MeasurableSet E) (hz : 0 ≤ z)
    (he : h + z ≤ ∫ y in E, balancedW ν m γ x s y ∂configBase ν (m + 1)) :
    ∃ W : (Fin (m + 1) → Circle) → ℝ, Measurable W ∧ (∀ y, 0 ≤ W y) ∧
      B ≤ᵐ[configBase ν (m + 1)] W ∧ W ≤ᵐ[configBase ν (m + 1)] balancedW ν m γ x s ∧
      (∫ y, W y ∂configBase ν (m + 1)) = 1 + z := by
  let μ := configBase ν (m + 1)
  let J := balancedW ν m γ x s
  have ds := profile_continuous ν (balancedPool_continuous m hx) fun z => (balancedPool_pos m hx z).le
  have hp (w) := (ds.nn w).trans (hs.2.1 w)
  have hm : Measurable J := measurable_const.mul (weight_measurable _ hγ ds.meas hs.1)
  have hn (y) : 0 ≤ J y := mul_nonneg (exp_pos _).le (weight_nonneg ν γ _ hp y)
  have hi : Integrable J μ :=
    (weight_integrable _ hγ hg ds hs.1 hp (hs.integrable ds)).const_mul _
  have hl : B ≤ᵐ[μ] J := d.lower.mono fun y hy =>
    hy.trans (mul_le_mul_of_nonneg_left (weight_mono ν _ hg ds.nn hs.2.1 y) (exp_pos _).le)
  have hh : (∫ y, B y ∂μ) + (∫ y in E, J y ∂μ) ≤ ∫ y, J y ∂μ := by
    rw [← integral_indicator hE, ← integral_add d.int (hi.indicator hE)]
    refine integral_mono_ae (d.int.add (hi.indicator hE)) hi ?_
    filter_upwards [hl] with y hy
    change B y + E.indicator J y ≤ J y
    by_cases h : y ∈ E
    · rw [indicator_of_mem h, d.disjoint y h, zero_add]
    rwa [indicator_of_notMem h, add_zero]
  let t := 1 + z - ∫ y, B y ∂μ
  have ht : 0 ≤ t := sub_nonneg.mpr
    ((d.mass_le_one hν hx).trans (le_add_of_nonneg_right hz))
  have heq : (∫ y, B y ∂μ) + t = 1 + z := add_sub_cancel _ _
  have hu : (∫ y, B y ∂μ) + t ≤ ∫ y, J y ∂μ := by
    rw [heq]
    refine le_trans ?_ hh
    linarith only [d.mass, he]
  obtain ⟨W, hW, h₀, -, h₁, h₂, h₃⟩ :=
    select_surplus d.meas d.nn d.int hm hn hi hl ht hu
  exact ⟨W, hW, h₀, h₁, h₂, h₃.trans heq⟩

/-- The selected probability has the required deficit and a quantitative
bound on the mass error of its actual summed intensity. -/
theorem TrialCore.beforeCentre_of_mass (d : TrialCore ν m γ x h E B)
    (hν : ν.real univ = 2 * π) (hx : 0 ≤ x) (hγ : 0 < γ) (hg : γ ≤ 1)
    (hs : tiltBounds (balancedPool m x) s) (hE : MeasurableSet E) (hz : 0 ≤ z)
    (he : h + z ≤ ∫ y in E, balancedW ν m γ x s y ∂configBase ν (m + 1))
    (hr : r * profile (m + 1) γ x ≤ log (1 + z) -
      (1 - γ) * ((∫ u, s u ∂ν) - ((m + 1 : ℕ) : ℝ))) :
    beforeCentre ν m γ x (2 * ((m + 1 : ℕ) : ℝ) * (h + z)) r := by
  obtain ⟨W, hW, h₀, h₁, h₂, h₃⟩ := d.selection hν hx hγ.le hg hs hE hz he
  have hpos : 0 < 1 + z := by positivity
  have hc := balancedPool_continuous m hx
  have hp := balancedPool_pos m hx
  have ds := profile_continuous ν hc fun z => (hp z).le
  have hm := balancedPool_mass hν m hx
  obtain ⟨ρ, law⟩ := hs.law_data hν (Nat.succ_pos _) hγ hg hc ds.nn hW h₀ hpos h₃
    (u := threshold (m + 1) γ) h₂
  have hh : 0 ≤ h := by linarith only [d.mass, d.mass_le_one hν hx]
  refine ⟨_, _, law, selected_distance (Nat.succ_pos _) law ds hm hz hh d.nn d.int
    d.mass h₁ d.project, hr.trans ?_⟩
  refine hs.gain (Nat.succ_pos _) hγ.le hg hc hp hm law hpos ?_
  filter_upwards [h₂] with y hy
  rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

end Thermal.Stability.Rate.Leading
