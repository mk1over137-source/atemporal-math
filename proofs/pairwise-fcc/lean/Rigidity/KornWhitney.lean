/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.KornHarmonicCube
import Rigidity.Whitney

/-!
# Harmonic part of Korn's inequality: summation over Whitney cubes

For `w` harmonic in an open set `Ω ≠ ℝⁿ`:
`∫_Ω dist(x, Ωᶜ)² |D²w|² ≤ C ∫_Ω |Ew|²`, with `C` depending only on `n`
(Whitney covering with `λ = 4`, `hessSq_le_cube` on each cube, finite overlap).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace Rigidity.KornProof

variable {d : ℕ}

/-! ### Auxiliary lemmas -/

lemma ccube_eq_preimage (x : E d) (r : ℝ) :
    ccube x r = (WithLp.ofLp) ⁻¹' Icc (fun i => x i - r) (fun i => x i + r) := by
  ext y
  simp only [ccube, mem_ofPred_eq, abs_le, mem_preimage, mem_Icc, Pi.le_def]
  constructor
  · intro h
    exact ⟨fun i => by linarith [(h i).1], fun i => by linarith [(h i).2]⟩
  · rintro ⟨h1, h2⟩ i
    exact ⟨by linarith [h1 i], by linarith [h2 i]⟩

lemma volume_ccube (x : E d) (r : ℝ) :
    volume (ccube x r) = ENNReal.ofReal (2 * r) ^ d := by
  rw [ccube_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  have : ∀ i, x i + r - (x i - r) = 2 * r := fun i => by ring
  simp [this]

/-- The boundary of a cube is a null set. -/
lemma volume_ccube_diff_cube (x : E d) (r : ℝ) : volume (ccube x r \ cube x r) = 0 := by
  rw [measure_sdiff (cube_subset_ccube x r) (measurableSet_cube x r).nullMeasurableSet
    (by rw [volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    volume_ccube, volume_cube, tsub_self]

lemma ofReal_setIntegral_le_setLIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in s, f x ∂μ) ≤ ∫⁻ x in s, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : IntegrableOn f s μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

/-- Finite overlap, as a pointwise bound on the sum of indicator functions. -/
lemma tsum_indicator_le {ι : Type*} (Q : ι → Set (E d)) (N : ℕ) (y : E d)
    (hfin : {j | y ∈ Q j}.Finite) (hcard : {j | y ∈ Q j}.ncard ≤ N) :
    ∑' j, (Q j).indicator (1 : E d → ℝ≥0∞) y ≤ N := by
  have : ∀ j, (Q j).indicator (1 : E d → ℝ≥0∞) y = {j | y ∈ Q j}.indicator 1 j := fun j => by
    by_cases h : y ∈ Q j <;> simp [h]
  simp_rw [this]
  rw [← tsum_subtype, Pi.one_def, ENNReal.tsum_set_one, ← hfin.cast_ncard_eq]
  exact_mod_cast hcard

/-- **Weighted `L²` bound for the Hessian of a harmonic map by its symmetric gradient.** -/
theorem lintegral_dist_sq_hessSq_le [NeZero d] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Ω : Set (E d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ w : E d → E d, (∀ k, InnerProductSpace.HarmonicOnNhd (fun y => w y k) Ω) →
        ∫⁻ y in Ω, ENNReal.ofReal (infDist y Ωᶜ) ^ 2 * ENNReal.ofReal (hessSq w y) ≤
          C * ∫⁻ y in Ω, ENNReal.ofReal (symSq w y) := by
  obtain ⟨C₀, hC₀, hcube⟩ := hessSq_le_cube (d := d)
  obtain ⟨c, N, hc, hW⟩ := Rigidity.Whitney.whitney_covering (n := d) 4 (by norm_num)
  set K : ℝ := c ^ 2 * C₀ * 2 ^ d with hK
  refine ⟨ENNReal.ofReal K * N, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.natCast_ne_top N), ?_⟩
  intro Ω hΩ hne w hw
  obtain ⟨ι, hι, x, r, hr, hq, hQ, hfin, hdist, hdisj⟩ := hW Ω hΩ hne
  set f : E d → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (infDist y Ωᶜ) ^ 2 * ENNReal.ofReal (hessSq w y) with hf
  set g : E d → ℝ≥0∞ := fun y => ENNReal.ofReal (symSq w y) with hg
  have hQΩ : ∀ j, closure (cube (x j) (4 * r j)) ⊆ Ω := fun j z hz => by
    rw [hQ]; exact mem_iUnion.2 ⟨j, hz⟩
  -- Step 1: `Ω` is, up to a null set, the disjoint union of the cubes `q j`.
  have hsub : (⋃ j, cube (x j) (r j)) ⊆ Ω := iUnion_subset fun j =>
    (cube_mono _ (by linarith [hr j])).trans (subset_closure.trans (hQΩ j))
  have hnull : volume (Ω \ ⋃ j, cube (x j) (r j)) = 0 := by
    refine measure_mono_null (t := ⋃ j, ccube (x j) (r j) \ cube (x j) (r j)) ?_
      (measure_iUnion_null fun j => volume_ccube_diff_cube _ _)
    rintro z ⟨hzΩ, hz⟩
    rw [hq] at hzΩ
    obtain ⟨j, hj⟩ := mem_iUnion.1 hzΩ
    exact mem_iUnion.2 ⟨j, closure_cube_subset _ _ hj, fun h => hz (mem_iUnion.2 ⟨j, h⟩)⟩
  have hae : (⋃ j, cube (x j) (r j)) =ᵐ[volume] Ω :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hsub, measure_empty], hnull⟩
  have h1 : ∫⁻ y in Ω, f y = ∑' j, ∫⁻ y in cube (x j) (r j), f y := by
    rw [← setLIntegral_congr hae,
      lintegral_iUnion (fun j => measurableSet_cube _ _) (fun j k hjk => hdisj j k hjk)]
  -- Step 2: the estimate on one cube.
  have h2 : ∀ j, ∫⁻ y in cube (x j) (r j), f y ≤
      ENNReal.ofReal K * ∫⁻ y in cube (x j) (4 * r j), g y := by
    intro j
    have hrj := hr j
    have hharm : ∀ k, InnerProductSpace.HarmonicOnNhd (fun y => w y k)
        (ccube (x j) (4 * r j)) := fun k z hz =>
      hw k z (hQΩ j (ccube_subset_closure_cube _ (by positivity) hz))
    set I := ∫ z in cube (x j) (4 * r j), symSq w z with hI_def
    have hI : 0 ≤ I := setIntegral_nonneg (measurableSet_cube _ _) fun z _ => symSq_nonneg w z
    have hpt : ∀ y ∈ cube (x j) (r j), f y ≤ ENNReal.ofReal (c ^ 2 * C₀ * (r j ^ d)⁻¹ * I) := by
      intro y hy
      have hyQ : y ∈ cube (x j) (4 * r j) := cube_mono _ (by linarith) hy
      have hd := (hdist j y hyQ).2
      have hh := hcube w (x j) (r j) hrj hharm y hy
      have h0 : 0 ≤ infDist y Ωᶜ := infDist_nonneg
      simp only [hf]
      rw [← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc infDist y Ωᶜ ^ 2 * hessSq w y
          ≤ (c * r j) ^ 2 * (C₀ * (r j ^ (d + 2))⁻¹ * I) :=
            mul_le_mul (pow_le_pow_left₀ h0 hd 2) hh (hessSq_nonneg _ _) (by positivity)
        _ = c ^ 2 * C₀ * (r j ^ d)⁻¹ * I := by
            rw [pow_add]; field_simp
    calc ∫⁻ y in cube (x j) (r j), f y
        ≤ ∫⁻ _ in cube (x j) (r j), ENNReal.ofReal (c ^ 2 * C₀ * (r j ^ d)⁻¹ * I) :=
          setLIntegral_mono measurable_const hpt
      _ = ENNReal.ofReal K * ENNReal.ofReal I := by
          rw [setLIntegral_const, volume_cube, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hK, mul_pow]
          field_simp
      _ ≤ ENNReal.ofReal K * ∫⁻ y in cube (x j) (4 * r j), g y := by
          gcongr
          exact ofReal_setIntegral_le_setLIntegral fun z => symSq_nonneg w z
  -- Step 3: finite overlap of the cubes `Q j`.
  have h3 : Measure.sum (fun j => volume.restrict (cube (x j) (4 * r j))) ≤
      (N : ℝ≥0∞) • volume.restrict Ω := by
    rw [Measure.le_iff]
    intro s hs
    rw [Measure.sum_apply _ hs, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    have hj : ∀ j, volume.restrict (cube (x j) (4 * r j)) s =
        ∫⁻ y in s ∩ Ω, (cube (x j) (4 * r j)).indicator 1 y := fun j => by
      rw [lintegral_indicator_one (measurableSet_cube _ _),
        Measure.restrict_apply (measurableSet_cube _ _), Measure.restrict_apply hs]
      congr 1
      have := subset_closure.trans (hQΩ j)
      ext z
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, this h2⟩
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    simp_rw [hj]
    rw [← lintegral_tsum fun j =>
      (measurable_one.indicator (measurableSet_cube _ _)).aemeasurable]
    calc ∫⁻ y in s ∩ Ω, ∑' j, (cube (x j) (4 * r j)).indicator 1 y
        ≤ ∫⁻ _ in s ∩ Ω, (N : ℝ≥0∞) :=
          lintegral_mono fun y => tsum_indicator_le _ N y (hfin y).1 (hfin y).2
      _ = N * volume (s ∩ Ω) := setLIntegral_const _ _
  calc ∫⁻ y in Ω, f y = ∑' j, ∫⁻ y in cube (x j) (r j), f y := h1
    _ ≤ ∑' j, ENNReal.ofReal K * ∫⁻ y in cube (x j) (4 * r j), g y := tsum_le_tsum h2
    _ = ENNReal.ofReal K *
        ∫⁻ y, g y ∂(Measure.sum fun j => volume.restrict (cube (x j) (4 * r j))) := by
      rw [ENNReal.tsum_mul_left, lintegral_sum_measure]
    _ ≤ ENNReal.ofReal K * ∫⁻ y, g y ∂((N : ℝ≥0∞) • volume.restrict Ω) := by
      exact mul_le_mul_right (lintegral_mono' h3 le_rfl) _
    _ = ENNReal.ofReal K * N * ∫⁻ y in Ω, g y := by
      rw [lintegral_smul_measure, smul_eq_mul, mul_assoc]

end Rigidity.KornProof
