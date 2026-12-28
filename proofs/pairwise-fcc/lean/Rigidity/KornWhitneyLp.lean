/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.KornWhitney
import Rigidity.HarmonicLp

/-!
# Harmonic part of Korn's inequality for `1 ≤ p < ∞`

The `L^p` versions of `KornProof.hessSq_le_cube` and `KornProof.lintegral_dist_sq_hessSq_le`:
for `w` harmonic in an open set `Ω ≠ ℝⁿ`,
`∫_Ω dist(x, Ωᶜ)^p |D²w|^p ≤ C ∫_Ω |Ew|^p`, `C = C(n, p)`.

The only change with respect to `p = 2` is the sup bound for `|Ew|` on the middle cube, which now
comes from the `L^p` mean value inequality (`Harmonic.abs_rpow_le_of_harmonic`); the Hessian bound
from the sup bound (`hessSq_le_of_symSq_le`) and the Whitney summation are the same.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace Rigidity.KornProof

variable {d : ℕ}

/-- The constant in the `L^p` sup bound for the entries of `Ew`. -/
def symConstLp (d : ℕ) (p : ℝ) : ℝ :=
  (Mollifier.fbSup / Mollifier.bumpMass d) ^ p * 8 ^ ((d : ℝ) * (p - 1))

lemma symConstLp_nonneg [NeZero d] (p : ℝ) : 0 ≤ symConstLp d p := by
  have := Mollifier.fbSup_nonneg
  have := Mollifier.bumpMass_pos (n := d)
  unfold symConstLp; positivity

/-- The scaling of the constant in `Harmonic.abs_rpow_le_of_harmonic` on `cube x (4r)`. -/
lemma meanValueConst_eq [NeZero d] {r : ℝ} (hr : 0 < r) (p : ℝ) :
    (Mollifier.fbSup / ((4 * r / 4) ^ d * Mollifier.bumpMass d)) ^ p *
      (2 * (4 * r)) ^ ((d : ℝ) * (p - 1)) = symConstLp d p * (r ^ d)⁻¹ := by
  have hb := Mollifier.bumpMass_pos (n := d)
  have hf := Mollifier.fbSup_nonneg
  have hrd : 0 < r ^ d := pow_pos hr d
  rw [show 4 * r / 4 = r by ring, show 2 * (4 * r) = 8 * r by ring,
    show Mollifier.fbSup / (r ^ d * Mollifier.bumpMass d) =
      Mollifier.fbSup / Mollifier.bumpMass d * (r ^ d)⁻¹ by field_simp,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hr.le,
    Real.inv_rpow hrd.le, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, symConstLp]
  have e : r ^ ((d : ℝ) * (p - 1)) = r ^ ((d : ℕ) * p) * (r ^ (d : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hr.le, ← Real.rpow_add hr]; ring_nf
  rw [e]
  have : 0 < r ^ ((d : ℕ) * p) := Real.rpow_pos_of_pos hr _
  field_simp

/-- **`L^p` sup bound for `|Ew|²`** on `x + (-2r, 2r)ⁿ` by the integral of `|Ew|^p` on
`x + (-4r, 4r)ⁿ`. -/
lemma symSq_le_rpow_integral [NeZero d] {w : E d → E d} {x : E d} {r : ℝ} (hr : 0 < r)
    (hw : ∀ k, InnerProductSpace.HarmonicOnNhd (fun y => w y k) (ccube x (4 * r)))
    {p : ℝ} (hp : 1 ≤ p) {z : E d} (hz : z ∈ cube x (2 * r)) :
    symSq w z ≤ d ^ 2 *
      (symConstLp d p * (r ^ d)⁻¹ * ∫ y in cube x (4 * r), symSq w y ^ (p / 2)) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have hw' : ∀ k, InnerProductSpace.HarmonicOnNhd (fun y => w y k) (cube x (4 * r)) :=
    fun k => (hw k).mono (cube_subset_ccube _ _)
  have hint : ∀ f : E d → ℝ, ContinuousOn f (ccube x (4 * r)) → IntegrableOn f (cube x (4 * r)) :=
    fun f hf => (hf.integrableOn_compact (isCompact_ccube _ _)).mono_set (cube_subset_ccube _ _)
  set M := symConstLp d p * (r ^ d)⁻¹ * ∫ y in cube x (4 * r), symSq w y ^ (p / 2) with hM
  have hent : ∀ i j, symEnt w i j z ^ 2 ≤ M ^ (2 / p) := by
    intro i j
    have hz' : z ∈ cube x (4 * r / 2) := by
      have : 4 * r / 2 = 2 * r := by ring
      rwa [this]
    have hi : IntegrableOn (fun y => |symEnt w i j y| ^ p) (cube x (4 * r)) :=
      hint _ (((continuousOn_symEnt hw i j).abs).rpow_const fun _ _ => Or.inr hp0.le)
    have h1 := Harmonic.abs_rpow_le_of_harmonic (by positivity : 0 < 4 * r)
      (harmonicOnNhd_symEnt (isOpen_cube _ _) hw' i j) hp hi hz'
    rw [meanValueConst_eq hr] at h1
    have hpt : ∀ y, |symEnt w i j y| ^ p ≤ symSq w y ^ (p / 2) := by
      intro y
      rw [show |symEnt w i j y| ^ p = (symEnt w i j y ^ 2) ^ (p / 2) by
        rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num; ring_nf]
      exact Real.rpow_le_rpow (sq_nonneg _) (symEnt_sq_le_symSq w y i j) (by positivity)
    have h2 : ∫ y in cube x (4 * r), |symEnt w i j y| ^ p ≤
        ∫ y in cube x (4 * r), symSq w y ^ (p / 2) :=
      setIntegral_mono_on hi (hint _ ((continuousOn_symSq hw).rpow_const fun _ _ =>
        Or.inr (by positivity))) (measurableSet_cube _ _) fun y _ => hpt y
    have hK : 0 ≤ symConstLp d p * (r ^ d)⁻¹ := by
      have := symConstLp_nonneg (d := d) p; positivity
    have h3 : |symEnt w i j z| ^ p ≤ M := h1.trans (mul_le_mul_of_nonneg_left h2 hK)
    calc symEnt w i j z ^ 2 = (|symEnt w i j z| ^ p) ^ (2 / p) := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne', ← sq_abs]
          norm_cast
      _ ≤ M ^ (2 / p) := Real.rpow_le_rpow (by positivity) h3 (by positivity)
  rw [symSq_eq]
  calc ∑ i, ∑ j, symEnt w i j z ^ 2 ≤ ∑ _i : Fin d, ∑ _j : Fin d, M ^ (2 / p) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
    _ = _ := by simp; ring

/-- **Harmonic part of Korn, one cube, `1 ≤ p < ∞`.** -/
theorem hessSq_rpow_le_cube [NeZero d] {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : E d → E d) (x : E d) (r : ℝ), 0 < r →
      (∀ k, InnerProductSpace.HarmonicOnNhd (fun y => w y k) (ccube x (4 * r))) →
      ∀ y ∈ cube x r, hessSq w y ^ (p / 2) ≤
        C * (r ^ d)⁻¹ * (r ^ p)⁻¹ * ∫ z in cube x (4 * r), symSq w z ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  set c₀ : ℝ := 100 * d ^ 11 * Harmonic.hessConst d ^ 2 * d ^ 2 with hc₀
  have hc₀0 : 0 ≤ c₀ := by have := Harmonic.hessConst_nonneg d; positivity
  refine ⟨c₀ ^ (p / 2) * symConstLp d p, by have := symConstLp_nonneg (d := d) p; positivity, ?_⟩
  intro w x r hr hw y hy
  set S := ∫ z in cube x (4 * r), symSq w z ^ (p / 2) with hS
  have hS0 : 0 ≤ S := setIntegral_nonneg (measurableSet_cube _ _) fun z _ =>
    Real.rpow_nonneg (symSq_nonneg w z) _
  set M := symConstLp d p * (r ^ d)⁻¹ * S with hM
  have hM0 : 0 ≤ M := by have := symConstLp_nonneg (d := d) p; positivity
  have hB0 : 0 ≤ d ^ 2 * M ^ (2 / p) := by positivity
  have h1 := hessSq_le_of_symSq_le hr hw hB0 (fun z hz => symSq_le_rpow_integral hr hw hp hz) y hy
  have h2 : 100 * d ^ 11 * Harmonic.hessConst d ^ 2 * (r ^ 2)⁻¹ * (d ^ 2 * M ^ (2 / p)) =
      c₀ * (r ^ 2)⁻¹ * M ^ (2 / p) := by rw [hc₀]; ring
  rw [h2] at h1
  have hr2 : 0 ≤ (r ^ 2)⁻¹ := by positivity
  calc hessSq w y ^ (p / 2) ≤ (c₀ * (r ^ 2)⁻¹ * M ^ (2 / p)) ^ (p / 2) :=
        Real.rpow_le_rpow (hessSq_nonneg w y) h1 (by positivity)
    _ = c₀ ^ (p / 2) * ((r ^ 2)⁻¹) ^ (p / 2) * M := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hc₀0 hr2,
          ← Real.rpow_mul hM0, show 2 / p * (p / 2) = 1 by field_simp, Real.rpow_one]
    _ = c₀ ^ (p / 2) * symConstLp d p * (r ^ d)⁻¹ * (r ^ p)⁻¹ * S := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hr.le, hM]
        norm_num
        ring_nf

/-- **Weighted `L^p` bound for the Hessian of a harmonic map by its symmetric gradient.** -/
theorem lintegral_dist_rpow_hessSq_le [NeZero d] {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Ω : Set (E d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ w : E d → E d, (∀ k, InnerProductSpace.HarmonicOnNhd (fun y => w y k) Ω) →
        ∫⁻ y in Ω, ENNReal.ofReal (infDist y Ωᶜ) ^ p * ENNReal.ofReal (hessSq w y ^ (p / 2)) ≤
          C * ∫⁻ y in Ω, ENNReal.ofReal (symSq w y ^ (p / 2)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hC₀, hcube⟩ := hessSq_rpow_le_cube (d := d) hp
  obtain ⟨c, N, hc, hW⟩ := Rigidity.Whitney.whitney_covering (n := d) 4 (by norm_num)
  set K : ℝ := c ^ p * C₀ * 2 ^ d with hK
  refine ⟨ENNReal.ofReal K * N, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.natCast_ne_top N), ?_⟩
  intro Ω hΩ hne w hw
  obtain ⟨ι, hι, x, r, hr, hq, hQ, hfin, hdist, hdisj⟩ := hW Ω hΩ hne
  set f : E d → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (infDist y Ωᶜ) ^ p * ENNReal.ofReal (hessSq w y ^ (p / 2)) with hf
  set g : E d → ℝ≥0∞ := fun y => ENNReal.ofReal (symSq w y ^ (p / 2)) with hg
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
    set I := ∫ z in cube (x j) (4 * r j), symSq w z ^ (p / 2) with hI_def
    have hI : 0 ≤ I := setIntegral_nonneg (measurableSet_cube _ _) fun z _ =>
      Real.rpow_nonneg (symSq_nonneg w z) _
    have hpt : ∀ y ∈ cube (x j) (r j), f y ≤ ENNReal.ofReal (c ^ p * C₀ * (r j ^ d)⁻¹ * I) := by
      intro y hy
      have hyQ : y ∈ cube (x j) (4 * r j) := cube_mono _ (by linarith) hy
      have hd := (hdist j y hyQ).2
      have hh := hcube w (x j) (r j) hrj hharm y hy
      have h0 : 0 ≤ infDist y Ωᶜ := infDist_nonneg
      simp only [hf]
      rw [ENNReal.ofReal_rpow_of_nonneg h0 hp0.le, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hrp : 0 < r j ^ p := Real.rpow_pos_of_pos hrj p
      calc infDist y Ωᶜ ^ p * hessSq w y ^ (p / 2)
          ≤ (c * r j) ^ p * (C₀ * (r j ^ d)⁻¹ * (r j ^ p)⁻¹ * I) :=
            mul_le_mul (Real.rpow_le_rpow h0 hd hp0.le) hh
              (Real.rpow_nonneg (hessSq_nonneg _ _) _) (by positivity)
        _ = c ^ p * C₀ * (r j ^ d)⁻¹ * I := by
            rw [Real.mul_rpow (by linarith) hrj.le]; field_simp
    calc ∫⁻ y in cube (x j) (r j), f y
        ≤ ∫⁻ _ in cube (x j) (r j), ENNReal.ofReal (c ^ p * C₀ * (r j ^ d)⁻¹ * I) :=
          setLIntegral_mono measurable_const hpt
      _ = ENNReal.ofReal K * ENNReal.ofReal I := by
          rw [setLIntegral_const, volume_cube, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hK, mul_pow]
          field_simp
      _ ≤ ENNReal.ofReal K * ∫⁻ y in cube (x j) (4 * r j), g y := by
          gcongr
          exact ofReal_setIntegral_le_setLIntegral fun z =>
            Real.rpow_nonneg (symSq_nonneg w z) _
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
