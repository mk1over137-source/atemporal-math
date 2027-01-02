/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateProductBound

@[expose] public section

/-!
# The extra density fits under the pool weight

Combine the supported lower bounds at distinct configurations. Then
integrate and replace the group integral by its proved lower bound.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {m : ℕ} {γ d D : ℝ} {ν : Measure Circle}
  {x : Fin (m + 1) → Circle}

theorem extra_below (i : Fin (m + 1)) (hm : 0 < m)
    (hb : ‖south d‖ < 1) (h : d ≤ D) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hz : x i ∈ window D) (hy : others i x ∈ groupBall m D) :
    extraDensity i γ D hb x ≤
      branchCoeff m γ * (poissonP (-south d) (x i) ^ γ *
        (m * poissonP (south d) (x i)) ^ (1 - γ)) *
        ensembleAt m γ hb (others i x) * crossProduct i (-south d) (south d) γ x := by
  have hd := south_width_pos hb
  have hw := windowSlice_le hm hd h hγ hg hz
  have hp := windowSlice_nonneg hd.le D γ (x i)
  have hq := groupSlice_nonneg γ hb D (others i x)
  have he := (branchCoeff_pos m γ).le
  have hl := mul_le_mul_of_nonneg_left hw he
  have h' := mul_le_mul hl (groupSlice_le γ hb D (others i x)) hq
    (mul_nonneg he (hp.trans hw))
  refine le_trans ?_ (mul_le_mul h' (window_product hγ hd h i hz hy) (crossFloor_pos m γ).le
    ((mul_nonneg (mul_nonneg he hp) hq).trans h'))
  unfold extraDensity extraCoeff
  exact le_of_eq (by ring)

variable [ν.IsHaarMeasure] (hν : ν.real Set.univ = 2 * π)
include hν

theorem extra_fits (i : Fin (m + 1)) (hm : 0 < m)
    (hb : ‖south d‖ < 1) (h : d ≤ D) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : Function.Injective x) (hp : 0 < extraDensity i γ D hb x) :
    (∀ k, x ∉ capEvent k) ∧ extraDensity i γ D hb x ≤
      weight ν γ (pool m (-south d) (south d)) (pool m (-south d) (south d)) x := by
  obtain ⟨hz, hy⟩ := extra_support i hb hp
  have ha : ‖-south d‖ < 1 := by rwa [norm_neg]
  exact ⟨window_excludes i hz hy,
    (extra_below i hm hb h hγ hg hz hy).trans (weight_other hν ha hb i hγ hg hx)⟩

theorem extra_available (i : Fin (m + 1)) (hm : 0 < m)
    (hb : ‖south d‖ < 1) (h : d ≤ D) (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    aboveCore ν m γ (a := -south d) (by rwa [norm_neg])
      (∫ y, extraDensity i γ D hb y ∂Measure.pi (fun _ => ν)) := by
  refine aboveCore_of_extra hν _ hγ hg (extra_integral i hγ ((south_width_pos hb).trans_le h) hb).1 ?_ le_rfl
  intro y hy hp
  rw [neg_neg]
  exact extra_fits hν i hm hb h hγ hg hy hp

theorem aboveCore_of_window (hm : 0 < m) (hb : ‖south d‖ < 1)
    (h : groupRadius m * d ≤ 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    aboveCore ν m γ (a := -south d) (by rwa [norm_neg])
      (extraCoeff m γ * ((∫ z, windowSlice d (groupRadius m * d) γ z ∂ν) * (13 / 16))) := by
  have hd := south_width_pos hb
  have hD := mul_pos (groupRadius_pos hm) hd
  have hl : d ≤ groupRadius m * d :=
    le_mul_of_one_le_left hd.le (by linarith [groupRadius_large hm])
  refine (extra_available hν 0 hm hb hl hγ hg).mono ?_
  rw [(extra_integral (ν := ν) 0 hγ hD hb).2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (groupSlice_mass hν hm hγ hb h)
    (integral_nonneg (windowSlice_nonneg hd.le _ _))) (extraCoeff_pos m γ).le

end Thermal.Stability.Rate
