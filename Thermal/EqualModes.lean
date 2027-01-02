/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualRecurrence
public import Thermal.EqualFields

@[expose] public section

/-!
# The finite list of poles in the open disk
-/

open MeasureTheory MvPolynomial Filter
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Mobius

variable {n : ℕ}

open Poisson

private theorem unscale (t : ℕ → ℂ) (s : ℝ) {b : Fin n → ℂ}
    (he : ∀ k, radialMode t s k = ∑ i, (b i)^(k+1)) (k : ℕ) :
    t k = (∑ i, (b i / (Real.exp (-s) : ℂ)) ^ (k+1)) / ((k:ℂ)+1) := by
  have h := he k
  rw [radialMode, scale_exp, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_pow] at h
  have he' : (Real.exp (-s) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (-s)).ne'
  have hk : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  simp_rw [div_pow, ← Finset.sum_div]
  field_simp
  linear_combination h

private theorem summable_of_modes {t : ℕ → ℂ}
    (ht : Summable fun k : ℕ => ((k : ℝ)+1) * ‖t k‖ ^ 2)
    {a : Fin n → ℂ} (he : ∀ k, t k = (∑ i, a i ^ (k+1)) / ((k:ℂ)+1)) :
    Summable (fun k : ℕ => ‖∑ i, (a i)^(k+1)‖ ^ 2 / ((k:ℝ) + 1)) := by
  refine ht.congr fun k => ?_
  have hd : ‖(k:ℂ) + 1‖ = (k:ℝ)+1 := by
    simpa using Complex.norm_real (((k:ℝ)+1)) |>.trans
      (Real.norm_of_nonneg (by positivity))
  rw [he, norm_div, hd]
  field_simp

/-- Remove the damping at any one positive time. The finite initial cost
excludes roots on the boundary and outside the disk. -/
theorem modes_of_zero (ν : Measure Circle) [ν.IsHaarMeasure] {γ : ℝ} {t : ℕ → ℂ}
    (hγ : 0 < γ) (hg : γ ≤ 1) (hn : 0 < n)
    (ht : Summable fun k : ℕ => ((k : ℝ)+1) * ‖t k‖ ^ 2)
    (hp : ∀ z, 0 < p n t 1 z) (hr : ZeroRate ν n γ t) :
    ∃ a : Fin n → ℂ, (∀ i, ‖a i‖ < 1) ∧ (γ < 1 → ∀ i j, a i = a j) ∧
      ∀ k, t k = (∑ i, a i ^ (k+1)) / ((k:ℂ)+1) := by
  obtain ⟨b, he, hb⟩ := Angle.saturated_modes ν hγ hg hn ht one_pos hp hr
  have hm := unscale t 1 hb
  exact ⟨_, Angle.power_disk (summable_of_modes ht hm),
    fun h i j => by rw [he h i j], hm⟩

end Thermal.Mobius
