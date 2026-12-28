-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Weyl
import Rigidity.HarmonicEstimates

/-!
# Calderón–Zygmund, step 2a: harmonic gradients

A vector field `F` (components `F i`, `i : Fin n`) that is weakly curl-free and weakly
divergence-free in an open set `U` has weakly harmonic components:
`∫ F_i Δφ = ∑_j ∫ F_i ∂_j(∂_jφ) = ∑_j ∫ F_j ∂_i∂_jφ = ∑_j ∫ F_j ∂_j(∂_iφ) = 0`.
By Weyl's lemma the components have smooth harmonic representatives, and on a cube the interior
gradient estimate `|DF_i(y)| ≤ C ρ^{-n-1} ∫_{Q(x₀,ρ)} |F_i|` holds for `y ∈ Q(x₀,ρ/2)`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian

noncomputable section

namespace Rigidity
namespace CZ

open Rigidity.Mollifier

variable {n : ℕ}

local notation "𝔼" => E n

/-- Partial derivative `∂ᵢ φ`. -/
abbrev pd (φ : 𝔼 → ℝ) (i : Fin n) (x : 𝔼) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- `F` is weakly curl-free in `U`: `∫_U F_i ∂_jφ = ∫_U F_j ∂_iφ` for all test functions. -/
def CurlFree (U : Set 𝔼) (F : Fin n → 𝔼 → ℝ) : Prop :=
  ∀ φ : 𝔼 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ i j, ∫ x in U, F i x * pd φ j x = ∫ x in U, F j x * pd φ i x

/-- `F` is weakly divergence-free in `U`: `∫_U ∑_i F_i ∂_iφ = 0` for all test functions. -/
def DivFree (U : Set 𝔼) (F : Fin n → 𝔼 → ℝ) : Prop :=
  ∀ φ : 𝔼 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ x in U, ∑ i, F i x * pd φ i x = 0

lemma pd_pd_comm {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ ∞ φ) (j k : Fin n) (x : 𝔼) :
    pd (pd φ j) k x = pd (pd φ k) j x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  have hs : IsSymmSndFDerivAt ℝ φ x :=
    (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single k 1) =
    fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x (EuclideanSpace.single j 1)
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_fun_const, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  rw [hs]

/-- **Curl-free and divergence-free fields have weakly harmonic components.** -/
theorem weaklyHarmonic_of_curlFree_divFree {U : Set 𝔼} (hU : IsOpen U) {F : Fin n → 𝔼 → ℝ}
    (hF : ∀ i, LocallyIntegrableOn (F i) U volume) (hc : CurlFree U F) (hd : DivFree U F)
    (i : Fin n) : Weyl.WeaklyHarmonic U (F i) := by
  intro φ hφ hcs ht
  have hφ1 : ∀ j, ContDiff ℝ ∞ (pd φ j) := fun j => contDiff_fderiv_apply hφ _
  have hc1 : ∀ j, HasCompactSupport (pd φ j) := fun j => hcs.fderiv_apply (𝕜 := ℝ) _
  have ht1 : ∀ j, tsupport (pd φ j) ⊆ U :=
    fun j => (tsupport_fderiv_apply_subset ℝ _).trans ht
  have hφ2 : ∀ j k, ContDiff ℝ ∞ (pd (pd φ j) k) :=
    fun j k => contDiff_fderiv_apply (hφ1 j) _
  have hc2 : ∀ j k, HasCompactSupport (pd (pd φ j) k) :=
    fun j k => (hc1 j).fderiv_apply (𝕜 := ℝ) _
  have ht2 : ∀ j k, tsupport (pd (pd φ j) k) ⊆ U :=
    fun j k => (tsupport_fderiv_apply_subset ℝ _).trans (ht1 j)
  have e1 : ∀ x, (Δ φ) x = ∑ j, pd (pd φ j) j x :=
    fun x => laplacian_eq_sum_fderiv (hφ.of_le (by simp)) x
  simp_rw [e1, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => Weyl.integrableOn_mul_testFunction (hF i) hU
    (hφ2 j j).continuous (hc2 j j) (ht2 j j)]
  have e2 : ∀ j, ∫ x in U, F i x * pd (pd φ j) j x = ∫ x in U, F j x * pd (pd φ i) j x := by
    intro j
    rw [hc (pd φ j) (hφ1 j) (hc1 j) (ht1 j) i j]
    simp_rw [pd_pd_comm hφ j i]
  simp_rw [e2]
  have := hd (pd φ i) (hφ1 i) (hc1 i) (ht1 i)
  rwa [integral_finsetSum _ fun j _ => Weyl.integrableOn_mul_testFunction (hF j) hU
    (hφ2 i j).continuous (hc2 i j) (ht2 i j)] at this

/-- Constant of the interior gradient estimate in `harmonic_rep_of_curlFree_divFree`. -/
def gradConst (n : ℕ) : ℝ := Harmonic.bumpBound1 n / bumpMass n * 4 ^ (n + 1)

lemma gradConst_nonneg (n : ℕ) [NeZero n] : 0 ≤ gradConst n := by
  have := Harmonic.bumpBound1_nonneg n
  have := bumpMass_pos (n := n)
  unfold gradConst
  positivity

/-- **Harmonic representative and gradient estimate.** A curl-free, divergence-free field on the
open cube `Q(x₀,ρ)` agrees a.e. with a smooth field `H` whose components are harmonic, and
`‖DH_i(y)‖ ≤ C ρ^{-n-1} ∫_{Q(x₀,ρ)} |F_i|` for `y ∈ Q(x₀,ρ/2)`. -/
theorem harmonic_rep_of_curlFree_divFree [NeZero n] {x₀ : 𝔼} {ρ : ℝ} (hρ : 0 < ρ)
    {F : Fin n → 𝔼 → ℝ} (hF : ∀ i, IntegrableOn (F i) (cube x₀ ρ))
    (hc : CurlFree (cube x₀ ρ) F) (hd : DivFree (cube x₀ ρ) F) :
    ∃ H : Fin n → 𝔼 → ℝ, (∀ i, H i =ᵐ[volume.restrict (cube x₀ ρ)] F i) ∧
      (∀ i, ContDiffOn ℝ ∞ (H i) (cube x₀ ρ)) ∧
      (∀ i, InnerProductSpace.HarmonicOnNhd (H i) (cube x₀ ρ)) ∧
      ∀ i, ∀ y ∈ cube x₀ (ρ / 2),
        ‖fderiv ℝ (H i) y‖ ≤ gradConst n * (ρ⁻¹) ^ (n + 1) * ∫ x in cube x₀ ρ, |F i x| := by
  have hU := isOpen_cube x₀ ρ
  have hloc : ∀ i, LocallyIntegrableOn (F i) (cube x₀ ρ) volume :=
    fun i => (hF i).locallyIntegrableOn
  have hrep : ∀ i, ∃ g : 𝔼 → ℝ, g =ᵐ[volume.restrict (cube x₀ ρ)] F i ∧
      ContDiffOn ℝ ∞ g (cube x₀ ρ) ∧ InnerProductSpace.HarmonicOnNhd g (cube x₀ ρ) :=
    fun i => Weyl.weyl_harmonic hU (hloc i)
      (weaklyHarmonic_of_curlFree_divFree hU hloc hc hd i)
  choose H hHF hHs hHh using hrep
  refine ⟨H, hHF, hHs, hHh, fun i y hy => ?_⟩
  have hint : IntegrableOn (H i) (cube x₀ ρ) := (hF i).congr_fun_ae (hHF i).symm
  have h := Harmonic.norm_fderiv_le_core hρ (hHh i) hint hy
  have e : ∫ x in cube x₀ ρ, ‖H i x‖ = ∫ x in cube x₀ ρ, |F i x| := by
    refine integral_congr_ae ?_
    filter_upwards [hHF i] with x hx
    rw [hx, Real.norm_eq_abs]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  unfold gradConst
  rw [inv_div, div_pow, inv_pow]
  ring

end CZ
end Rigidity
