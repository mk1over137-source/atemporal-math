/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.HarmonicSmooth
import Rigidity.BabyKorn

/-!
# Derivatives of harmonic functions

Partial derivatives `pd i f = ∂ᵢ f` (from `BabyKorn`), the formula `Δ(h²) = 2hΔh + 2|∇h|²`, and the
fact that partial derivatives of a harmonic function are harmonic.

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

noncomputable section

namespace Rigidity
namespace Harmonic

open Rigidity.Mollifier Rigidity.BabyKorn

variable {n : ℕ}

lemma contDiffAt_pd {h : E n → ℝ} {x : E n} {k : WithTop ℕ∞} {m : WithTop ℕ∞}
    (hh : ContDiffAt ℝ k h x) (hk : m + 1 ≤ k) (i : Fin n) : ContDiffAt ℝ m (pd i h) x :=
  (hh.fderiv_right hk).clm_apply contDiffAt_const

lemma differentiableAt_pd {h : E n → ℝ} {x : E n} (hh : ContDiffAt ℝ 2 h x) (i : Fin n) :
    DifferentiableAt ℝ (pd i h) x :=
  (contDiffAt_pd (m := 1) hh (by norm_num) i).differentiableAt (by simp)

lemma pd_pd {h : E n → ℝ} {x : E n} (hh : ContDiffAt ℝ 2 h x) (i j : Fin n) :
    pd i (pd j h) x =
      fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  unfold pd
  have : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [fderiv_clm_apply this (differentiableAt_const _)]
  simp

lemma pd_comm {h : E n → ℝ} {x : E n} (hh : ContDiffAt ℝ 2 h x) (i j : Fin n) :
    pd i (pd j h) x = pd j (pd i h) x := by
  rw [pd_pd hh, pd_pd hh]
  have hs : IsSymmSndFDerivAt ℝ h x := hh.isSymmSndFDerivAt (by simp)
  rw [hs]

lemma laplacian_eq_sum_pd {h : E n → ℝ} {x : E n} (hh : ContDiffAt ℝ 2 h x) :
    Laplacian.laplacian h x = ∑ k, pd k (pd k h) x := by
  rw [laplacian_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pd_pd hh]
  simp [eb]

lemma laplacian_sq {h : E n → ℝ} {x : E n} (hh : ContDiffAt ℝ 2 h x) :
    Laplacian.laplacian (fun y => h y ^ 2) x =
      2 * h x * Laplacian.laplacian h x + 2 * ∑ k, (pd k h x) ^ 2 := by
  have hg : ContDiffAt ℝ 2 (fun y => h y ^ 2) x := hh.pow 2
  rw [laplacian_eq_sum_pd hg, laplacian_eq_sum_pd hh, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : pd k (fun y => h y ^ 2) =ᶠ[𝓝 x] fun y => 2 * h y * pd k h y := by
    filter_upwards [hh.eventually (by simp)] with y hy
    have hd : DifferentiableAt ℝ h y := hy.differentiableAt (by simp)
    unfold pd
    rw [fderiv_fun_pow _ hd]
    simp
  have hd0 : DifferentiableAt ℝ h x := hh.differentiableAt (by simp)
  have hp := differentiableAt_pd hh k
  have h2 : pd k (pd k (fun y => h y ^ 2)) x =
      2 * pd k h x * pd k h x + 2 * h x * pd k (pd k h) x := by
    have e : pd k (pd k (fun y => h y ^ 2)) x =
        fderiv ℝ (pd k (fun y => h y ^ 2)) x (EuclideanSpace.single k 1) := rfl
    rw [e, h1.fderiv_eq (𝕜 := ℝ)]
    have := ((hd0.hasFDerivAt.const_mul 2).fun_mul hp.hasFDerivAt).fderiv
    rw [this]
    simp [pd]
    ring
  rw [h2]; ring

/-- Partial derivatives of harmonic functions are harmonic. -/
theorem harmonicOnNhd_pd {f : E n → ℝ} {U : Set (E n)} (hU : IsOpen U)
    (hf : InnerProductSpace.HarmonicOnNhd f U) (v : Fin n) :
    InnerProductSpace.HarmonicOnNhd (pd v f) U := by
  have hsm := contDiffOn_of_harmonic hU hf
  have hcd : ∀ y ∈ U, ContDiffAt ℝ ∞ f y := fun y hy => (hsm y hy).contDiffAt (hU.mem_nhds hy)
  have hcd2 : ∀ y ∈ U, ContDiffAt ℝ 2 f y := fun y hy => (hcd y hy).of_le (by simp)
  have key : ∀ y ∈ U, Laplacian.laplacian (pd v f) y = 0 := by
    intro y hy
    have hcdv : ContDiffAt ℝ 2 (pd v f) y :=
      contDiffAt_pd (k := ∞) (hcd y hy) (by simp) v
    rw [laplacian_eq_sum_pd hcdv]
    have hk : ∀ k, pd k (pd k (pd v f)) y = pd v (pd k (pd k f)) y := by
      intro k
      have e1 : pd k (pd v f) =ᶠ[𝓝 y] pd v (pd k f) := by
        filter_upwards [hU.mem_nhds hy] with z hz using pd_comm (hcd2 z hz) k v
      have e : pd k (pd k (pd v f)) y =
          fderiv ℝ (pd k (pd v f)) y (EuclideanSpace.single k 1) := rfl
      rw [e, e1.fderiv_eq (𝕜 := ℝ)]
      exact pd_comm (contDiffAt_pd (k := ∞) (hcd y hy) (by simp) k) k v
    simp_rw [hk]
    have hd : ∀ k ∈ Finset.univ, DifferentiableAt ℝ (pd k (pd k f)) y := fun k _ =>
      differentiableAt_pd (contDiffAt_pd (k := ∞) (hcd y hy) (by simp) k) k
    have hsum : pd v (fun z => ∑ k, pd k (pd k f) z) y = ∑ k, pd v (pd k (pd k f)) y := by
      change fderiv ℝ (fun z => ∑ k, pd k (pd k f) z) y (EuclideanSpace.single v 1) = _
      rw [fderiv_fun_sum hd]
      simp
      rfl
    rw [← hsum]
    have hz : (fun z => ∑ k, pd k (pd k f) z) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hy] with z hz
      rw [← laplacian_eq_sum_pd (hcd2 z hz)]
      exact (hf z hz).2.eq_of_nhds
    have e : pd v (fun z => ∑ k, pd k (pd k f) z) y =
        fderiv ℝ (fun z => ∑ k, pd k (pd k f) z) y (EuclideanSpace.single v 1) := rfl
    rw [e, hz.fderiv_eq (𝕜 := ℝ)]
    simp
  intro y hy
  refine ⟨contDiffAt_pd (k := ∞) (m := 2) (hcd y hy) (by simp) v, ?_⟩
  filter_upwards [hU.mem_nhds hy] with z hz using key z hz

end Harmonic
end Rigidity
