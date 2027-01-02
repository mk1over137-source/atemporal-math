/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularGraph

@[expose] public section

/-!
# Uniform limits of the degree tests on the torus
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

open Filter Thermal.Weighted

/-- Boundary values uniformly approximable by analytic polynomials. -/
def Disk (f : Boundary n) : Prop :=
  ∃ p : ℕ → MvPolynomial (Fin n) ℂ, Tendsto (fun j => ev (p j)) atTop (𝓝 f)

theorem disk_poly (p : MvPolynomial (Fin n) ℂ) : Disk (ev p) :=
  ⟨fun _ => p, tendsto_const_nhds⟩

theorem Graph.disk {f g : Boundary n} (h : Graph f g) : Disk f := by
  obtain ⟨p, _, hp, _⟩ := h.seq
  exact ⟨p, hp⟩

theorem Disk.mul {f g : Boundary n} (hf : Disk f) (hg : Disk g) : Disk (f * g) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨fun j => p j * q j, ?_⟩
  simp_rw [map_mul]
  exact hp.mul hq

theorem Disk.smul {f : Boundary n} (a : ℂ) (hf : Disk f) : Disk (a • f) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨fun j => a • p j, ?_⟩
  simp_rw [map_smul]
  exact hp.const_smul a

/-- Real part of the unnormalised weighted pairing on boundary functions. -/
def dot (ν : Measure Circle) (γ : ℝ) (f g : Boundary n) : ℝ :=
  (∫ x, ((chordProduct x ^ (2 * γ) : ℝ) : ℂ) * conj (f x) * g x
    ∂Measure.pi (fun _ => ν)).re

theorem integral_cm {μ : Measure (Fin n → Circle)} [IsFiniteMeasure μ]
    {a : ℕ → Boundary n} {b : Boundary n} (h : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun j => ∫ x, a j x ∂μ) atTop (𝓝 (∫ x, b x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖b‖ + 1)
    (Eventually.of_forall fun j => (a j).continuous.aestronglyMeasurable) ?_
    (integrable_const _) (ae_of_all _ fun x => ?_)
  · filter_upwards [h.norm.eventually (gt_mem_nhds (lt_add_one ‖b‖))] with j hj
    exact ae_of_all _ fun x => ((a j).norm_coe_le_norm x).trans hj.le
  · exact (ContinuousMap.tendsto_iff_tendstoUniformly.mp h).tendsto_at x

variable (ν : Measure Circle) {γ : ℝ}

theorem dot_limit [IsFiniteMeasure ν] (hγ : 0 ≤ γ)
    {f g : ℕ → Boundary n} {a b : Boundary n}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun j => dot ν γ (f j) (g j)) atTop (𝓝 (dot ν γ a b)) := by
  let w : Boundary n := ⟨fun x => ((chordProduct x ^ (2 * γ) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_weight hγ)⟩
  exact (integral_cm (μ := Measure.pi (fun _ : Fin n => ν))
    ((hf.star.const_mul w).mul hg)).re

/-- Coordinate at a specified frequency. -/
def Z (i : Fin n) (k : ℕ) : Boundary n := ev (X i ^ (k+1))

/-- Continuous test functional corresponding to a finite family of shifts. -/
def trial (γ : ℝ) (f u : Boundary n) (v : Fin n → Boundary n) (k : ℕ) : ℝ :=
  γ * (2 * (∑ i, dot ν γ f (Z i k * u)) - dot ν γ u u) +
    (1 - γ) * ∑ i, (2 * dot ν γ f (Z i k * v i) - dot ν γ (v i) (v i))

theorem trial_limit [IsFiniteMeasure ν] (hγ : 0 ≤ γ)
    {f u : ℕ → Boundary n} {v : Fin n → ℕ → Boundary n} {a b : Boundary n}
    {c : Fin n → Boundary n} (hf : Tendsto f atTop (𝓝 a)) (hu : Tendsto u atTop (𝓝 b))
    (hv : ∀ i, Tendsto (v i) atTop (𝓝 (c i))) (k : ℕ) :
    Tendsto (fun j => trial ν γ (f j) (u j) (fun i => v i j) k) atTop
      (𝓝 (trial ν γ a b c k)) := by
  have h := tendsto_finsetSum Finset.univ
    (f := fun i j => dot ν γ (f j) (Z i k * u j)) (a := fun i => dot ν γ a (Z i k * b))
    (fun i _ => dot_limit ν hγ hf (hu.const_mul _))
  exact (((h.const_mul 2).sub (dot_limit ν hγ hu hu)).const_mul γ).add
    ((tendsto_finsetSum Finset.univ
      (f := fun i j => 2 * dot ν γ (f j) (Z i k * v i j) - dot ν γ (v i j) (v i j))
      (a := fun i => 2 * dot ν γ a (Z i k * c i) - dot ν γ (c i) (c i))
      (fun i _ => ((dot_limit ν hγ hf ((hv i).const_mul _)).const_mul 2).sub
        (dot_limit ν hγ (hv i) (hv i)))).const_mul _)

private theorem trial_ev (γ : ℝ) (p q : MvPolynomial (Fin n) ℂ)
    (r : Fin n → MvPolynomial (Fin n) ℂ) (k : ℕ) :
    trial ν γ (ev p) (ev q) (fun i => ev (r i)) k = test ν γ p q r k := by
  unfold trial Z
  simp_rw [← map_mul]
  rfl

/-- No representation of a backward shift on the closure is needed for
this inequality. Both families of test functions are arbitrary. -/
theorem Graph.bound [ν.IsHaarMeasure] (hγ : 0 < γ) (hg : γ ≤ 1)
    {f g : Boundary n} (h : Graph f g) {u : ℕ → Boundary n} {v : ℕ → Fin n → Boundary n}
    (hu : ∀ k, Disk (u k)) (hv : ∀ k i, Disk (v k i)) (d : ℕ) :
    ∑ k ∈ Finset.range d, trial ν γ f (u k) (v k) k ≤ dot ν γ f g := by
  obtain ⟨p, hp, hf, ht⟩ := h.seq
  unfold Disk at hu hv
  choose q hq using hu
  choose r hr using hv
  have hl := tendsto_finsetSum (Finset.range d)
    (f := fun k j => trial ν γ (ev (p j)) (ev (q k j)) (fun i => ev (r k i j)) k)
    (a := fun k => trial ν γ f (u k) (v k) k)
    (fun k _ => trial_limit ν hγ.le hf (hq k) (hr k) k)
  refine le_of_tendsto_of_tendsto hl (dot_limit ν hγ.le hf ht) (Eventually.of_forall fun j => ?_)
  simp_rw [trial_ev]
  exact test_bound ν hγ hg (p j) (hp j) d (fun k => q k j) (fun k i => r k i j)

end Thermal.Angle
