/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.Degree
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The degree identity on the completion

The forward maps extend by isometry. Their bounded adjoints agree with the
polynomial backward shifts on the dense domain. The unbounded angular
operators need no extension. For a sequence converging together with its
Euler derivatives, the squared shift losses converge in the sum by bounding
the tail with the energy of the difference from a fixed polynomial.
-/

open Filter Topology UniformSpace
open scoped InnerProductSpace

noncomputable section

namespace Thermal.ShiftSystem

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {γ : ℝ} (A : ShiftSystem ι E γ)

/-- Bounded adjoints of the completed coordinate multipliers. -/
def Bc (i : ι) : Module.End ℝ (Completion E) :=
  (ContinuousLinearMap.adjoint (A.M i).completion.toContinuousLinearMap).toLinearMap

theorem adj_completion (i : ι) (x y : Completion E) :
    ⟪A.Bc i x, y⟫_ℝ = ⟪x, (A.M i).completion y⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left _ y x

theorem Bc_coe (i : ι) (p : E) : A.Bc i p = ↑(A.B i p) := by
  apply ext_inner_right ℝ
  intro y
  rw [A.adj_completion]
  induction y using Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_const.inner (A.M i).completion.continuous)
      (continuous_const.inner continuous_id)
  | ih y =>
    rw [LinearIsometry.completion_apply_coe, Completion.inner_coe, Completion.inner_coe, A.adj]

theorem Bc_pow_coe (i : ι) (p : E) (k : ℕ) : (A.Bc i ^ k) p = ↑((A.B i ^ k) p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ' (A.B i), mul_apply_eq_comp, mul_apply_eq_comp, ih, A.Bc_coe]

private theorem Bc_pow_continuous (i : ι) (k : ℕ) :
    Continuous (A.Bc i ^ k : Module.End ℝ (Completion E)) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    rw [pow_succ']
    exact (ContinuousLinearMap.adjoint (A.M i).completion.toContinuousLinearMap).continuous.comp ih

/-- The contribution at positive frequency k+1. -/
def level (x : Completion E) (k : ℕ) : ℝ :=
  γ * ‖∑ i, (A.Bc i ^ (k + 1)) x‖ ^ 2 + (1 - γ) * ∑ i, ‖(A.Bc i ^ (k + 1)) x‖ ^ 2

theorem level_nonneg (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (x : Completion E) (k : ℕ) :
    0 ≤ A.level x k :=
  add_nonneg (mul_nonneg hγ (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hγ') (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem level_continuous (k : ℕ) :
    Continuous (fun x => A.level x k) := by
  unfold level
  refine (continuous_const.mul ?_).add (continuous_const.mul ?_)
  · exact (continuous_finsetSum _ fun i _ => A.Bc_pow_continuous i _).norm.pow 2
  · exact continuous_finsetSum _ fun i _ => (A.Bc_pow_continuous i _).norm.pow 2

/-- Total angular operator on the algebraic domain. -/
def euler : Module.End ℝ E := ∑ i, A.X i

private theorem level_coe (p : E) (k : ℕ) :
    A.level p k = γ * ‖∑ i, (A.B i ^ (k + 1)) p‖ ^ 2 +
      (1 - γ) * ∑ i, ‖(A.B i ^ (k + 1)) p‖ ^ 2 := by
  have h := map_sum (Completion.toComplₗᵢ (𝕜 := ℝ)) (fun i => (A.B i ^ (k + 1)) p) Finset.univ
  simp only [Completion.coe_toComplₗᵢ] at h
  simp only [level, A.Bc_pow_coe, ← h, Completion.norm_coe]

private theorem kill_after {q : E} {d : ℕ} (hd : ∀ i, (A.B i ^ (d + 1)) q = 0)
    {k : ℕ} (hk : d ≤ k) (i : ι) : (A.B i ^ (k + 1)) q = 0 := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ hk)
  change k + 1 = d + 1 + j at hj
  rw [hj, add_comm _ j, pow_add, mul_apply_eq_comp, hd, map_zero]

/-- Every symmetric polynomial gives a finite degree series in the completion. -/
theorem polynomial_hasSum {p : E} (hs : ∀ i j, A.S i j p = p) {d : ℕ}
    (hd : ∀ i, (A.B i ^ (d + 1)) p = 0) :
    HasSum (A.level p) ⟪p, A.euler p⟫_ℝ := by
  rw [euler, LinearMap.sum_apply, inner_sum, shift_identity A hs d hd]
  simp_rw [← A.level_coe]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  have hz := A.kill_after hd (Nat.le_of_not_lt (mt Finset.mem_range.mpr hk))
  simp [A.level_coe, hz]

/-- Above the degree of q the shifted terms of p and p−q coincide. -/
theorem remainder_le (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) {p q : E}
    (hp : ∀ i j, A.S i j p = p) (hq : ∀ i j, A.S i j q = q)
    {c d : ℕ} (hc : ∀ i, (A.B i ^ (c + 1)) p = 0)
    (hd : ∀ i, (A.B i ^ (d + 1)) q = 0) :
    ⟪p, A.euler p⟫_ℝ - ∑ k ∈ Finset.range d, A.level p k ≤
      ⟪p - q, A.euler (p - q)⟫_ℝ := by
  have hq' : ∀ i j, A.S i j (p - q) = p - q := by
    intro i j
    rw [map_sub, hp, hq]
  have hm : ∀ i, (A.B i ^ (max c d + 1)) (p - q) = 0 := by
    intro i
    rw [map_sub, A.kill_after hc (le_max_left _ _), A.kill_after hd (le_max_right _ _), sub_zero]
  have htail := (hasSum_nat_add_iff' d).mpr (A.polynomial_hasSum hp hc)
  have htail' := (hasSum_nat_add_iff' d).mpr (A.polynomial_hasSum hq' hm)
  have he : ∀ k : ℕ, A.level (p - q : E) (k + d) = A.level p (k + d) := by
    intro k
    simp only [A.level_coe, map_sub, A.kill_after hd (Nat.le_add_left d k), sub_zero]
  rw [htail.unique (htail'.congr_fun fun k => (he k).symm)]
  exact sub_le_self _ (Finset.sum_nonneg fun k _ => A.level_nonneg hγ hγ' _ k)

variable {p : ℕ → E} {x y : Completion E}

private theorem partial_limit (hp : Tendsto (fun j => (p j : Completion E)) atTop (𝓝 x))
    (s : Finset ℕ) : Tendsto (fun j => ∑ k ∈ s, A.level (p j) k) atTop
      (𝓝 (∑ k ∈ s, A.level x k)) :=
  tendsto_finsetSum s fun k _ => ((A.level_continuous k).tendsto x).comp hp

private theorem partial_le (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hs : ∀ j i l, A.S i l (p j) = p j)
    (hc : ∀ j, ∃ d, ∀ i, (A.B i ^ (d + 1)) (p j) = 0)
    (hp : Tendsto (fun j => (p j : Completion E)) atTop (𝓝 x))
    (he : Tendsto (fun j => (A.euler (p j) : Completion E)) atTop (𝓝 y))
    (s : Finset ℕ) : ∑ k ∈ s, A.level x k ≤ ⟪x, y⟫_ℝ := by
  apply le_of_tendsto_of_tendsto (A.partial_limit hp s) (hp.inner he)
  filter_upwards with j
  obtain ⟨d, hd⟩ := hc j
  have h := A.polynomial_hasSum (hs j) hd
  rw [Completion.inner_coe, ← h.tsum_eq]
  exact h.summable.sum_le_tsum s fun k _ => A.level_nonneg hγ hγ' _ _

private theorem complete_remainder (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hs : ∀ j i l, A.S i l (p j) = p j)
    (hc : ∀ j, ∃ d, ∀ i, (A.B i ^ (d + 1)) (p j) = 0)
    (hp : Tendsto (fun j => (p j : Completion E)) atTop (𝓝 x))
    (he : Tendsto (fun j => (A.euler (p j) : Completion E)) atTop (𝓝 y))
    (m : ℕ) {d : ℕ} (hd : ∀ i, (A.B i ^ (d + 1)) (p m) = 0) :
    ⟪x, y⟫_ℝ - ∑ k ∈ Finset.range d, A.level x k ≤
      ⟪x - (p m : Completion E), y - (A.euler (p m) : Completion E)⟫_ℝ := by
  apply le_of_tendsto_of_tendsto ((hp.inner he).sub (A.partial_limit hp (Finset.range d)))
    ((hp.sub_const _).inner (he.sub_const _))
  filter_upwards with j
  obtain ⟨c, hj⟩ := hc j
  rw [Completion.inner_coe, ← Completion.coe_sub, ← Completion.coe_sub,
    Completion.inner_coe, ← map_sub]
  exact A.remainder_le hγ hγ' (hs j) (hs m) hj hd

/-- The exact shift sum for vectors in the graph closure of the symmetric polynomials.
It suffices that the approximants and their Euler derivatives converge. No rate of
approximation, interchange of infinite sums or domain of unbounded shifts is assumed. -/
theorem degree_hasSum (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hs : ∀ j i l, A.S i l (p j) = p j)
    (hc : ∀ j, ∃ d, ∀ i, (A.B i ^ (d + 1)) (p j) = 0)
    (hp : Tendsto (fun j => (p j : Completion E)) atTop (𝓝 x))
    (he : Tendsto (fun j => (A.euler (p j) : Completion E)) atTop (𝓝 y)) :
    HasSum (A.level x) ⟪x, y⟫_ℝ := by
  have hn := A.level_nonneg hγ hγ' x
  have hu := A.partial_le hγ hγ' hs hc hp he
  have hsum := summable_of_sum_le hn hu
  have hle : ⟪x, y⟫_ℝ - ∑' k, A.level x k ≤ 0 := by
    have hh := ((hp.const_sub x).inner (𝕜 := ℝ) (he.const_sub y))
    rw [sub_self, sub_self, inner_zero_left] at hh
    apply ge_of_tendsto hh
    filter_upwards with m
    obtain ⟨d, hd⟩ := hc m
    have h := hsum.sum_le_tsum (Finset.range d) (fun i _ => hn i)
    exact (sub_le_sub_left h _).trans (A.complete_remainder hγ hγ' hs hc hp he m hd)
  rw [← le_antisymm (hsum.tsum_le_of_sum_le hu) (sub_nonpos.mp hle)]
  exact hsum.hasSum

end Thermal.ShiftSystem
