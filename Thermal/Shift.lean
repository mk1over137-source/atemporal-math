/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex. The operator model is motivated by Lapointe and Vinet,
arXiv:q-alg/9509003 §3.1.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A shift decomposition for symmetric vectors

The intended domain is the space of analytic polynomials with the real part of
the circular ensemble inner product. No completeness or boundedness of the
degree operators is required. This file treats the algebraic operator argument,
not the construction of that model.
-/

open scoped InnerProductSpace Topology
open Filter

namespace Thermal

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Forward isometries, their backward shifts, angular operators, and coordinate swaps.
In the commutation relation we include the diagonal term in the sum over swaps.
For actual transpositions this term acts by the identity. -/
structure ShiftSystem (ι E : Type*) [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ : ℝ) where
  /-- The forward shift, modeled on multiplication by a coordinate. -/
  M : ι → E →ₗᵢ[ℝ] E
  /-- The backward shift, modeled on the adjoint of coordinate multiplication. -/
  B : ι → Module.End ℝ E
  /-- The angular operator for each coordinate. -/
  X : ι → Module.End ℝ E
  /-- The action of swapping two coordinates. -/
  S : ι → ι → Module.End ℝ E
  adj (i : ι) (x y : E) : ⟪x, M i y⟫_ℝ = ⟪B i x, y⟫_ℝ
  symmX (i : ι) : (X i).IsSymmetric
  inRange (i : ι) (x : E) : ∃ y, X i x = M i y
  comm (i : ι) (x : E) :
    X i (M i x) = M i (X i x + ((1 - γ) • x + γ • ∑ j, S i j x))
  symmS (i j : ι) : (S i j).IsSymmetric
  swap (i j : ι) (x : E) : S i j (M j x) = M i (S i j x)

namespace ShiftSystem

variable {γ : ℝ} (A : ShiftSystem ι E γ)

/-- Symmetry and divisibility of the range remove the component in the
kernel of the backward shift. -/
theorem project (i : ι) (x : E) : A.X i (A.M i (A.B i x)) = A.X i x := by
  apply ext_inner_left ℝ
  intro v
  rw [← A.symmX i v, ← A.symmX i v]
  obtain ⟨y, hy⟩ := A.inRange i v
  rw [hy, (A.M i).inner_map_map, real_inner_comm x, A.adj, real_inner_comm y]

/-- Conjugating the forward intertwining relation gives covariance of all
powers of the backward shift on a symmetric vector. -/
theorem swap_power {g : E} (hg : ∀ i j, A.S i j g = g) (i j : ι) (k : ℕ) :
    A.S i j ((A.B i ^ k) g) = (A.B j ^ k) g := by
  induction k with
  | zero => simpa using hg i j
  | succ k ih =>
    rw [pow_succ', pow_succ' (A.B j), mul_apply_eq_comp, mul_apply_eq_comp]
    apply ext_inner_right ℝ
    intro v
    rw [A.symmS, ← A.adj, ← A.adj, ← A.swap, ← A.symmS, ih]

/-- The quadratic form at step zero equals the form on the shifted
vector plus the two contributions of the commutator. -/
theorem step (i : ι) (x : E) :
    ⟪x, A.X i x⟫_ℝ =
      ⟪A.B i x, A.X i (A.B i x)⟫_ℝ +
        ((1 - γ) * ‖A.B i x‖ ^ 2 + γ * ⟪A.B i x, ∑ j, A.S i j (A.B i x)⟫_ℝ) := by
  rw [← A.project i x, A.comm, A.adj, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- Sum one step over the coordinate index while keeping the degree of
iteration fixed. -/
theorem step_sum {g : E} (hg : ∀ i j, A.S i j g = g) (k : ℕ) :
    (∑ i, ⟪(A.B i ^ k) g, A.X i ((A.B i ^ k) g)⟫_ℝ) =
      (∑ i, ⟪(A.B i ^ (k + 1)) g, A.X i ((A.B i ^ (k + 1)) g)⟫_ℝ) +
        (γ * ‖∑ i, (A.B i ^ (k + 1)) g‖ ^ 2 +
          (1 - γ) * ∑ i, ‖(A.B i ^ (k + 1)) g‖ ^ 2) := by
  have h (i : ι) := A.step i ((A.B i ^ k) g)
  have hp (i : ι) : A.B i ((A.B i ^ k) g) = (A.B i ^ (k + 1)) g := by
    rw [pow_succ', mul_apply_eq_comp]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  simp_rw [hp, A.swap_power hg] at hs
  rw [hs, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← sum_inner, real_inner_self_eq_norm_sq, add_comm ((1 - γ) * _)]

/-- The adjoint of an isometry contracts norms on the polynomial domain. -/
theorem norm_backward_le (i : ι) (x : E) : ‖A.B i x‖ ≤ ‖x‖ := by
  rcases (norm_nonneg (A.B i x)).eq_or_lt with he | h
  · exact he ▸ norm_nonneg x
  apply le_of_mul_le_mul_right _ h
  rw [← sq, ← real_inner_self_eq_norm_sq, ← A.adj, ← (A.M i).norm_map (A.B i x)]
  exact (le_abs_self _).trans (norm_inner_le_norm (𝕜 := ℝ) x (A.M i (A.B i x)))

/-- The contraction bound is independent of the order of the shift. -/
theorem norm_power_le (i : ι) (x : E) (k : ℕ) : ‖(A.B i ^ k) x‖ ≤ ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (A.norm_backward_le i _).trans ih

/-- The commutator costs at most one fixed constant per shift. This uses
covariance on the orbit of the vector, without an operator norm bound on X. -/
theorem norm_next_le {g : E} (hg : ∀ i j, A.S i j g = g) (i : ι) (k : ℕ) :
    ‖A.X i ((A.B i ^ (k + 1)) g)‖ ≤ ‖A.X i ((A.B i ^ k) g)‖ +
      (‖1 - γ‖ * ‖g‖ + ‖γ‖ * ∑ _j : ι, ‖g‖) := by
  let u (j : ι) := (A.B j ^ (k + 1)) g
  let c := (1 - γ) • u i + γ • ∑ j, u j
  have hstep : A.X i ((A.B i ^ k) g) = A.M i (A.X i (u i) + c) := by
    rw [← A.project i, A.comm, ← mul_apply_eq_comp (A.B i) (A.B i ^ k),
      ← pow_succ']
    simp_rw [A.swap_power hg]
    rfl
  have hc : ‖c‖ ≤ ‖1 - γ‖ * ‖g‖ + ‖γ‖ * ∑ _j : ι, ‖g‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    refine add_le_add (mul_le_mul_of_nonneg_left (A.norm_power_le i g _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left ((norm_sum_le _ u).trans ?_) (norm_nonneg _))
    exact Finset.sum_le_sum fun j _ => A.norm_power_le j g _
  rw [hstep, (A.M i).norm_map]
  have h := norm_sub_le (A.X i (u i) + c) c
  rw [add_sub_cancel_right] at h
  exact h.trans (add_le_add_right hc _)

/-- At most linear growth of the degree operator along the orbit. -/
theorem norm_orbit_le {g : E} (hg : ∀ i j, A.S i j g = g) (i : ι) (d : ℕ) :
    ‖A.X i ((A.B i ^ d) g)‖ ≤ ‖A.X i g‖ +
      d * (‖1 - γ‖ * ‖g‖ + ‖γ‖ * ∑ _j : ι, ‖g‖) := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine (A.norm_next_le hg i d).trans ((add_le_add_left ih _).trans ?_)
    rw [Nat.cast_succ, add_mul, one_mul, add_assoc]

/-- Approximation by vectors of degree below d at rate o(1/d) kills
the remainder even if the angular operators are unbounded. -/
theorem tail_zero {g : E} (hg : ∀ i j, A.S i j g = g) {p : ℕ → E}
    (hgp : Tendsto (fun d : ℕ => ((d : ℝ) + 1) * ‖g - p d‖) atTop (𝓝 0))
    (hp : ∀ d i, (A.B i ^ d) (p d) = 0) (i : ι) :
    Tendsto (fun d : ℕ => ⟪(A.B i ^ d) g, A.X i ((A.B i ^ d) g)⟫_ℝ)
      atTop (𝓝 0) := by
  let c := ‖1 - γ‖ * ‖g‖ + ‖γ‖ * ∑ _j : ι, ‖g‖
  have hc : 0 ≤ c := add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hlim := hgp.mul_const (‖A.X i g‖ + c)
  rw [zero_mul] at hlim
  refine squeeze_zero_norm (fun d => ?_) hlim
  have hsmall := A.norm_power_le i (g - p d) d
  rw [map_sub, hp d i, sub_zero] at hsmall
  have hbig : ‖A.X i g‖ + d * c ≤ (d + 1 : ℝ) * (‖A.X i g‖ + c) := by
    calc
      _ ≤ (‖A.X i g‖ + d * c) + (d * ‖A.X i g‖ + c) :=
        le_add_of_nonneg_right (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hc)
      _ = _ := by ring
  rw [mul_comm ((d : ℝ) + 1), mul_assoc]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul hsmall ((A.norm_orbit_le hg i d).trans hbig) (norm_nonneg _) (norm_nonneg _))

end ShiftSystem

variable {γ : ℝ} (A : ShiftSystem ι E γ)

/-- The degree identity with an explicit remainder. It applies at every
truncation order, independently of the sign of either coefficient. -/
theorem shift_identity_with_tail {g : E} (hg : ∀ i j, A.S i j g = g) (d : ℕ) :
    (∑ i, ⟪g, A.X i g⟫_ℝ) =
      (∑ i, ⟪(A.B i ^ d) g, A.X i ((A.B i ^ d) g)⟫_ℝ) +
        ∑ k ∈ Finset.range d, (γ * ‖∑ i, (A.B i ^ (k + 1)) g‖ ^ 2 +
          (1 - γ) * ∑ i, ‖(A.B i ^ (k + 1)) g‖ ^ 2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih, A.step_sum hg d, Finset.sum_range_succ, add_assoc, add_comm
      (γ * ‖∑ i, (A.B i ^ (d + 1)) g‖ ^ 2 + _)]

/-- If each backward shift annihilates the vector after at most d + 1
steps, the degree is a finite sum of squared norms. This is the
polynomial version of (2) for the abstract operator system. -/
theorem shift_identity {g : E} (hg : ∀ i j, A.S i j g = g) (d : ℕ)
    (hd : ∀ i, (A.B i ^ (d + 1)) g = 0) :
    (∑ i, ⟪g, A.X i g⟫_ℝ) =
      ∑ k ∈ Finset.range d, (γ * ‖∑ i, (A.B i ^ (k + 1)) g‖ ^ 2 +
        (1 - γ) * ∑ i, ‖(A.B i ^ (k + 1)) g‖ ^ 2) := by
  rw [shift_identity_with_tail A hg (d + 1), Finset.sum_range_succ]
  simp [hd]

/-- The series form of (2) for analytic vectors: approximants of degree
below d must converge faster than 1/d. -/
theorem shift_hasSum {g : E} (hg : ∀ i j, A.S i j g = g) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    {p : ℕ → E} (hgp : Tendsto (fun d : ℕ => ((d : ℝ) + 1) * ‖g - p d‖) atTop (𝓝 0))
    (hp : ∀ d i, (A.B i ^ d) (p d) = 0) :
    HasSum (fun k : ℕ => γ * ‖∑ i, (A.B i ^ (k + 1)) g‖ ^ 2 +
      (1 - γ) * ∑ i, ‖(A.B i ^ (k + 1)) g‖ ^ 2) (∑ i, ⟪g, A.X i g⟫_ℝ) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg _ _).mpr
  · have h := tendsto_finsetSum (a := fun _ : ι => (0 : ℝ)) Finset.univ
      (fun i _ => A.tail_zero hg hgp hp i)
    rw [Finset.sum_const_zero] at h
    have h' := h.const_sub (∑ i, ⟪g, A.X i g⟫_ℝ)
    rw [sub_zero] at h'
    apply h'.congr'
    filter_upwards with d
    rw [shift_identity_with_tail A hg d, add_sub_cancel_left]
  · intro k
    exact add_nonneg (mul_nonneg hγ (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hγ') (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Thermal
