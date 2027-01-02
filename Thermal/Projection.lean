/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compression of the adjoint shifts

All Hilbert spaces can be viewed as real ones. In the application the scalar-plane
isometry sends a complex number to its conjugate times the unit vector G.
The embeddings of the one-coordinate spaces need only intertwine forward shifts.
-/

open scoped InnerProductSpace

namespace Thermal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- An invariant isometric copy identifies the compressed powers of the adjoint. -/
theorem compress_powers (J : F →ₗᵢ[ℝ] E) (M B : Module.End ℝ E) (U T : Module.End ℝ F)
    (hadj : ∀ x y, ⟪B x, y⟫_ℝ = ⟪x, M y⟫_ℝ)
    (hadj' : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, U y⟫_ℝ)
    (hint : ∀ x, M (J x) = J (U x)) (b : F) (k : ℕ) (v : F) :
    ⟪(B ^ k) (J b), J v⟫_ℝ = ⟪(T ^ k) b, v⟫_ℝ := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      hadj, hint, ih, hadj']

/-- Pythagoras using only the value of the inner product in the projected direction. -/
theorem projected_square (J : F →ₗᵢ[ℝ] E) (x : E) (y : F)
    (hxy : ⟪x, J y⟫_ℝ = ⟪y, y⟫_ℝ) :
    ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖x - J y‖ ^ 2 := by
  rw [norm_sub_sq_real, hxy, J.norm_map, real_inner_self_eq_norm_sq]
  ring

variable {n : ℕ}

/-- Each mode splits into the two observable squared norms and two exact squared errors. -/
theorem split_mode (J : Fin n → F →ₗᵢ[ℝ] E) (K : ℂ →ₗᵢ[ℝ] E)
    (u : Fin n → E) (y : F) (q : ℂ) (γ : ℝ)
    (hi : ∀ i, ⟪u i, J i y⟫_ℝ = ⟪y, y⟫_ℝ)
    (hq : ⟪∑ i, u i, K q⟫_ℝ = ⟪q, q⟫_ℝ) :
    γ * ‖∑ i, u i‖ ^ 2 + (1 - γ) * ∑ i, ‖u i‖ ^ 2 =
      (γ * ‖q‖ ^ 2 + (1 - γ) * n * ‖y‖ ^ 2) +
      (γ * ‖∑ i, u i - K q‖ ^ 2 + (1 - γ) * ∑ i, ‖u i - J i y‖ ^ 2) := by
  have hs : ∑ i, ‖u i‖ ^ 2 = ∑ i, (‖y‖ ^ 2 + ‖u i - J i y‖ ^ 2) :=
    Finset.sum_congr rfl fun i _ => projected_square (J i) (u i) y (hi i)
  rw [hs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, projected_square K _ q hq]
  ring

/-- Counting the tails in (3). Shift k+1 counts all coefficients of degree > k. -/
theorem hardy_tails {a : ℕ → ℝ} (hn : ∀ j, 0 ≤ a j)
    (ha : Summable fun j : ℕ => (j : ℝ) * a j) :
    HasSum (fun k => ∑' j, if k < j then a j else 0) (∑' j : ℕ, (j : ℝ) * a j) := by
  let f (j k : ℕ) := if k < j then a j else 0
  have hf (j : ℕ) (k : ℕ) (h : k ∉ Finset.range j) : f j k = 0 :=
    ite_eq_right (mt Finset.mem_range.mpr h)
  have hs (j : ℕ) : ∑' k, f j k = (j : ℝ) * a j := by
    rw [tsum_eq_sum (hf j)]
    refine (Finset.sum_congr rfl (g := fun _ => a j) ?_).trans ?_
    · exact fun k hk => ite_eq_left (Finset.mem_range.mp hk)
    · simp
  have hp : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg _).mpr
    · refine ⟨fun j => summable_of_ne_finset_zero (hf j), ?_⟩
      exact ha.congr fun j => (hs j).symm
    · intro p
      change 0 ≤ f p.1 p.2
      unfold f
      split
      · exact hn p.1
      · exact le_rfl
  have he := hp.prod_symm.prod.hasSum
  change HasSum (fun k => ∑' j, f j k) (∑' k, ∑' j, f j k) at he
  rw [hp.tsum_comm, tsum_congr hs] at he
  exact he

/-- Data to compress adjoints. The single-coordinate model is F,
and K identifies the real plane underlying the complex line spanned by G. -/
structure Compression (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (n : ℕ) where
  /-- Symmetric product vector. -/
  G : E
  /-- Outer factor of the marginal. -/
  b : F
  /-- Forward multipliers. -/
  M : Fin n → Module.End ℝ E
  /-- Adjoints of the multipliers. -/
  B : Fin n → Module.End ℝ E
  /-- Scalar forward shift. -/
  U : Module.End ℝ F
  /-- Scalar backward shift. -/
  T : Module.End ℝ F
  /-- Coordinate-wise isometries from the scalar model. -/
  J : Fin n → F →ₗᵢ[ℝ] E
  /-- Isometric copy of the scalar plane. -/
  K : ℂ →ₗᵢ[ℝ] E
  /-- Positive moments indexed from frequency one. -/
  q : ℕ → ℂ
  adj (i : Fin n) (x y : E) : ⟪B i x, y⟫_ℝ = ⟪x, M i y⟫_ℝ
  adjH (x y : F) : ⟪T x, y⟫_ℝ = ⟪x, U y⟫_ℝ
  intertwine (i : Fin n) (x : F) : M i (J i x) = J i (U x)
  image (i : Fin n) : J i b = G
  moments (k : ℕ) (v : ℂ) : (∑ i, ⟪G, (M i ^ (k + 1)) (K v)⟫_ℝ) = ⟪q k, v⟫_ℝ

namespace Compression

variable (a : Compression E F n)

/-- Sum of the two squared projection errors for one frequency. -/
def loss (γ : ℝ) (k : ℕ) : ℝ :=
  γ * ‖(∑ i, (a.B i ^ (k + 1)) a.G) - a.K (a.q k)‖ ^ 2 +
    (1 - γ) * ∑ i, ‖(a.B i ^ (k + 1)) a.G - a.J i ((a.T ^ (k + 1)) a.b)‖ ^ 2

theorem loss_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (k : ℕ) :
    0 ≤ a.loss γ k :=
  add_nonneg (mul_nonneg hγ (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hγ') (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem moment (k : ℕ) (v : ℂ) :
    ⟪∑ i, (a.B i ^ (k + 1)) a.G, a.K v⟫_ℝ = ⟪a.q k, v⟫_ℝ := by
  have hp (i : Fin n) (j : ℕ) (x : E) :
      ⟪(a.B i ^ j) a.G, x⟫_ℝ = ⟪a.G, (a.M i ^ j) x⟫_ℝ := by
    induction j generalizing x with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, a.adj, ih]
  rw [sum_inner, ← a.moments]
  exact Finset.sum_congr rfl fun i _ => hp i _ _

theorem split (γ : ℝ) (k : ℕ) :
    γ * ‖∑ i, (a.B i ^ (k + 1)) a.G‖ ^ 2 +
        (1 - γ) * ∑ i, ‖(a.B i ^ (k + 1)) a.G‖ ^ 2 =
      (γ * ‖a.q k‖ ^ 2 + (1 - γ) * n * ‖(a.T ^ (k + 1)) a.b‖ ^ 2) + a.loss γ k := by
  refine split_mode a.J a.K _ _ _ _ (fun i => ?_) (a.moment k _)
  have hc := compress_powers (a.J i) (a.M i) (a.B i) a.U a.T
    (a.adj i) a.adjH (a.intertwine i) a.b (k + 1) ((a.T ^ (k + 1)) a.b)
  rw [a.image] at hc
  exact hc

end Compression

end Thermal
