/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Original proof developed with Anthropic Claude. Module port by OpenAI Codex.
-/
module

public import Mathlib

@[expose] public section

/-!
# The static lemma

For two families of points `x`, `y` that interlace, on the line or on the circle, the matrix
`r i * r' j / (x i - y j) ^ 2` is doubly stochastic, where `r` and `r'` are the absolute values
of the residues of `∏ (z - y j) / ∏ (z - x i)` and of its inverse.  On the circle `x i - y j` is
replaced by `2 * sin ((x i - y j) / 2)`.  Jensen's inequality then gives a lower bound for
`∑ i, ∑ j, u i * v j / (x i - y j) ^ 2`.
-/

open Finset Polynomial

namespace LogGas

section Algebra

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∏ j, S i j / ∏ k ≠ i, T i k`.  For `S i j = x i - y j`, `T i k = x i - x k` this is the
residue at `x i` of `∏ (z - y j) / ∏ (z - x k)`. -/
def res (S T : ι → ι → F) (i : ι) : F := (∏ j, S i j) / ∏ k ∈ univ.erase i, T i k

/-- The algebraic identity behind the lemma: with `r i`, `r' j` the residues of `q / p` at the zeros
of `p` and of `p / q` at the zeros of `q`, one has `∑ j, r i * r' j / (x i - y j) ^ 2 = -1`. -/
theorem sum_res_mul_res_div_sq {x y : ι → F} (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) (i : ι) :
    ∑ j, res (fun i j => x i - y j) (fun i k => x i - x k) i *
      res (fun j i => y j - x i) (fun j k => y j - y k) j / (x i - y j) ^ 2 = -1 := by
  set P : F[X] := Lagrange.nodal univ x with hP
  set Q : F[X] := Lagrange.nodal univ y with hQ
  set a : ι → F := fun j => res (fun j i => y j - x i) (fun j k => y j - y k) j with ha
  have hdeg : (P - Q).degree < #(univ : Finset ι) := by
    have h := degree_sub_lt_left (p := P) (q := Q) (by rw [hP, hQ, Lagrange.degree_nodal,
      Lagrange.degree_nodal]) Lagrange.nodal_ne_zero (by
        rw [Lagrange.nodal_monic.leadingCoeff, Lagrange.nodal_monic.leadingCoeff])
    rwa [hP, Lagrange.degree_nodal] at h
  have hdecomp : P - Q = ∑ j, C (a j) * Lagrange.nodal (univ.erase j) y := by
    have h1 := Lagrange.eq_interpolate (hy.injOn (s := (univ : Finset ι))) hdeg
    rw [h1, Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C]
    refine sum_congr rfl fun j hj => ?_
    rw [← Lagrange.nodal_erase_eq_nodal_div hj, eval_sub, hQ, Lagrange.eval_nodal_at_node hj,
      sub_zero, hP, Lagrange.eval_nodal, mul_right_comm, ← C_mul, ha]
    simp only [res, Lagrange.nodalWeight, prod_inv_distrib, div_eq_mul_inv]
    rw [mul_comm (∏ k ∈ univ.erase j, _)⁻¹]
  have hd : ∀ j, x i - y j ≠ 0 := fun j => sub_ne_zero.2 (hxy i j)
  have hQfac : ∀ j, Q = (X - C (y j)) * Lagrange.nodal (univ.erase j) y := fun j =>
    Lagrange.nodal_eq_mul_nodal_erase (mem_univ j)
  have hq : ∀ j, eval (x i) (Lagrange.nodal (univ.erase j) y) = eval (x i) Q / (x i - y j) := by
    intro j
    rw [eq_div_iff (hd j), hQfac j]
    simp [mul_comm]
  have hq' : ∀ j, eval (x i) (derivative (Lagrange.nodal (univ.erase j) y)) =
      eval (x i) (derivative Q) / (x i - y j) - eval (x i) Q / (x i - y j) ^ 2 := by
    intro j
    have h : eval (x i) (derivative Q) = eval (x i) (Lagrange.nodal (univ.erase j) y) +
        (x i - y j) * eval (x i) (derivative (Lagrange.nodal (univ.erase j) y)) := by
      conv_lhs => rw [hQfac j]
      simp [derivative_mul]
    rw [hq j] at h
    have := hd j
    field_simp at h ⊢
    linear_combination -h
  have hQ0 : eval (x i) Q ≠ 0 := by
    rw [hQ, Lagrange.eval_nodal]
    exact prod_ne_zero_iff.2 fun j _ => hd j
  have hP0 : eval (x i) P = 0 := Lagrange.eval_nodal_at_node (mem_univ i)
  have hP' : eval (x i) (derivative P) = ∏ k ∈ univ.erase i, (x i - x k) := by
    rw [hP, Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal]
  have hP'0 : eval (x i) (derivative P) ≠ 0 := by
    rw [hP']
    exact prod_ne_zero_iff.2 fun k hk => sub_ne_zero.2 fun h => (mem_erase.1 hk).1 (hx h).symm
  have e1 : ∑ j, a j / (x i - y j) = -1 := by
    have h := congrArg (eval (x i)) hdecomp
    simp only [eval_sub, hP0, eval_finsetSum, eval_mul, eval_C, hq] at h
    have h2 : ∑ j, a j * (eval (x i) Q / (x i - y j)) =
        (∑ j, a j / (x i - y j)) * eval (x i) Q := by
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by ring
    rw [h2] at h
    have : (∑ j, a j / (x i - y j) + 1) * eval (x i) Q = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h3 | h3
    · linear_combination h3
    · exact absurd h3 hQ0
  have e2 : eval (x i) Q * ∑ j, a j / (x i - y j) ^ 2 = -eval (x i) (derivative P) := by
    have h := congrArg (fun p => eval (x i) (derivative p)) hdecomp
    simp only [derivative_sub, eval_sub, derivative_sum, derivative_C_mul, eval_finsetSum, eval_mul,
      eval_C, hq'] at h
    have h2 : ∑ j, a j * (eval (x i) (derivative Q) / (x i - y j) - eval (x i) Q / (x i - y j) ^ 2)
        = (∑ j, a j / (x i - y j)) * eval (x i) (derivative Q) -
          eval (x i) Q * ∑ j, a j / (x i - y j) ^ 2 := by
      rw [sum_mul, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h2, e1] at h
    linear_combination h
  have hr : res (fun i j => x i - y j) (fun i k => x i - x k) i =
      eval (x i) Q / eval (x i) (derivative P) := by
    rw [hP', hQ, Lagrange.eval_nodal, res]
  calc _ = eval (x i) Q / eval (x i) (derivative P) * ∑ j, a j / (x i - y j) ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by rw [hr, ha, mul_div_assoc]
    _ = -1 := by
        rw [div_mul_eq_mul_div, e2, neg_div, div_self hP'0]

/-- The same identity for a kernel `c * g i * h j * (z i - w j)`, for example `2 * sin ((x-y)/2)`. -/
theorem sum_res_mul_res_div_sq_of_factor {z w g h : ι → F} {c : F} (hz : Function.Injective z)
    (hw : Function.Injective w) (hzw : ∀ i j, z i ≠ w j) (hc : c ≠ 0) (hg : ∀ i, g i ≠ 0)
    (hh : ∀ i, h i ≠ 0) (i : ι) :
    ∑ j, res (fun i j => c * g i * h j * (z i - w j)) (fun i k => c * g i * g k * (z i - z k)) i *
      res (fun j i => c * h j * g i * (w j - z i)) (fun j k => c * h j * h k * (w j - w k)) j /
        (c * g i * h j * (z i - w j)) ^ 2 = -1 := by
  have key : ∀ (z w g h : ι → F) (_ : ∀ i, g i ≠ 0) (i : ι),
      res (fun i j => c * g i * h j * (z i - w j)) (fun i k => c * g i * g k * (z i - z k)) i =
      c * g i ^ 2 * ((∏ j, h j) / ∏ j, g j) *
        res (fun i j => z i - w j) (fun i k => z i - z k) i := by
    intro z w g h hg i
    simp only [res, prod_mul_distrib, prod_const]
    have hN : #(univ : Finset ι) = #(univ.erase i) + 1 := (card_erase_add_one (mem_univ i)).symm
    rw [hN, ← mul_prod_erase univ g (mem_univ i), pow_succ, pow_succ]
    have h1 : ∏ k ∈ univ.erase i, g k ≠ 0 := prod_ne_zero_iff.2 fun k _ => hg k
    have h2 := hg i
    have h3 : c ^ #(univ.erase i) ≠ 0 := pow_ne_zero _ hc
    have h4 : g i ^ #(univ.erase i) ≠ 0 := pow_ne_zero _ h2
    by_cases h5 : ∏ k ∈ univ.erase i, (z i - z k) = 0
    · simp [h5]
    · field_simp
  rw [← sum_res_mul_res_div_sq hz hw hzw i]
  refine sum_congr rfl fun j _ => ?_
  rw [key z w g h hg i, key w z h g hh j]
  have h1 : ∏ k, g k ≠ 0 := prod_ne_zero_iff.2 fun k _ => hg k
  have h2 : ∏ k, h k ≠ 0 := prod_ne_zero_iff.2 fun k _ => hh k
  have h3 := hg i
  have h4 := hh j
  have h5 : z i - w j ≠ 0 := sub_ne_zero.2 (hzw i j)
  field_simp

end Algebra

section Real

variable {N : ℕ}

/-- `x 0 < y 0 < x 1 < y 1 < ... < x (N-1) < y (N-1) < x 0 + l`. -/
structure Interlaced (l : ℝ) (x y : Fin N → ℝ) : Prop where
  lt_same : ∀ i, x i < y i
  lt_next : ∀ i k, i < k → y i < x k
  lt_period : ∀ i j, y j < x i + l

namespace Interlaced

variable {l : ℝ} {x y : Fin N → ℝ}

theorem x_lt (h : Interlaced l x y) {i k : Fin N} (hik : i < k) : x i < x k :=
  (h.lt_same i).trans (h.lt_next i k hik)

theorem y_lt (h : Interlaced l x y) {i k : Fin N} (hik : i < k) : y i < y k :=
  (h.lt_next i k hik).trans (h.lt_same k)

theorem x_injective (h : Interlaced l x y) : Function.Injective x :=
  (show StrictMono x from fun _ _ hik => h.x_lt hik).injective

theorem y_injective (h : Interlaced l x y) : Function.Injective y :=
  (show StrictMono y from fun _ _ hik => h.y_lt hik).injective

theorem x_ne_y (h : Interlaced l x y) (i j : Fin N) : x i ≠ y j := by
  rcases lt_or_ge j i with hij | hij
  · exact (h.lt_next j i hij).ne'
  · rcases hij.eq_or_lt with rfl | hij
    · exact (h.lt_same i).ne
    · exact ((h.x_lt hij).trans (h.lt_same j)).ne

variable {s : ℝ → ℝ}

private theorem prod_div_eq (a b : Fin N → ℝ) (i : Fin N) :
    (∏ j, a j) / ∏ k ∈ univ.erase i, b k = a i * ∏ k ∈ univ.erase i, a k / b k := by
  rw [← mul_prod_erase univ a (mem_univ i), prod_div_distrib, mul_div_assoc]

/-- The residues at the points `x i` are negative. -/
theorem res_x_neg (h : Interlaced l x y) (hodd : ∀ t, s (-t) = -s t)
    (hpos : ∀ t, 0 < t → t < l → 0 < s t) (i : Fin N) :
    res (fun i j => s (x i - y j)) (fun i k => s (x i - x k)) i < 0 := by
  have hneg : ∀ a b, a < b → b < a + l → s (a - b) < 0 := fun a b h1 h2 => by
    rw [← neg_sub, hodd]
    exact neg_neg_of_pos (hpos _ (by linarith) (by linarith))
  rw [res, prod_div_eq]
  refine mul_neg_of_neg_of_pos (hneg _ _ (h.lt_same i) (h.lt_period i i)) (prod_pos fun k hk => ?_)
  rcases lt_or_gt_of_ne (mem_erase.1 hk).1 with hki | hki
  · exact div_pos (hpos _ (by linarith [h.lt_next k i hki])
      (by linarith [h.lt_same i, h.lt_period k i, h.lt_same k]))
      (hpos _ (by linarith [h.x_lt hki]) (by linarith [h.lt_same i, h.lt_period k i]))
  · exact div_pos_of_neg_of_neg (hneg _ _ ((h.lt_same i).trans (h.y_lt hki)) (h.lt_period i k))
      (hneg _ _ (h.x_lt hki) ((h.lt_same k).trans (h.lt_period i k)))

/-- The residues at the points `y j` are positive. -/
theorem res_y_pos (h : Interlaced l x y) (hodd : ∀ t, s (-t) = -s t)
    (hpos : ∀ t, 0 < t → t < l → 0 < s t) (j : Fin N) :
    0 < res (fun j i => s (y j - x i)) (fun j k => s (y j - y k)) j := by
  have hneg : ∀ a b, a < b → b < a + l → s (a - b) < 0 := fun a b h1 h2 => by
    rw [← neg_sub, hodd]
    exact neg_neg_of_pos (hpos _ (by linarith) (by linarith))
  rw [res, prod_div_eq]
  refine mul_pos (hpos _ (by linarith [h.lt_same j]) (by linarith [h.lt_period j j]))
    (prod_pos fun k hk => ?_)
  rcases lt_or_gt_of_ne (mem_erase.1 hk).1 with hki | hki
  · exact div_pos (hpos _ (by linarith [h.lt_same j, h.x_lt hki]) (by linarith [h.lt_period k j]))
      (hpos _ (by linarith [h.y_lt hki]) (by linarith [h.lt_period k j, h.lt_same k]))
  · exact div_pos_of_neg_of_neg (hneg _ _ (h.lt_next j k hki)
      (by linarith [h.lt_same k, h.lt_period j k, h.lt_same j]))
      (hneg _ _ (h.y_lt hki) (by linarith [h.lt_period j k, h.lt_same j]))

end Interlaced

/-- Jensen's inequality for a doubly stochastic matrix `r i * r' j * K i j`. -/
theorem exp_le_sum_of_doublyStochastic (hN : 0 < N) {K : Fin N → Fin N → ℝ} {r r' u v : Fin N → ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hr : ∀ i, 0 < r i) (hr' : ∀ j, 0 < r' j) (hu : ∀ i, 0 < u i)
    (hv : ∀ j, 0 < v j) (hrow : ∀ i, ∑ j, r i * r' j * K i j = 1)
    (hcol : ∀ j, ∑ i, r i * r' j * K i j = 1) :
    N * Real.exp ((∑ i, (Real.log (u i) - Real.log (r i)) +
      ∑ j, (Real.log (v j) - Real.log (r' j))) / N) ≤ ∑ i, ∑ j, u i * v j * K i j := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set f : Fin N → ℝ := fun i => Real.log (u i) - Real.log (r i) with hf
  set g : Fin N → ℝ := fun j => Real.log (v j) - Real.log (r' j) with hg
  have hef : ∀ i, Real.exp (f i) = u i / r i := fun i => by
    rw [hf, Real.exp_sub, Real.exp_log (hu i), Real.exp_log (hr i)]
  have heg : ∀ j, Real.exp (g j) = v j / r' j := fun j => by
    rw [hg, Real.exp_sub, Real.exp_log (hv j), Real.exp_log (hr' j)]
  have key := convexOn_exp.map_sum_le (t := (univ : Finset (Fin N × Fin N)))
    (w := fun p => r p.1 * r' p.2 * K p.1 p.2 / N) (p := fun p => f p.1 + g p.2)
    (fun p _ => div_nonneg (mul_nonneg (mul_pos (hr _) (hr' _)).le (hK _ _)) hN'.le)
    (by
      rw [← sum_div, Fintype.sum_prod_type]
      simp only [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact div_self hN'.ne')
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at key
  have h1 : ∑ p : Fin N × Fin N, r p.1 * r' p.2 * K p.1 p.2 / N * (f p.1 + g p.2) =
      (∑ i, f i + ∑ j, g j) / N := by
    have e1 : ∑ p : Fin N × Fin N, r p.1 * r' p.2 * K p.1 p.2 / N * f p.1 = (∑ i, f i) / N := by
      rw [Fintype.sum_prod_type, sum_div]
      refine sum_congr rfl fun i _ => ?_
      calc _ = (∑ j, r i * r' j * K i j) * (f i / N) := by
            rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
        _ = _ := by rw [hrow, one_mul]
    have e2 : ∑ p : Fin N × Fin N, r p.1 * r' p.2 * K p.1 p.2 / N * g p.2 = (∑ j, g j) / N := by
      rw [Fintype.sum_prod_type, sum_comm, sum_div]
      refine sum_congr rfl fun j _ => ?_
      calc _ = (∑ i, r i * r' j * K i j) * (g j / N) := by
            rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
        _ = _ := by rw [hcol, one_mul]
    rw [add_div, ← e1, ← e2, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  have h2 : ∑ p : Fin N × Fin N, r p.1 * r' p.2 * K p.1 p.2 / N * Real.exp (f p.1 + g p.2) =
      (∑ i, ∑ j, u i * v j * K i j) / N := by
    rw [Fintype.sum_prod_type, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [Real.exp_add, hef, heg]
    have := (hr i).ne'
    have := (hr' j).ne'
    field_simp
  rw [h1, h2, le_div_iff₀ hN'] at key
  linarith

/-- The logarithm of a residue. -/
theorem log_abs_res {S T : Fin N → Fin N → ℝ} (hS : ∀ i j, S i j ≠ 0) (hT : ∀ i k, i ≠ k → T i k ≠ 0)
    (i : Fin N) : Real.log |res S T i| =
      ∑ j, Real.log (S i j) - ∑ k ∈ univ.erase i, Real.log (T i k) := by
  rw [Real.log_abs, res, Real.log_div (prod_ne_zero_iff.2 fun j _ => hS i j)
    (prod_ne_zero_iff.2 fun k hk => hT i k (mem_erase.1 hk).1.symm),
    Real.log_prod fun j _ => hS i j, Real.log_prod fun k hk => hT i k (mem_erase.1 hk).1.symm]

/-- For an odd kernel `s`, positive on `(0, l)`, that satisfies the residue identity, the matrix
`r i * r' j / s (x i - y j) ^ 2` is doubly stochastic, with `r` and `r'` the absolute values of the
residues.  This covers the line (`s t = t`) and the circle (`s t = 2 * sin (t / 2)`). -/
theorem exists_doublyStochastic {l : ℝ} {x y : Fin N → ℝ} {s : ℝ → ℝ}
    (h : Interlaced l x y) (hodd : ∀ t, s (-t) = -s t) (hpos : ∀ t, 0 < t → t < l → 0 < s t)
    (hrow : ∀ i, ∑ j, res (fun i j => s (x i - y j)) (fun i k => s (x i - x k)) i *
      res (fun j i => s (y j - x i)) (fun j k => s (y j - y k)) j / s (x i - y j) ^ 2 = -1)
    (hcol : ∀ j, ∑ i, res (fun j i => s (y j - x i)) (fun j k => s (y j - y k)) j *
      res (fun i j => s (x i - y j)) (fun i k => s (x i - x k)) i / s (y j - x i) ^ 2 = -1) :
    ∃ r r' : Fin N → ℝ, (∀ i, 0 < r i) ∧ (∀ j, 0 < r' j) ∧
      (∀ i, ∑ j, r i * r' j * (1 / s (x i - y j) ^ 2) = 1) ∧
      (∀ j, ∑ i, r i * r' j * (1 / s (x i - y j) ^ 2) = 1) ∧
      ∑ i, Real.log (r i) + ∑ j, Real.log (r' j) = 2 * ∑ i, ∑ j, Real.log (s (x i - y j)) -
        ∑ i, ∑ k ∈ univ.erase i, Real.log (s (x i - x k)) -
        ∑ j, ∑ k ∈ univ.erase j, Real.log (s (y j - y k)) := by
  set A := res (fun i j => s (x i - y j)) (fun i k => s (x i - x k)) with hA
  set B := res (fun j i => s (y j - x i)) (fun j k => s (y j - y k)) with hB
  have hAn : ∀ i, A i < 0 := h.res_x_neg hodd hpos
  have hBp : ∀ j, 0 < B j := h.res_y_pos hodd hpos
  have hne : ∀ t, t ≠ 0 → |t| < l → s t ≠ 0 := fun t h0 h1 => by
    rcases lt_or_gt_of_ne h0 with h2 | h2
    · rw [← neg_neg t, hodd]
      exact (neg_neg_of_pos (hpos _ (by linarith) (by rwa [abs_of_neg h2] at h1))).ne
    · exact (hpos t h2 (by rwa [abs_of_pos h2] at h1)).ne'
  have hSne : ∀ i j, s (x i - y j) ≠ 0 := fun i j =>
    hne _ (sub_ne_zero.2 (h.x_ne_y i j)) (abs_lt.2 ⟨by linarith [h.lt_period i j], by
      linarith [h.lt_same i, h.lt_same j, h.lt_period j i]⟩)
  have hTne : ∀ i k, i ≠ k → s (x i - x k) ≠ 0 := fun i k hik =>
    hne _ (sub_ne_zero.2 fun e => hik (h.x_injective e)) (abs_lt.2 ⟨by
      linarith [h.lt_same k, h.lt_period i k], by linarith [h.lt_same i, h.lt_period k i]⟩)
  have hUne : ∀ i k, i ≠ k → s (y i - y k) ≠ 0 := fun i k hik =>
    hne _ (sub_ne_zero.2 fun e => hik (h.y_injective e)) (abs_lt.2 ⟨by
      linarith [h.lt_same i, h.lt_period i k], by linarith [h.lt_same k, h.lt_period k i]⟩)
  have hSne' : ∀ j i, s (y j - x i) ≠ 0 := fun j i => by
    rw [← neg_sub, hodd]
    exact neg_ne_zero.2 (hSne i j)
  have hsq : ∀ i j, s (y j - x i) ^ 2 = s (x i - y j) ^ 2 := fun i j => by
    rw [← neg_sub, hodd, neg_sq]
  have hlog : ∀ i j, Real.log (s (y j - x i)) = Real.log (s (x i - y j)) := fun i j => by
    rw [← neg_sub, hodd, Real.log_neg_eq_log]
  refine ⟨fun i => |A i|, fun j => |B j|, fun i => abs_pos.2 (hAn i).ne,
    fun j => abs_pos.2 (hBp j).ne', fun i => ?_, fun j => ?_, ?_⟩
  · calc _ = -∑ j, A i * B j / s (x i - y j) ^ 2 := by
          rw [← sum_neg_distrib]
          exact sum_congr rfl fun j _ => by simp only [abs_of_neg (hAn i), abs_of_pos (hBp j)]; ring
      _ = 1 := by rw [hrow, neg_neg]
  · calc _ = -∑ i, B j * A i / s (y j - x i) ^ 2 := by
          rw [← sum_neg_distrib]
          exact sum_congr rfl fun i _ => by simp only [abs_of_neg (hAn i), abs_of_pos (hBp j), hsq]; ring
      _ = 1 := by rw [hcol, neg_neg]
  · have eA : ∀ i, Real.log |A i| = _ := log_abs_res hSne hTne
    have eB : ∀ j, Real.log |B j| = _ := log_abs_res hSne' hUne
    simp only [eA, eB, sum_sub_distrib, hlog]
    rw [sum_comm (f := fun j i => Real.log (s (x i - y j)))]
    ring

/-- The logarithmic form of Jensen's inequality for such a matrix. -/
theorem static_bound_of_doublyStochastic (hN : 0 < N) {K : Fin N → Fin N → ℝ}
    {r r' u v : Fin N → ℝ} {c : ℝ} (hK : ∀ i j, 0 ≤ K i j) (hr : ∀ i, 0 < r i) (hr' : ∀ j, 0 < r' j)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hrow : ∀ i, ∑ j, r i * r' j * K i j = 1)
    (hcol : ∀ j, ∑ i, r i * r' j * K i j = 1)
    (hc : ∑ i, Real.log (r i) + ∑ j, Real.log (r' j) = c) :
    N * Real.exp ((∑ i, Real.log (u i) + ∑ j, Real.log (v j) - c) / N) ≤
      ∑ i, ∑ j, u i * v j * K i j := by
  refine le_of_eq_of_le ?_ (exp_le_sum_of_doublyStochastic hN hK hr hr' hu hv hrow hcol)
  rw [← hc, sum_sub_distrib, sum_sub_distrib]
  ring_nf

/-! ### The line -/

/-- **Static lemma on the line.**  For `x 0 < y 0 < x 1 < y 1 < ...` the matrix
`r i * r' j / (x i - y j) ^ 2` is doubly stochastic, and
`∑ log r i + ∑ log r' j = 2 ∑ log |x i - y j| - ∑' log |x i - x k| - ∑' log |y j - y k|`.
(`Real.log` is even, so no absolute values are needed.) -/
theorem line_doublyStochastic {x y : Fin N → ℝ} (h1 : ∀ i, x i < y i)
    (h2 : ∀ i k, i < k → y i < x k) :
    ∃ r r' : Fin N → ℝ, (∀ i, 0 < r i) ∧ (∀ j, 0 < r' j) ∧
      (∀ i, ∑ j, r i * r' j * (1 / (x i - y j) ^ 2) = 1) ∧
      (∀ j, ∑ i, r i * r' j * (1 / (x i - y j) ^ 2) = 1) ∧
      ∑ i, Real.log (r i) + ∑ j, Real.log (r' j) = 2 * ∑ i, ∑ j, Real.log (x i - y j) -
        ∑ i, ∑ k ∈ univ.erase i, Real.log (x i - x k) -
        ∑ j, ∑ k ∈ univ.erase j, Real.log (y j - y k) := by
  have h : Interlaced (1 + ∑ i, ∑ j, |y j - x i|) x y := ⟨h1, h2, fun i j => by
    have e1 := single_le_sum (f := fun i => ∑ j, |y j - x i|)
      (fun i _ => sum_nonneg fun j _ => abs_nonneg _) (mem_univ i)
    have e2 := single_le_sum (f := fun j => |y j - x i|) (fun j _ => abs_nonneg _) (mem_univ j)
    have e3 := le_abs_self (y j - x i)
    linarith⟩
  exact exists_doublyStochastic (s := fun t => t) h (fun _ => rfl) (fun _ ht _ => ht)
    (sum_res_mul_res_div_sq h.x_injective h.y_injective h.x_ne_y)
    (sum_res_mul_res_div_sq h.y_injective h.x_injective fun j i => (h.x_ne_y i j).symm)

/-! ### The circle -/

theorem two_sin_half_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 2 * Real.pi) : 0 < 2 * Real.sin (t / 2) :=
  mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

private theorem ofReal_two_sin (a b : ℝ) : ((2 * Real.sin ((a - b) / 2) : ℝ) : ℂ) =
    -Complex.I * Complex.exp (-(a / 2 * Complex.I)) * Complex.exp (-(b / 2 * Complex.I)) *
      (Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)) := by
  push_cast
  rw [Complex.sin, mul_sub, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    show -(((a : ℂ) - b) / 2) * Complex.I = -(a / 2 * Complex.I) + (-(b / 2 * Complex.I) +
      b * Complex.I) by ring,
    show ((a : ℂ) - b) / 2 * Complex.I = -(a / 2 * Complex.I) + (-(b / 2 * Complex.I) +
      a * Complex.I) by ring]
  ring

theorem circle_residue_identity {x y : Fin N → ℝ} (h : Interlaced (2 * Real.pi) x y ∨
    Interlaced (2 * Real.pi) y x) (i : Fin N) :
    ∑ j, res (fun i j => 2 * Real.sin ((x i - y j) / 2))
        (fun i k => 2 * Real.sin ((x i - x k) / 2)) i *
      res (fun j i => 2 * Real.sin ((y j - x i) / 2))
        (fun j k => 2 * Real.sin ((y j - y k) / 2)) j /
        (2 * Real.sin ((x i - y j) / 2)) ^ 2 = -1 := by
  have hexp : ∀ a b : ℝ, a ≠ b → |a - b| < 2 * Real.pi →
      Complex.exp (a * Complex.I) ≠ Complex.exp (b * Complex.I) := by
    intro a b hab hlt he
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have h1 : a = b + n * (2 * Real.pi) := by
      have h2 : ((a : ℂ) - (b + n * (2 * Real.pi))) * Complex.I = 0 := by linear_combination hn
      have h3 := (mul_eq_zero.1 h2).resolve_right Complex.I_ne_zero
      have h4 : (a : ℂ) = ((b + n * (2 * Real.pi) : ℝ) : ℂ) := by
        push_cast
        linear_combination h3
      exact_mod_cast h4
    have h2 : a - b = n * (2 * Real.pi) := by linarith
    rw [h2, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    have h3 : |(n : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
    have h4 : n = 0 := by
      rw [← Int.abs_lt_one_iff]
      exact_mod_cast h3
    rw [h4] at h1
    exact hab (by simpa using h1)
  have bounds : ∀ {x y : Fin N → ℝ}, Interlaced (2 * Real.pi) x y →
      (∀ i k, |x i - x k| < 2 * Real.pi) ∧ (∀ i k, |y i - y k| < 2 * Real.pi) ∧
        ∀ i j, |x i - y j| < 2 * Real.pi := fun {x y} h =>
    ⟨fun i k => abs_lt.2 ⟨by linarith [h.lt_same k, h.lt_period i k], by
        linarith [h.lt_same i, h.lt_period k i]⟩,
      fun i k => abs_lt.2 ⟨by linarith [h.lt_same i, h.lt_period i k], by
        linarith [h.lt_same k, h.lt_period k i]⟩,
      fun i j => abs_lt.2 ⟨by linarith [h.lt_period i j], by
        linarith [h.lt_same i, h.lt_same j, h.lt_period j i]⟩⟩
  have hx : Function.Injective fun i => Complex.exp (x i * Complex.I) := fun i k hik => by
    by_contra hne
    rcases h with h | h
    · exact hexp _ _ (fun e => hne (h.x_injective e)) ((bounds h).1 i k) hik
    · exact hexp _ _ (fun e => hne (h.y_injective e)) ((bounds h).2.1 i k) hik
  have hy : Function.Injective fun i => Complex.exp (y i * Complex.I) := fun i k hik => by
    by_contra hne
    rcases h with h | h
    · exact hexp _ _ (fun e => hne (h.y_injective e)) ((bounds h).2.1 i k) hik
    · exact hexp _ _ (fun e => hne (h.x_injective e)) ((bounds h).1 i k) hik
  have hxy : ∀ i j, Complex.exp (x i * Complex.I) ≠ Complex.exp (y j * Complex.I) := fun i j => by
    rcases h with h | h
    · exact hexp _ _ (h.x_ne_y i j) ((bounds h).2.2 i j)
    · exact hexp _ _ (h.x_ne_y j i).symm (by rw [abs_sub_comm]; exact (bounds h).2.2 j i)
  have key := sum_res_mul_res_div_sq_of_factor (g := fun i => Complex.exp (-(x i / 2 * Complex.I)))
    (h := fun i => Complex.exp (-(y i / 2 * Complex.I))) hx hy hxy
    (neg_ne_zero.2 Complex.I_ne_zero) (fun _ => Complex.exp_ne_zero _)
    (fun _ => Complex.exp_ne_zero _) i
  simp only [← ofReal_two_sin, res] at key
  have key' := congrArg Complex.re key
  simp only [res]
  exact_mod_cast key

/-- **Static lemma on the circle.**  For `x 0 < y 0 < x 1 < y 1 < ... < y (N-1) < x 0 + 2 π` the
matrix `r i * r' j / (4 * sin ((x i - y j) / 2) ^ 2)` is doubly stochastic, and
`∑ log r i + ∑ log r' j` is `2 ∑ log |2 sin ((x i - y j) / 2)|` minus the two sums over the pairs of
different points of one kind.  (`Real.log` is even, so no absolute values are needed.) -/
theorem circle_doublyStochastic {x y : Fin N → ℝ} (h : Interlaced (2 * Real.pi) x y) :
    ∃ r r' : Fin N → ℝ, (∀ i, 0 < r i) ∧ (∀ j, 0 < r' j) ∧
      (∀ i, ∑ j, r i * r' j * (1 / (2 * Real.sin ((x i - y j) / 2)) ^ 2) = 1) ∧
      (∀ j, ∑ i, r i * r' j * (1 / (2 * Real.sin ((x i - y j) / 2)) ^ 2) = 1) ∧
      ∑ i, Real.log (r i) + ∑ j, Real.log (r' j) =
        2 * ∑ i, ∑ j, Real.log (2 * Real.sin ((x i - y j) / 2)) -
        ∑ i, ∑ k ∈ univ.erase i, Real.log (2 * Real.sin ((x i - x k) / 2)) -
        ∑ j, ∑ k ∈ univ.erase j, Real.log (2 * Real.sin ((y j - y k) / 2)) :=
  exists_doublyStochastic (s := fun t => 2 * Real.sin (t / 2)) h
    (fun t => by simp only [neg_div, Real.sin_neg, mul_neg]) (fun _ => two_sin_half_pos)
    (circle_residue_identity (Or.inl h)) (circle_residue_identity (Or.inr h))

/-- **Static lower bound on the circle**: the pointwise inequality behind the Liouville inequality
`e'' ≥ 2 exp e`. -/
theorem circle_static_bound (hN : 0 < N) {x y u v : Fin N → ℝ} (h : Interlaced (2 * Real.pi) x y)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    N * Real.exp ((∑ i, Real.log (u i) + ∑ j, Real.log (v j) -
        (2 * ∑ i, ∑ j, Real.log (2 * Real.sin ((x i - y j) / 2)) -
        ∑ i, ∑ k ∈ univ.erase i, Real.log (2 * Real.sin ((x i - x k) / 2)) -
        ∑ j, ∑ k ∈ univ.erase j, Real.log (2 * Real.sin ((y j - y k) / 2)))) / N) ≤
      ∑ i, ∑ j, u i * v j * (1 / (2 * Real.sin ((x i - y j) / 2)) ^ 2) := by
  obtain ⟨r, r', hr, hr', hrow, hcol, hc⟩ := circle_doublyStochastic h
  exact static_bound_of_doublyStochastic hN (fun i j => by positivity) hr hr' hu hv hrow hcol hc

/-- **Static lower bound on the line.** -/
theorem line_static_bound (hN : 0 < N) {x y u v : Fin N → ℝ} (h1 : ∀ i, x i < y i)
    (h2 : ∀ i k, i < k → y i < x k) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    N * Real.exp ((∑ i, Real.log (u i) + ∑ j, Real.log (v j) -
        (2 * ∑ i, ∑ j, Real.log (x i - y j) -
        ∑ i, ∑ k ∈ univ.erase i, Real.log (x i - x k) -
        ∑ j, ∑ k ∈ univ.erase j, Real.log (y j - y k))) / N) ≤
      ∑ i, ∑ j, u i * v j * (1 / (x i - y j) ^ 2) := by
  obtain ⟨r, r', hr, hr', hrow, hcol, hc⟩ := line_doublyStochastic h1 h2
  exact static_bound_of_doublyStochastic hN (fun i j => by positivity) hr hr' hu hv hrow hcol hc

end Real

end LogGas

#print axioms LogGas.line_doublyStochastic
#print axioms LogGas.circle_doublyStochastic
#print axioms LogGas.line_static_bound
#print axioms LogGas.circle_static_bound
