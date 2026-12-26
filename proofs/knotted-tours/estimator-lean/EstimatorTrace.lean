/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries

/-! # Fourth-power trace tails for petals and grids

Summation is over natural indices. The strict cutoff removes indices
containing zero. The shifted denominator in the first estimate also
bounds the full series, needed beyond the last retained grid row.
-/

namespace DensityEstimate
open Finset

private noncomputable def term (R k : ℕ) : ℝ :=
  if R < k then 1 / (k : ℝ)^4 else 0

private theorem term_nn (R k : ℕ) : 0 ≤ term R k := by
  unfold term
  split <;> positivity

private theorem term_le (R k : ℕ) : term R k ≤ 1 / (k : ℝ)^4 := by
  unfold term
  split <;> first | exact le_rfl | positivity

private theorem term_sum (R : ℕ) : Summable (term R) :=
  Summable.of_nonneg_of_le (term_nn R) (term_le R)
    (Real.summable_one_div_nat_pow.mpr (by decide))

private theorem fourth_step {x : ℝ} (hx : 1 ≤ x) :
    1/x^4 ≤ 2/x^3 - 2/(x+1)^3 := by
  have hx' : 0 < x := by linarith
  field_simp
  nlinarith [pow_le_pow_right₀ hx (by decide : 1 ≤ 3), one_le_pow₀ hx (n := 2)]

private theorem tail_shift (R : ℕ) :
    (∑' k, term R k) ≤ 2 / ((R:ℝ)+1)^3 := by
  rw [← (term_sum R).sum_add_tsum_nat_add (R+1)]
  have hz : ∑ i ∈ range (R+1), term R i = 0 :=
    sum_eq_zero fun i hi => ite_eq_right (by have := mem_range.mp hi; omega)
  rw [hz, zero_add]
  apply Real.tsum_le_of_sum_range_le (fun _ => term_nn _ _)
  intro n
  let F (i : ℕ) := 2 / (↑(i + (R+1)) : ℝ)^3
  calc
    _ ≤ ∑ i ∈ range n, (F i - F (i+1)) := by
      apply sum_le_sum
      intro i _
      refine (term_le _ _).trans ?_
      unfold F
      rw [show i+1+(R+1) = i+(R+1)+1 by omega, Nat.cast_add (i+(R+1)), Nat.cast_one]
      exact fourth_step (by exact_mod_cast (by omega : 1 ≤ i + (R+1)))
    _ = F 0 - F n := sum_range_sub' _ _
    _ ≤ F 0 := sub_le_self _ (by unfold F; positivity)
    _ = _ := by simp [F]

/-- A single fourth-power tail with an integer cutoff. -/
theorem petal_trace {R : ℕ} (hR : 0 < R) :
    (∑' k : ℕ, if R < k then 1 / (k : ℝ)^4 else 0) ≤ 2 / (R : ℝ)^3 := by
  refine (tail_shift R).trans ?_
  gcongr
  linarith

private theorem grid_sum (R : ℕ) :
    Summable (fun p : ℕ × ℕ => term R (p.1*p.2)) := by
  have h : Summable (fun i : ℕ => 1 / (i : ℝ)^4) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hp : 0 ≤ (fun i : ℕ => 1 / (i : ℝ)^4) := by
    intro i
    change (0 : ℝ) ≤ 1 / (i : ℝ)^4
    positivity
  refine Summable.of_nonneg_of_le (fun p => term_nn R _) ?_ (h.mul_of_nonneg h hp hp)
  intro p
  simpa [mul_pow, mul_comm] using term_le R (p.1*p.2)

private theorem row_eq (R : ℕ) {k : ℕ} (hk : 0 < k) :
    (∑' l, term R (k*l)) = (1/(k:ℝ)^4) * ∑' l, term (R/k) l := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro l
  unfold term
  simp only [Nat.div_lt_iff_lt_mul hk, Nat.mul_comm l k]
  split <;> simp [mul_pow, mul_comm]

private theorem row_le {R : ℕ} (hR : 0 < R) (k : ℕ) :
    (∑' l, term R (k*l)) ≤
      (if k ∈ Icc 1 R then 2/(R:ℝ)^3 * (k:ℝ)⁻¹ else 0) + 2 * term R k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [term]
  rw [row_eq R hk]
  refine (mul_le_mul_of_nonneg_left (tail_shift (R/k)) (by positivity : 0 ≤ 1/(k:ℝ)^4)).trans ?_
  rcases le_or_gt k R with hkr | hkr
  · rw [ite_eq_left (mem_Icc.mpr ⟨hk, hkr⟩)]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) (term_nn R k))
    have hq : R < (R/k+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
    have hq' : (R:ℝ) ≤ (↑(R/k) + 1) * (k:ℝ) := by exact_mod_cast hq.le
    calc
      _ = 2 / (((↑(R/k):ℝ)+1) * k)^3 * (k:ℝ)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  · rw [Nat.div_eq_of_lt hkr]
    refine le_add_of_nonneg_of_le (by split <;> positivity) ?_
    unfold term
    rw [ite_eq_left hkr]
    norm_num
    exact le_of_eq (mul_comm _ _)

/-- A fourth-power product tail beyond the hyperbola of level `R`. -/
theorem grid_trace {R : ℕ} (hR : 0 < R) :
    (∑' p : ℕ × ℕ, if R < p.1 * p.2 then 1 / ((p.1:ℝ)*p.2)^4 else 0) ≤
      6 * (1 + Real.log R) / (R:ℝ)^3 := by
  simp_rw [← Nat.cast_mul]
  change (∑' p : ℕ × ℕ, term R (p.1*p.2)) ≤ _
  rw [(grid_sum R).tsum_prod]
  let G (k : ℕ) := if k ∈ Icc 1 R then 2/(R:ℝ)^3 * (k:ℝ)⁻¹ else 0
  have hz : ∀ k ∉ Icc 1 R, G k = 0 := fun _ h => ite_eq_right h
  have hg : Summable G := summable_of_ne_finset_zero hz
  have he : (∑' k, G k) = 2/(R:ℝ)^3 * (harmonic R : ℝ) := by
    rw [tsum_eq_sum hz, harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro k hk
    unfold G
    rw [ite_eq_left hk]
    push_cast
    rfl
  refine ((grid_sum R).prod.tsum_le_tsum (row_le hR)
    (hg.add ((term_sum R).mul_left 2))).trans ?_
  rw [hg.tsum_add ((term_sum R).mul_left 2), he, tsum_mul_left]
  have hp : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  refine (add_le_add (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log R)
    (by positivity : 0 ≤ 2/(R:ℝ)^3))
    (mul_le_mul_of_nonneg_left (petal_trace hR) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  field_simp
  linarith

end DensityEstimate
