/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import TrigapProduct

/-! # Truncated energy after averaging one group of bits

Each scalar energy has second moment at most four times the square of its
mean. Truncating it at twice its own mean therefore retains at least half
the mean, even when several outputs depend on the same group of bits. -/

namespace Trigap
open Real Finset
open scoped BigOperators
noncomputable section

private theorem first (x : ℝ) : 2 * energy x = 1 - cos (2*π*x) := by
  rw [mul_assoc,cos_two_mul]
  unfold energy factor
  ring

private theorem second (x : ℝ) :
    8 * energy x ^ 2 = 3 - 4*cos (2*π*x) + cos (2*π*(2*x)) := by
  have h : cos (2*π*x) = 1 - 2 * energy x := by linarith only [first x]
  rw [show 2*π*(2*x) = 2*(2*π*x) by ring,cos_two_mul,h]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expected periodic energy in the scalar linear form. -/
def avg (t : ι → ℝ) : ℝ := 𝔼 x, energy (lin t x)

theorem avg_nonneg (t : ι → ℝ) : 0 ≤ avg t := expect_nonneg fun _ _ => energy_nonneg _

theorem avg_eq (t : ι → ℝ) : 2 * avg t = 1 - product t := by
  unfold avg
  rw [mul_expect]
  simp only [first,expect_sub_distrib,cosine_lin,expect_const univ_nonempty]

omit [DecidableEq ι] in
private theorem double_lin (t : ι → ℝ) (x : Bits ι) :
    2 * lin t x = lin (fun i => 2*t i) x := by
  simp only [lin,mul_sum,mul_assoc]

theorem energy_moment (t : ι → ℝ) :
    (𝔼 x, energy (lin t x) ^ 2) ≤ 4 * avg t ^ 2 := by
  have hm : 8 * (𝔼 x, energy (lin t x) ^ 2) =
      3 - 4 * product t + product (fun i => 2*t i) := by
    rw [mul_expect]
    simp only [second,double_lin,expect_add_distrib,expect_sub_distrib,←mul_expect,
      cosine_lin,expect_const univ_nonempty]
  have hu := product_double t
  rw [← avg_eq t] at hu
  linarith only [hm,hu]

private theorem clip_estimate (t : ι → ℝ) :
    avg t ≤ 2 * 𝔼 x, min (energy (lin t x)) (2 * avg t) := by
  have hp := avg_nonneg t
  have h₁ (x : Bits ι) :
      8 * avg t * energy (lin t x) - energy (lin t x)^2 ≤
        8 * avg t * min (energy (lin t x)) (2 * avg t) := by
    rcases le_total (energy (lin t x)) (2 * avg t) with h|h
    · rw [min_eq_left h]
      exact sub_le_self _ (sq_nonneg _)
    · rw [min_eq_right h]
      nlinarith only [sq_nonneg (energy (lin t x) - 4 * avg t)]
  rcases hp.eq_or_lt with h|h
  · rw [← h]
    exact mul_nonneg (by norm_num) (expect_nonneg fun _ _ => le_min (energy_nonneg _)
      (by norm_num))
  have hu := expect_le_expect (s := univ) (fun x _ => h₁ x)
  rw [expect_sub_distrib,←mul_expect,←mul_expect] at hu
  change 8 * avg t * avg t - _ ≤ _ at hu
  apply le_of_mul_le_mul_left _ h
  linarith only [hu,energy_moment t]

variable {κ : Type*} [Fintype κ]

private theorem clip_total (t : κ → ι → ℝ) (x : Bits ι) :
    ∑ j, min (energy (lin (t j) x)) (2 * avg (t j)) ≤
      (1 + 2 * ∑ j, avg (t j)) * min 1 (∑ j, energy (lin (t j) x)) := by
  rcases le_total 1 (∑ j, energy (lin (t j) x)) with h|h
  · rw [min_eq_left h,mul_one,mul_sum]
    exact (sum_le_sum fun _ _ => min_le_right _ _).trans (le_add_of_nonneg_left zero_le_one)
  · rw [min_eq_right h,add_mul,one_mul]
    refine (sum_le_sum fun _ _ => min_le_left _ _).trans (le_add_of_nonneg_right ?_)
    exact mul_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => avg_nonneg _))
      (sum_nonneg fun _ _ => energy_nonneg _)

private theorem avg_total (t : κ → ι → ℝ) :
    min 1 (∑ j, avg (t j)) ≤ 6 * 𝔼 x, min 1 (∑ j, energy (lin (t j) x)) := by
  have hp : 0 ≤ 𝔼 x, min 1 (∑ j, energy (lin (t j) x)) :=
    expect_nonneg fun _ _ => le_min zero_le_one (sum_nonneg fun _ _ => energy_nonneg _)
  have hu := expect_le_expect (s := univ) fun x _ => clip_total t x
  rw [expect_sum_comm,←mul_expect] at hu
  have hl := sum_le_sum (s := univ) fun j _ => clip_estimate (t j)
  rw [←mul_sum] at hl
  rcases le_total (∑ j, avg (t j)) 1 with h|h
  · rw [min_eq_right h]
    linarith only [hl,hu,mul_le_mul_of_nonneg_right h hp]
  · rw [min_eq_left h]
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h)
    linarith only [hl,hu,mul_le_mul_of_nonneg_right h hp]

private theorem truncate_total (f : κ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    min 1 (∑ j, f j) ≤ ∑ j, min 1 (f j) := by
  by_cases h : ∀ j, f j ≤ 1
  · simp_rw [min_eq_right (h _)]
    exact min_le_right _ _
  obtain ⟨j,hj⟩ := not_forall.mp h
  have hk := single_le_sum (f := fun k => min 1 (f k))
    (fun k _ => le_min zero_le_one (hf k)) (mem_univ j)
  rw [min_eq_left (le_of_not_ge hj)] at hk
  exact (min_le_left _ _).trans hk

/-- Contracting one group of independent difference variables preserves
a uniform fraction of the total energy truncated at one. -/
theorem collapse (t : κ → ι → ℝ) :
    min 1 (∑ j, ∑ i, energy (t j i)) ≤
      24 * 𝔼 x, min 1 (∑ j, energy (lin (t j) x)) := by
  have h₁ := truncate_total (fun j => ∑ i, energy (t j i))
    (fun _ => sum_nonneg fun _ _ => energy_nonneg _)
  have h₂ := sum_le_sum (s := univ) fun j _ => product_gap (t j)
  simp_rw [←avg_eq] at h₂
  rw [←mul_sum,←mul_sum] at h₂
  have h₃ := avg_total t
  rcases le_total (∑ j, avg (t j)) 1 with h|h
  · rw [min_eq_right h] at h₃
    linarith only [h₁,h₂,h₃]
  · rw [min_eq_left h] at h₃
    exact (min_le_left _ _).trans (by linarith only [h₃])

end
end Trigap
