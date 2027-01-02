/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularFourier

@[expose] public section

/-!
# Counting Taylor tails and off-diagonal Fourier pairs
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

/-- Remainder after the terms through k. -/
def rem (x : ℕ → ℂ) (k : ℕ) := ∑' j, x (j + (k+1))

theorem shifted_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : ℕ → E) (j : ℕ) :
    (∑' k, if j ≤ k then f k else 0) = ∑' k, f (k + j) := by
  have hi : Function.Injective fun k : ℕ => k + j := fun _ _ h => Nat.add_right_cancel h
  rw [← hi.tsum_eq]
  · simp
  intro k hk
  have hj : j ≤ k := by
    by_contra h
    exact hk (ite_eq_right h)
  exact ⟨k-j, Nat.sub_add_cancel hj⟩

variable {x : ℕ → ℂ}

private theorem below (x : ℕ → ℂ) (m : ℕ) :
    (∑' k : ℕ, if k < m then x m else 0) = (m : ℂ) * x m := by
  rw [tsum_eq_sum (s := Finset.range m) (fun _ h => ite_eq_right (mt Finset.mem_range.mpr h))]
  rw [Finset.sum_congr rfl (g := fun _ => x m) (fun _ h => ite_eq_left (Finset.mem_range.mp h))]
  simp

/-- Count the frequency multiplicity with absolute summability. -/
theorem rem_sum (hd : Summable fun j : ℕ => (j : ℝ) * ‖x j‖) :
    HasSum (rem x) (∑' j : ℕ, (j : ℂ) * x j) := by
  let f := fun j k : ℕ => if k < j then x j else 0
  have hs : Summable (Function.uncurry f) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr
    have hz (j k : ℕ) (h : k ∉ Finset.range j) : ‖f j k‖ = 0 := by
      rw [show f j k = 0 from ite_eq_right (mt Finset.mem_range.mpr h), norm_zero]
    refine ⟨fun j => summable_of_ne_finset_zero (hz j), hd.congr fun j => ?_⟩
    change _ = ∑' y, ‖f j y‖
    rw [tsum_eq_sum (hz j)]
    unfold f
    rw [Finset.sum_congr rfl (g := fun _ => ‖x j‖)
      (fun _ h => by rw [ite_eq_left (Finset.mem_range.mp h)])]
    simp
  have he (k : ℕ) : (∑' j, f j k) = rem x k := shifted_sum x (k+1)
  apply (hs.prod_symm.prod.congr he).hasSum_iff.mpr
  simp_rw [← he, hs.tsum_comm]
  exact tsum_congr fun j => below x j

private theorem rem_shift (hd : Summable fun j : ℕ => (j : ℝ) * ‖x j‖) (j : ℕ) :
    (∑' k, rem x (k+j)) = ∑' k : ℕ, ((k+1 : ℕ) : ℂ) * x (j+(k+1)) := by
  let y := fun k => x (j+k)
  have hy : Summable fun k : ℕ => (k : ℝ) * ‖y k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
      ((summable_nat_add_iff j).mpr hd)
    intro k
    unfold y
    rw [Nat.add_comm k j]
    exact mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _)
  have he (k : ℕ) : rem x (k+j) = rem y k := by
    unfold rem y
    exact tsum_congr fun l => congrArg x (by omega)
  simp_rw [he]
  have h := (rem_sum hy).tsum_eq
  have hm : Summable (fun k : ℕ => (k : ℂ) * y k) :=
    Summable.of_norm (by simpa [norm_mul] using hy)
  rw [h, ← hm.sum_add_tsum_nat_add 1]
  simp [y]

/-- The prefix-tail pairing at a given cutoff. -/
def crossed (x : ℕ → ℂ) (k : ℕ) := conj (∑ j ∈ Finset.range (k+1), x j) * rem x k

private theorem crossed_row (hx : Summable fun k => ‖x k‖)
    (hd : Summable fun j : ℕ => (j : ℝ) * ‖x j‖) :
    HasSum (crossed x) (∑' j, conj (x j) * ∑' k : ℕ, ((k+1 : ℕ) : ℂ) * x (j+(k+1))) := by
  let f (j k : ℕ) := if j ≤ k then conj (x j) * rem x k else 0
  have h := hx.mul_of_nonneg (rem_sum hd).summable.norm (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)
  have hf : Summable (Function.uncurry f) := by
    refine Summable.of_norm_bounded h ?_
    rintro ⟨j,k⟩
    change ‖f j k‖ ≤ _
    unfold f
    split
    · simp
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have he (k : ℕ) : (∑' j, f j k) = crossed x k := by
    rw [tsum_eq_sum (s := Finset.range (k+1)) (fun j hj => ite_eq_right (by
      simp only [Finset.mem_range] at hj; omega)), crossed, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  apply (hf.prod_symm.prod.congr he).hasSum_iff.mpr
  simp_rw [← he, hf.tsum_comm]
  refine tsum_congr fun j => ?_
  unfold f
  rw [shifted_sum, tsum_mul_left, rem_shift hd]

/-- One copy for each cutoff separating two frequencies. -/
theorem crossed_sum (hx : Summable fun k => ‖x k‖)
    (hd : Summable fun j : ℕ => (j : ℝ) * ‖x j‖)
    {c : ℕ → ℂ} (hc : ∀ k, HasSum (fun j => conj (x j) * x (j+(k+1))) (c k)) :
    HasSum (crossed x) (∑' k : ℕ, ((k+1 : ℕ) : ℂ) * c k) := by
  let f (j k : ℕ) := conj (x j) * (((k+1 : ℕ) : ℂ) * x (j+(k+1)))
  have hi : Function.Injective (fun r : ℕ × ℕ => (r.1, r.1+(r.2+1))) := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp only [Prod.mk.injEq]
    omega
  have hf : Summable (Function.uncurry f) := by
    have h := hx.mul_of_nonneg hd (fun _ => norm_nonneg _) (fun _ => by positivity)
    refine Summable.of_norm_bounded (h.comp_injective hi) ?_
    rintro ⟨j,k⟩
    change ‖f j k‖ ≤ ‖x j‖ * (↑(j+(k+1)) * ‖x (j+(k+1))‖)
    unfold f
    rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_left _ _)) (norm_nonneg _)) (norm_nonneg _)
  have h := crossed_row hx hd
  rw [h.summable.hasSum_iff, h.tsum_eq]
  conv_lhs => arg 1; ext j; rw [← tsum_mul_left]
  change (∑' j, ∑' k, f j k) = _
  rw [← hf.tsum_comm]
  refine tsum_congr fun k => ?_
  rw [← (hc k).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun j => mul_left_comm _ _ _

end Thermal.Angle
