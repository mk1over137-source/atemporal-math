/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import ObservableValue
import LatticeMixVertex
import LatticePeak

/-! # Obtaining a large integer atom from a quadratic-scale window

A uniform bound on the second moment of a straight tour will place half
of its mass in a fixed window. The window, unlike the largest atom, can
then be averaged over the vertex sample.
-/

open PlaneNull TourObservable Equiv MeasureTheory LatticeLimit
open scoped BigOperators

namespace StraightTour

noncomputable section

/-- The second-moment estimate required only on finite deterministic
vertex lists and their uniform reorders. -/
def Second (B : ℝ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ x : Fin n → Point,
    (𝔼 ω : Perm (Fin n), (arrows (x ∘ ω) : ℝ)^2) ≤ B * (n:ℝ)^4

/-- Symmetric integer window of radius R times the square of the size. -/
def window (R : ℝ) (n : ℕ) : Finset ℤ :=
  Finset.Icc (-⌊R * (n:ℝ)^2⌋) ⌊R * (n:ℝ)^2⌋

variable {n : ℕ} {R : ℝ} {μ : ProbabilityMeasure ℤ}

private theorem window_mem (i : ℤ) :
    i ∈ window R n ↔ |(i:ℝ)| ≤ R * (n:ℝ)^2 := by
  rw [window,Finset.mem_Icc,← Int.cast_abs,← Int.le_floor,abs_le]

private theorem window_card (hR : 0 ≤ R) (hn : 0 < n) :
    ((window R n).card : ℝ) ≤ (2*R+1) * (n:ℝ)^2 := by
  have ha : 0 ≤ ⌊R * (n:ℝ)^2⌋ := Int.floor_nonneg.mpr (by positivity)
  have hb : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [window,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (R * (n:ℝ)^2),one_le_pow₀ hb (n := 2)]

/-- Some individual integer in the window carries the required mass. -/
theorem window_atom (hR : 0 ≤ R) (hn : 0 < n)
    (hm : 1/2 ≤ (μ : Measure ℤ).real (window R n)) :
    ∃ k ∈ window R n, (1 / (2*(2*R+1))) / (n:ℝ)^2 ≤ atom μ k := by
  have hn' : (window R n).Nonempty := ⟨0,window_mem _ |>.mpr (by simp; positivity)⟩
  rw [finset_mass] at hm
  apply Finset.exists_le_of_sum_le hn'
  refine le_trans ?_ hm
  rw [Finset.sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (window_card hR hn) (by positivity))
  have he : 0 < 2*R+1 := by positivity
  apply le_of_eq
  field_simp

theorem window_largest (hR : 0 ≤ R) (hn : 0 < n)
    (hm : 1/2 ≤ (μ : Measure ℤ).real (window R n)) :
    (1 / (2*(2*R+1))) / (n:ℝ)^2 ≤ largest μ := by
  obtain ⟨k,_,hk⟩ := window_atom hR hn hm
  apply hk.trans (le_ciSup _ k)
  refine ⟨1,?_⟩
  rintro _ ⟨i,rfl⟩
  exact measureReal_le_one

/-- Markov's inequality applied to the square at the window boundary. -/
theorem moment_window (hR : 0 < R) (hn : 0 < n)
    (hi : Integrable (fun k : ℤ => (k:ℝ)^2) (μ : Measure ℤ))
    (hm : (∫ k : ℤ, (k:ℝ)^2 ∂(μ : Measure ℤ)) ≤ (R * (n:ℝ)^2)^2 / 2) :
    1/2 ≤ (μ : Measure ℤ).real (window R n) := by
  let t := R * (n:ℝ)^2
  have inc : ((window R n : Finset ℤ) : Set ℤ)ᶜ ⊆ {k : ℤ | t^2 ≤ (k:ℝ)^2} := by
    intro i hi'
    rw [Set.mem_compl_iff,Finset.mem_coe,window_mem,not_le] at hi'
    exact (pow_le_pow_left₀ (by positivity) hi'.le 2).trans_eq (sq_abs _)
  have ht : 0 < t^2 := by unfold t; positivity
  have hb : (μ : Measure ℤ).real ((window R n : Finset ℤ) : Set ℤ)ᶜ ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ ht
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono inc) ht.le) ?_
    rw [mul_one_div]
    exact (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun k : ℤ => sq_nonneg (k:ℝ)) hi _).trans hm
  rw [measureReal_compl (Finset.measurableSet _),probReal_univ] at hb
  linarith

end
end StraightTour
