/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import MinorMoment
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

/-! # Conditional means for uniform permutations -/

namespace ExchangeMinor

open Equiv Finset
open scoped BigOperators

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- All rearrangements of the positions in s. -/
def fixes (s : Finset α) : Finset (Perm α) :=
  univ.filter (fun π => ∀ i, i ∉ s → π i = i)

theorem fixed {s : Finset α} {π : Perm α} :
    π ∈ fixes s ↔ ∀ i, i ∉ s → π i = i := by simp [fixes]

theorem fixes_nonempty (s : Finset α) : (fixes s).Nonempty :=
  ⟨1, fixed.mpr fun _ _ => rfl⟩

variable {s t : Finset α} {π δ : Perm α}

theorem fixes_mul (hπ : π ∈ fixes s) (hδ : δ ∈ fixes s) : π * δ ∈ fixes s := by
  exact fixed.mpr fun j hj => by rw [Perm.mul_apply, fixed.mp hδ j hj, fixed.mp hπ j hj]

theorem fixes_inv (h : π ∈ fixes s) : π⁻¹ ∈ fixes s := by
  apply fixed.mpr
  intro i hi
  exact (Perm.eq_inv_iff_eq.mpr (fixed.mp h i hi)).symm

/-- Uniform conditional mean after revealing all positions outside s. -/
def mean (s : Finset α) (f : Perm α → ℝ) (x : Perm α) : ℝ :=
  𝔼 y ∈ fixes s, f (x*y)

theorem mean_invariant (h : δ ∈ fixes s) (f : Perm α → ℝ) (x : Perm α) :
    mean s f (x*δ) = mean s f x := by
  refine expect_equiv (Equiv.mulLeft δ) (fun i => ⟨fixes_mul h,fun hi => ?_⟩)
    (fun i _ => by simp [mul_assoc])
  have hu : δ * i ∈ fixes s := hi
  simpa using fixes_mul (fixes_inv h) hu

theorem iterated (h : s ⊆ t) (f : Perm α → ℝ) (x : Perm α) :
    mean t (mean s f) x = mean t f x := by
  unfold mean
  rw [expect_comm]
  refine (expect_congr (s := fixes s) rfl (g := fun _ => mean t f x) ?_).trans
    (expect_const (fixes_nonempty s) _)
  intro y hy
  have he : y ∈ fixes t := fixed.mpr fun i hi => fixed.mp hy i (mt (@h i) hi)
  refine expect_equiv (Equiv.mulRight y) (fun i => ⟨fun hi => fixes_mul hi he,fun hi => ?_⟩)
    (fun i _ => by simp [mul_assoc])
  have hu : i * y ∈ fixes t := hi
  simpa using fixes_mul hu (fixes_inv he)

theorem mean_empty (f : Perm α → ℝ) (x : Perm α) : mean ∅ f x = f x := by
  have he : fixes (∅ : Finset α) = {1} := by
    ext y
    rw [fixed, mem_singleton]
    constructor
    · intro h
      ext a
      exact h _ (notMem_empty a)
    · rintro rfl i _
      rfl
  simp [mean,he]

theorem mean_univ (f : Perm α → ℝ) (x : Perm α) : mean univ f x = 𝔼 y, f y := by
  have hu : fixes (univ : Finset α) = univ := by ext z; simp [fixed]
  rw [mean,hu]
  exact Fintype.expect_equiv (Equiv.mulLeft x) _ _ (fun _ => rfl)

private theorem reduce {a : α} (h : π ∈ fixes (insert a s)) :
    swap a (π a) * π ∈ fixes s := by
  apply fixed.mpr
  intro i hi
  by_cases he : i = a
  · subst i
    simp
  have hu := fixed.mp h i (by simp [hi,he])
  have hd : i ≠ π a := fun e => he (π.injective (hu.trans e))
  simp [hu,swap_apply_def,he,hd]

/-- A transposition between any prefix and suffix changes the statistic by
at most b. Prefix and suffix need not have disjoint support. -/
def SwapBound (f : Perm α → ℝ) (b : ℝ) : Prop :=
  ∀ x y : Perm α, ∀ i j, |f (x * swap i j * y) - f (x * y)| ≤ b

variable {f : Perm α → ℝ} {b : ℝ} {a : α}

theorem difference (h : SwapBound f b) (x : Perm α) (hπ : π ∈ fixes (insert a s)) :
    |mean s f (x*π) - mean s f x| ≤ b := by
  let u := swap a (π a)
  have e : mean s f (x*π) = mean s f (x*u) := by
    convert mean_invariant (reduce hπ) f (x*u) using 1
    simp [u,← mul_assoc]
  rw [e,mean,mean,← expect_sub_distrib,abs_le]
  exact ⟨le_expect (fixes_nonempty _) (fun i _ => (abs_le.mp (h x i _ _)).1),
    expect_le (fixes_nonempty _) (fun i _ => (abs_le.mp (h x i _ _)).2)⟩

theorem mean_range (h : SwapBound f b) (x : Perm α)
    (hπ : π ∈ fixes (insert a s)) (hδ : δ ∈ fixes (insert a s)) :
    |mean s f (x*π) - mean s f (x*δ)| ≤ b := by
  simpa [mul_assoc] using difference h (x*δ) (fixes_mul (fixes_inv hδ) hπ)

end
end ExchangeMinor
