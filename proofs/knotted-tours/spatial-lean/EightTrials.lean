/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import FiniteAtoms
import Mathlib.GroupTheory.Perm.Fin

/-! # Uniform conditional trials in a random tour

A trial reads eight positions, four in block i and four in block m+i.
Reordering one trial is a bijection of full permutations that preserves
all earlier trial results. Averaging these bijections suffices to prove
the conditional lower bound. The success indicators may be dependent.
-/

open Finset Equiv FiniteAtoms

namespace EightTrials

noncomputable section

variable {n : ℕ}

private def index (i : Fin (n/8)) (j : Fin 8) : Fin n :=
  ⟨if j.val < 4 then 4*i.val + j.val else 4*(n/8 + i.val) + (j.val - 4),
    by split <;> omega⟩

private theorem index_eq {i k : Fin (n/8)} {x y : Fin 8}
    (h : index i x = index k y) : i = k ∧ x = y := by
  have e := congrArg Fin.val h
  simp only [index] at e
  split_ifs at e <;> omega

/-- The eight positions of the trial indexed by i. -/
def positions (i : Fin (n/8)) : Fin 8 ↪ Fin n :=
  ⟨index i, fun _ _ h => (index_eq h).2⟩

/-- The local tuple of distinct labels in the indicated ordering. -/
def labels (i : Fin (n/8)) (ω : Perm (Fin n)) : Fin 8 ↪ Fin n :=
  (positions i).trans ω.toEmbedding

private def shuffle (i : Fin (n/8)) (σ : Perm (Fin 8)) : Perm (Perm (Fin n)) :=
  Equiv.mulRight (σ.extendDomain (positions i).toEquivRange)

private theorem shuffled {i : Fin (n/8)} {σ : Perm (Fin 8)} {ω : Perm (Fin n)} :
    labels i (shuffle i σ ω) = σ.toEmbedding.trans (labels i ω) := by
  ext j : 1
  change ω (σ.extendDomain (positions i).toEquivRange (positions i j)) = ω (positions i (σ j))
  rw [Perm.extendDomain_apply_subtype _ _ (Set.mem_range_self j)]
  change ω (positions i (σ ((positions i).toEquivRange.symm ((positions i).toEquivRange j)))) = _
  rw [Equiv.symm_apply_apply]

private theorem not_shuffled {i k : Fin (n/8)} {σ : Perm (Fin 8)} {ω : Perm (Fin n)}
    (h : i ≠ k) : labels k (shuffle i σ ω) = labels k ω := by
  ext j : 1
  have hl : positions k j ∉ Set.range (positions i) := by
    rintro ⟨u,hu⟩
    exact h (index_eq hu).1
  change ω (σ.extendDomain (positions i).toEquivRange (positions k j)) = ω (positions k j)
  rw [Perm.extendDomain_apply_not_subtype _ _ hl]

/-- Cumulative number of successful trials, stopped after the final trial. -/
def count (good : (Fin 8 ↪ Fin n) → Bool) (t : ℕ) (ω : Perm (Fin n)) : ℕ :=
  ∑ i ∈ range t, if h : i < n/8 then (good (labels ⟨i,h⟩ ω)).toNat else 0

private theorem count_step (good : (Fin 8 ↪ Fin n) → Bool) (i : Fin (n/8))
    (ω : Perm (Fin n)) :
    count good (i.val+1) ω = count good i ω + (good (labels i ω)).toNat := by
  rw [count, sum_range_succ, dite_eq_left i.isLt]
  rfl

private theorem earlier (good : (Fin 8 ↪ Fin n) → Bool) (i : Fin (n/8))
    (σ : Perm (Fin 8)) (ω : Perm (Fin n)) :
    count good i (shuffle i σ ω) = count good i ω := by
  apply sum_congr rfl
  intro k hk
  have h := mem_range.mp hk
  have h' : k < n/8 := h.trans i.isLt
  rw [dite_eq_left h', dite_eq_left h', not_shuffled (show i ≠ ⟨k,h'⟩ by exact ne_of_gt h)]

variable {D : Type*} [Fintype D] {good : (Fin 8 ↪ Fin n) → Bool}

/-- Lower success fraction for every fixed input tuple under a given
family of local permutations. The family can have repeated members. -/
def LocalRate (good : (Fin 8 ↪ Fin n) → Bool) (R : D → Perm (Fin 8)) : Prop :=
  ∀ e : Fin 8 ↪ Fin n,
    rate.val * Fintype.card D ≤ (#{d | good ((R d).toEmbedding.trans e)} : ℝ)

/-- Permutation averaging transfers a pointwise bound to each stable event. -/
theorem average {Ω : Type*} [Fintype Ω] [Nonempty D]
    (T : D → Perm Ω) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B]
    (stable : ∀ d ω, A (T d ω) ↔ A ω)
    (freq : ∀ ω, rate.val * Fintype.card D ≤ (#{d | B (T d ω)} : ℝ)) :
    rate.val * (#{ω | A ω} : ℝ) ≤ (#{ω | A ω ∧ B ω} : ℝ) := by
  let f (ω : Ω) : ℝ := if A ω ∧ B ω then 1 else 0
  have bound (ω : Ω) :
      (if A ω then rate.val * Fintype.card D else 0) ≤ ∑ d, f (T d ω) := by
    by_cases h : A ω
    · simpa [f, stable, h] using freq ω
    · simp [f, stable, h]
  have eq (d : D) : ∑ ω, f (T d ω) = (#{ω | A ω ∧ B ω} : ℝ) := by
    rw [Equiv.sum_comp (T d) f]
    exact sum_boole _ _
  have h := sum_le_sum (s := univ) fun ω _ => bound ω
  rw [← sum_filter, sum_const, nsmul_eq_mul, sum_comm] at h
  simp only [eq, sum_const, card_univ, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := D)) : (0 : ℝ) < _)
  linarith

private theorem conditional [Nonempty D] {R : D → Perm (Fin 8)} (hr : LocalRate good R)
    (i : Fin (n/8)) (k : ℕ) :
    rate.val * (#{ω | count good i ω = k} : ℝ) ≤
      (#{ω | count good i ω = k ∧ k < count good (i.val+1) ω} : ℝ) := by
  have h : rate.val * (#{ω | count good i ω = k} : ℝ) ≤
      (#{ω | count good i ω = k ∧ good (labels i ω)} : ℝ) := by
    apply average (fun d => shuffle i (R d)) (fun ω => count good i ω = k)
      (fun ω => good (labels i ω))
    · intro d ω
      rw [earlier]
    intro ω
    simp only [shuffled]
    exact hr _
  refine h.trans (le_of_eq ?_)
  congr 2
  ext ω
  simp only [mem_filter, mem_univ, true_and, count_step]
  apply and_congr_right
  intro he
  rw [he]
  cases good (labels i ω) <;> simp

/-- The eight-vertex frequency estimate implies the exact conditional
hypothesis of the finite-atom argument for uniformly random permutations. -/
theorem trials [Nonempty D] {R : D → Perm (Fin 8)} (hr : LocalRate good R) :
    Trials (count good) (n/8) rate where
  initial ω := by simp [count]
  increasing t ht ω := by
    rw [count_step good ⟨t,ht⟩]
    exact Nat.le_add_right _ _
  success t ht k := by
    simp only [filter_filter]
    exact conditional hr ⟨t,ht⟩ k

/-- Specialization to all orderings of the eight labels. -/
theorem trials_of_orderings
    (h : ∀ e : Fin 8 ↪ Fin n, 6400 ≤ #{σ : Perm (Fin 8) | good (σ.toEmbedding.trans e)}) :
    Trials (count good) (n/8) rate := by
  apply trials (R := id)
  intro e
  simp only [id, Fintype.card_perm, Fintype.card_fin, rate]
  have he : (10/63:ℝ) * ↑(Nat.factorial 8) = 6400 := by norm_num [Nat.factorial]
  rw [he]
  exact_mod_cast h e

end

end EightTrials
