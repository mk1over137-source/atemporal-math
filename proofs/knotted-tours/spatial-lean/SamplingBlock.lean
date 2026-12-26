/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import SamplingPermutation

/-! # Sampling consecutive four-vertex records

The full permutation is uniform on n labels. There are floor(n/4) records.
Each record consists of the first vertex, the unordered middle pair, and the
last vertex. Unused labels at the tail play no role in the tests. -/

namespace BlockSampling
open Equiv Finset
noncomputable section

variable {n d : ℕ}

/-- Index of the j-th vertex in the i-th consecutive quadruple. -/
def slot (i : Fin (n/4)) (j : Fin 4) : Fin n := ⟨4*i.val + j.val, by omega⟩

/-- A block with the order of its two middle vertices hidden. -/
abbrev Record (n : ℕ) := Fin n × Finset (Fin n) × Fin n

/-- The visible data of one block. -/
def record (σ : Perm (Fin n)) (i : Fin (n/4)) : Record n :=
  (σ (slot i 0), {σ (slot i 1), σ (slot i 2)}, σ (slot i 3))

/-- Positions looked at by a set of blocks. -/
def slots (n : ℕ) (s : Finset (Fin (n/4))) : Finset (Fin n) :=
  s.biUnion fun i => univ.image (slot i)

theorem slots_card {s : Finset (Fin (n/4))} (hs : s ∈ choices (n/4) d) :
    (slots n s).card ≤ 4*d := by
  unfold slots
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun i _ => card_image_le (f := slot (n := n) i))).trans
  simp [mem_choices.mp hs,Nat.mul_comm]

theorem slots_disjoint {s t : Finset (Fin (n/4))} (h : Disjoint s t) :
    Disjoint (slots n s) (slots n t) := by
  rw [slots,slots,disjoint_biUnion_left]
  intro i hi
  rw [disjoint_biUnion_right]
  intro j hj
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨k,_,rfl⟩ := mem_image.mp ha
  obtain ⟨l,_,he⟩ := mem_image.mp hb
  have hv := congrArg Fin.val he
  simp only [slot] at hv
  exact disjoint_iff_ne.mp h i hi j hj (Fin.ext (by omega))

variable (A : (s : Finset (Fin (n/4))) → Set (s → Record n))

/-- A property of the records in the indicated subset only. -/
def blockEvent (s : Finset (Fin (n/4))) : Set (Perm (Fin n)) :=
  {σ | (fun i : s => record σ i) ∈ A s}

theorem reads_blocks (s : Finset (Fin (n/4))) :
    Reads (slots n s) ((blockEvent A s).indicator 1) := by
  classical
  intro σ τ h
  have he : (fun i : s => record σ i) = (fun i : s => record τ i) := by
    funext i
    have eq (j : Fin 4) : σ (slot i.val j) = τ (slot i.val j) :=
      h _ (mem_biUnion.mpr ⟨i.val,i.property,mem_image_of_mem _ (mem_univ j)⟩)
    simp only [record,eq]
  simp only [Set.indicator_apply,blockEvent,Set.mem_ofPred_eq,he,Pi.one_apply]

/-- Finite form of the block part of the sampling lemma, with the collision
and overlapping-subset terms kept separate. -/
theorem block_sampling_exact {ρ : ℝ} (hρ : 0 < ρ)
    (hl : ∀ s ∈ choices (n/4) d, ρ ≤ uniform (blockEvent A s)) :
    uniform {σ | successes d (blockEvent A) σ < ρ/2 * (n/4).choose d} ≤
      4 * (((4*d : ℕ):ℝ)^2/n + (d:ℝ)^2/((n/4 : ℕ):ℝ)) / ρ^2 :=
  permutation_sampling _ (slots n) (fun _ h => slots_card h)
    (fun _ _ _ _ h => slots_disjoint h) (fun s _ => reads_blocks A s) hρ hl

/-- The exceptional probability is at most 20 d²/(ρ² floor(n/4)). -/
theorem block_sampling {ρ : ℝ} (hρ : 0 < ρ)
    (hl : ∀ s ∈ choices (n/4) d, ρ ≤ uniform (blockEvent A s)) :
    uniform {σ | successes d (blockEvent A) σ < ρ/2 * (n/4).choose d} ≤
      (20 * (d:ℝ)^2 / ρ^2) / ((n/4 : ℕ):ℝ) := by
  by_cases hn : n/4 = 0
  · by_cases hd : d = 0
    · simpa [hd] using block_sampling_exact A hρ hl
    have hc : (n/4).choose d = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have he : choices (n/4) d = ∅ := card_eq_zero.mp ((choices_card _ _).trans hc)
    simp only [successes,he,sum_empty,hc,Nat.cast_zero,mul_zero,lt_self_iff_false,
      Set.ofPred_false,uniform_count]
    simp [hn]
  apply (block_sampling_exact A hρ hl).trans
  have hN : (0:ℝ) < ((n/4 : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have h₀ : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h₁ : 4*((n/4 : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 4
  push_cast
  field_simp
  linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (d:ℝ))]

end
end BlockSampling
