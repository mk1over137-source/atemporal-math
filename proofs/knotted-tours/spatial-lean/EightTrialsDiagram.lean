/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import EightTrialsNeighbors
import LinkParity

/-! # The eight-vertex trial from the diagram parity hypothesis

The actual row and column labels, the swap graph and the parity witnesses
use the same indexing. Every indexing assertion about the fixed eight
positions is checked by reduction in the kernel.
-/

open Finset TriangleRank LinkParity

namespace EightTrials

variable {n : ℕ}
    {C : Link (Fin n)} {D : Fin n → Fin n → ZMod 2} {W : Finset (Fin n) → Fin n → ZMod 2}
    {e : Fin 8 ↪ Fin n} {M : Split → Table}

/-- The mod-two link of two numbered faces of the eight sampled labels. -/
def bit (C : Link (Fin n)) (e : Fin 8 ↪ Fin n) (p : Triple × Triple) : ZMod 2 :=
  link C {e p.1.1,e p.1.2.1,e p.1.2.2} {e p.2.1,e p.2.2.1,e p.2.2.2}

theorem distinct_faces :
    ∀ c : Cell, let p := triangles c
      [p.1.1,p.1.2.1,p.1.2.2,p.2.1,p.2.2.1,p.2.2.2].Nodup := by
  decide +kernel

private theorem bit_eq (h : Diagram D W C) (c : Cell) (p : Triple × Triple)
    (he : samePair (triangles c) p) : bit C e (triangles c) = bit C e p := by
  rcases he with he|he
  · rw [he]
  have h' := (distinct_faces c).map e.injective
  rw [he] at h' ⊢
  exact h.2.symm h'

private theorem nonzero_partition (h : Diagram D W C) (e : Fin 8 ↪ Fin n) (t : Fin 28) :
    ∃ i, bit C e (partitions t i) ≠ 0 := by
  by_contra! hz
  have hcg := h.parity (e (sixOrder t 2)) (e (sixOrder t 3)) (e (sixOrder t 4))
    (e (sixOrder t 5)) (e (sixOrder t 6)) (e (sixOrder t 7))
    ((six_distinct t).map e.injective)
  let B (i : Fin 10) := bit C e (partitions t i)
  change (B 0 + B 1) + (B 2 + B 3) + (B 4 + B 5) + (B 6 + B 7 + B 8 + B 9) = 1 at hcg
  simp [B,hz] at hcg

/-- Link parity agreement of the oriented integer tables with the diagram. -/
def Agrees (C : Link (Fin n)) (e : Fin 8 ↪ Fin n) (M : Split → Table) : Prop :=
  ∀ c : Cell, M c.1 c.2.1 c.2.2 % 2 = 1 ↔ bit C e (triangles c) ≠ 0

private theorem preserve_odd (hd : Diagram D W C) (h : Agrees C e M) {c : Cell}
    (ho : M c.1 c.2.1 c.2.2 % 2 = 1) :
    M (other c).1 (other c).2.1 (other c).2.2 % 2 = 1 := by
  rw [h,← bit_eq hd c _ (other_faces c)]
  exact (h c).mp ho

private theorem find_witnesses (hd : Diagram D W C) (h : Agrees C e M) :
    ∃ f, ∀ z, let c := witness f z
      M c.1 c.2.1 c.2.2 % 2 = 1 := by
  choose f hf using nonzero_partition hd e
  refine ⟨f, ?_⟩
  rintro ⟨t,b⟩
  have ok : M (locate t (f t)).1 (locate t (f t)).2.1 (locate t (f t)).2.2 % 2 = 1 := by
    rw [h,bit_eq hd _ _ (locate_faces t (f t))]
    exact hf t
  cases b
  · exact ok
  exact preserve_odd hd h (c := locate t (f t)) ok

private def oddSlots (T : Table) : Finset (Fin 4 × Fin 4) :=
  {p | T p.1 p.2 % 2 = 1}

private theorem card_slots (T : Table) : (#(oddSlots T) : ℤ) = odds T := by
  simp only [oddSlots,card_filter,Fintype.sum_prod_type,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,odds]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> omega

private theorem odd_active {s : Split} {i j : Fin 4} (ho : M s i j % 2 = 1) : s ∈ active M := by
  rw [active,mem_filter,← card_slots]
  refine ⟨mem_univ _, ?_⟩
  have h : (oddSlots (M s)).Nonempty := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ho⟩⟩
  exact_mod_cast card_pos.mpr h

private theorem active_degree (hd : Diagram D W C) (h : Agrees C e M)
    (s : Split) (hs : s ∈ active M) :
    odds (M s) + 1 ≤ (#(active M ∩ neighbors s) : ℤ) := by
  let X := active M ∩ neighbors s
  have hmem : s ∈ X := mem_inter.mpr ⟨hs,self_mem s⟩
  have hle : #(oddSlots (M s)) ≤ #(X.erase s) := by
    apply card_le_card_of_injOn (fun p => (other (s,p)).1) _ (other_distinct s).injOn
    intro p hp
    have ho := preserve_odd hd h (c := (s,p)) (mem_filter.mp hp).2
    exact mem_erase.mpr ⟨other_ne (s,p),mem_inter.mpr ⟨odd_active ho,other_mem (s,p)⟩⟩
  rw [← card_slots]
  change _ ≤ (#X : ℤ)
  have aux := card_erase_add_one hmem
  omega

private theorem card_cells (M : Split → Table) :
    (#{c : Cell | M c.1 c.2.1 c.2.2 % 2 = 1} : ℤ) = ∑ s ∈ active M, odds (M s) := by
  have eq : ∑ s ∈ active M, odds (M s) = ∑ s, odds (M s) := by
    apply sum_subset (subset_univ _)
    intro s _ h
    simp only [active,mem_filter,mem_univ,true_and,not_lt] at h
    rw [← card_slots] at *
    omega
  rw [eq,card_filter,Fintype.sum_prod_type,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [← card_slots,oddSlots,card_filter]

private theorem active_mass (hd : Diagram D W C) (h : Agrees C e M) :
    56 ≤ ∑ s ∈ active M, odds (M s) := by
  obtain ⟨f,hf⟩ := find_witnesses hd h
  have hle : #(univ : Finset (Fin 28 × Bool)) ≤
      #{c : Cell | M c.1 c.2.1 c.2.2 % 2 = 1} :=
    card_le_card_of_injOn (witness f) (fun z _ => mem_filter.mpr ⟨mem_univ _,hf z⟩)
      (witness_injective f).injOn
  norm_num at hle
  rw [← card_cells]
  exact_mod_cast hle

theorem incidence (hd : Diagram D W C) (h : Agrees C e M) (hb : ∀ s, Balanced (M s)) :
    Incidence neighbors M :=
  ⟨hb,active_degree hd h,active_mass hd h⟩

end EightTrials
