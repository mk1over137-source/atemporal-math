/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShufflePairPerm

/-! # Actual consecutive slots and traversal order -/

namespace ShuffleCS
open Equiv Finset Trigap
open scoped BigOperators
noncomputable section
variable {L k n : ℕ}

/-- Put all selected lists in the initial segment of the shuffle,
consecutive by group, then by role, then by position within a list. -/
def slots (h : L*3*k ≤ n) : Fin 3 × Fin L × Fin k ↪ Fin n where
  toFun x := Fin.castLEEmb h (finProdFinEquiv (finProdFinEquiv (x.2.1,x.1),x.2.2))
  inj' := by
    rintro ⟨r,i,a⟩ ⟨u,j,b⟩ h'
    have hv := finProdFinEquiv.injective ((Fin.castLEEmb h).injective h')
    simp only [Prod.mk.injEq,Equiv.apply_eq_iff_eq] at hv
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hv
    rfl

theorem slots_val (h : L*3*k ≤ n) (r : Fin 3) (i : Fin L) (a : Fin k) :
    (slots h (r,i,a)).val = a.val + k * (r.val + 3 * i.val) :=
  rfl

theorem slots_mem (h : L*3*k ≤ n) (x : Fin n) : x ∈ Set.range (slots h) ↔ x.val < L*3*k := by
  constructor
  · rintro ⟨⟨r,i,a⟩,rfl⟩
    exact (finProdFinEquiv (finProdFinEquiv (i,r),a)).isLt
  · intro hx
    obtain ⟨⟨y,a⟩,hy⟩ := (@finProdFinEquiv (L*3) k).surjective ⟨x,hx⟩
    obtain ⟨⟨i,r⟩,rfl⟩ := (@finProdFinEquiv L 3).surjective y
    have hv := congrArg Fin.val hy
    exact ⟨(r,i,a),Fin.ext hv⟩

private theorem flat_lt {m : ℕ} (a b : Fin k) {i j : Fin m} (h : i < j) :
    a.val + k * i.val < b.val + k * j.val := by
  have hij : i.val + 1 ≤ j.val := h
  have hmul := Nat.mul_le_mul_left k hij
  rw [Nat.mul_add,Nat.mul_one] at hmul
  omega

theorem slots_lt (h : L*3*k ≤ n) (r u : Fin 3) (i j : Fin L) (a b : Fin k)
    (hij : i < j ∨ (i = j ∧ r < u)) :
    slots h (r,i,a) < slots h (u,j,b) := by
  refine flat_lt a b (i := finProdFinEquiv (i,r)) (j := finProdFinEquiv (j,u)) ?_
  rcases hij with hi | ⟨rfl,hr⟩
  · exact flat_lt r u hi
  · exact Nat.add_lt_add_right hr (3*i.val)

theorem slots_lt_iff (h : L*3*k ≤ n) {r u : Fin 3} (hr : r ≠ u)
    (i j : Fin L) (a b : Fin k) :
    slots h (r,i,a) < slots h (u,j,b) ↔ i < j ∨ (i = j ∧ r < u) := by
  refine ⟨fun hlt => ?_,slots_lt h r u i j a b⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Or.inl hij
  · refine Or.inr ⟨rfl,?_⟩
    rcases hr.lt_or_gt with hru | hur
    · exact hru
    · exact (not_lt.mpr (slots_lt h u r i i b a (.inr ⟨rfl,hur⟩)).le hlt).elim
  · exact (not_lt.mpr (slots_lt h u r j i b a (.inl hji)).le hlt).elim

/-- For any two selected roles the numerical slot order after both
switches is exactly the comparison used in the crossing products. -/
theorem slot_lt_iff (h : L*3*k ≤ n) (s t : Fin L → Bool) {r u : Fin 3}
    (hr : r ≠ u) (i j : Fin L) (a b : Fin k) :
    slotPerm (slots h) s t (slots h (r,i,a)) < slotPerm (slots h) s t (slots h (u,j,b)) ↔
    earlier s t i j r u := by
  rw [slotPerm_apply,slotPerm_apply,earlier]
  by_cases hij : i = j
  · subst j
    rw [slots_lt_iff h ((listPerm _ _).injective.ne hr),Fin.lt_def (a := listPerm _ _ _),
      listPerm_val,listPerm_val]
  · rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact iff_of_true (slots_lt h _ _ _ _ _ _ (.inl hlt)) (Or.inl hlt)
    · exact iff_of_false (not_lt.mpr (slots_lt h _ _ _ _ _ _ (.inl hlt)).le)
        (by simp [hij,hlt.not_gt])

end
end ShuffleCS
