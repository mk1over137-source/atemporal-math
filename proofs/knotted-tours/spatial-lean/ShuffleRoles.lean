/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShufflePairBits
import ShuffleAssemble

/-! # Active slots and the fixed background in the uniform experiment -/

namespace ShuffleCS
open Function Equiv
noncomputable section
variable {I A : Type*} {n N : ℕ}

/-- Tag the first three active coordinates by their roles, keeping final
coordinates in a separate summand. -/
def roleTag :
    ((I × A) ⊕ (I × A) ⊕ (I × A) ⊕ Fin N) ↪ (Fin 3 × I × A) ⊕ Fin N where
  toFun := Sum.elim (fun a => Sum.inl (0,a)) (Sum.elim (fun b => Sum.inl (1,b))
    (Sum.elim (fun c => Sum.inl (2,c)) Sum.inr))
  inj' := by
    rintro (a | a | a | a) (b | b | b | b) <;> simp

variable (e : Fin 3 × I × A ↪ Fin n) (s t : I → Bool)

/-- Location of each initial role in the full ordered vector of n+N bits. -/
def roleSlot :
    ((I × A) ⊕ (I × A) ⊕ (I × A) ⊕ Fin N) ↪ Fin (n + N) :=
  roleTag.trans (((e.trans (slotPerm e s t).toEmbedding).sumMap
    (Embedding.refl (Fin N))).trans finSumFinEquiv.toEmbedding)

private theorem outside_role {i : Fin n} (hi : i ∉ Set.range e) :
    ¬ ∃ z, roleSlot e s t z = (slotPerm e s t i).castAdd N := by
  rintro ⟨z,h⟩
  apply hi
  unfold roleSlot at h
  have hz := finSumFinEquiv.injective (h.trans
    (finSumFinEquiv_apply_left (slotPerm e s t i)).symm)
  change Sum.map (fun y => slotPerm e s t (e y)) id (roleTag z) = Sum.inl _ at hz
  cases he : roleTag z with
  | inl y =>
    rw [he] at hz
    exact ⟨y,(slotPerm e s t).injective (Sum.inl.inj hz)⟩
  | inr y =>
    rw [he] at hz
    contradiction

/-- All four arrays act on disjoint coordinates. The background depends
only on the unused bits and thus works for every choice of the arrays. -/
theorem role_bits (ω : Perm (Fin n) × Unused e) :
    ∃ x : Fin (n+N) → Bool, ∀ (a b c : I × A → Bool) (d : Fin N → Bool),
      let w := experiment e ω (curry a,curry b,curry c,d,s,t)
      Fin.append w.2.1 w.2.2 = assemble (roleSlot e s t) x a b c d := by
  classical
  let y (i : Fin n) := if hi : i ∉ Set.range e then ω.2 ⟨i,hi⟩ else false
  let x := Fin.append y (fun _ : Fin N => false)
  refine ⟨x,?_⟩
  intro a b c d
  let v := (curry a,curry b,curry c,d,s,t)
  let w := experiment e ω v
  have hu := experiment_bits e ω v
  rw [unpack_apply] at hu
  simp only [Prod.mk.injEq] at hu
  have hslot (z) : assemble (roleSlot e s t) x a b c d (roleSlot e s t z) =
      Sum.elim a (Sum.elim b (Sum.elim c d)) z :=
    (roleSlot e s t).injective.extend_apply _ _ _
  funext j
  refine Fin.addCases (fun i => ?_) (fun q => ?_) j
  · obtain ⟨i,rfl⟩ := (slotPerm e s t).surjective i
    rw [Fin.append_left]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨⟨r,z⟩,rfl⟩ := hi
      fin_cases r
      · exact (congrFun (congrFun hu.2.1 z.1) z.2).trans (hslot (.inl z)).symm
      · exact (congrFun (congrFun hu.2.2.1 z.1) z.2).trans (hslot (.inr (.inl z))).symm
      · exact (congrFun (congrFun hu.2.2.2 z.1) z.2).trans (hslot (.inr (.inr (.inl z)))).symm
    · rw [assemble,Function.extend_apply' _ _ _ (outside_role e s t hi)]
      change w.2.1 _ = Fin.append y _ _
      rw [Fin.append_left]
      have hy : y (slotPerm e s t i) = ω.2 ⟨i,hi⟩ := by
        rw [slotPerm_outside e s t hi]
        exact dite_eq_left hi
      exact (congrFun hu.1 ⟨i,hi⟩).trans hy.symm
  · rw [Fin.append_right]
    exact (hslot (.inr (.inr (.inr q)))).symm

end
end ShuffleCS
