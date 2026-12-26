/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleEntries
import ShuffleBackground

/-! # Restrict a Boolean observable to four disjoint lists of active coordinates -/
open Function
namespace ShuffleCS
noncomputable section
variable {A B C D ι : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [LinearOrder ι]

/-- One global bit vector, with four disjoint groups and a background on unused slots. -/
def assemble (e : (A ⊕ B ⊕ C ⊕ D) ↪ ι) (x : ι → Bool)
    (a : A → Bool) (b : B → Bool) (c : C → Bool) (d : D → Bool) : ι → Bool :=
  Function.extend e (Sum.elim a (Sum.elim b (Sum.elim c d))) x

private theorem extend_update {E : Type*} [DecidableEq E] (e : E ↪ ι)
    (x : ι → Bool) (f g : E → Bool) (i : E) (v : Bool) (h : ∀ j, g j = if j = i then v else f j) :
    Function.extend e g x = update (Function.extend e f x) (e i) v := by
  funext k
  by_cases hk : ∃ j, e j = k
  · obtain ⟨j,rfl⟩ := hk
    rw [e.injective.extend_apply,update_apply,e.injective.extend_apply,h]
    simp [e.injective.eq_iff]
  have hn : k ≠ e i := fun h => hk ⟨i,h.symm⟩
  simp [Function.extend,hk,hn]

variable (e : (A ⊕ B ⊕ C ⊕ D) ↪ ι) (x : ι → Bool)

theorem assemble_a (a : A → Bool) (b : B → Bool) (c : C → Bool) (d : D → Bool)
    (i : A) (v : Bool) :
    assemble e x (update a i v) b c d =
      update (assemble e x a b c d) (e (Sum.inl i)) v := by
  apply extend_update
  rintro (j | j | j | j) <;> simp only [Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,
    update_apply,reduceCtorEq,↓reduceIte]

theorem assemble_b (a : A → Bool) (b : B → Bool) (c : C → Bool) (d : D → Bool)
    (i : B) (v : Bool) :
    assemble e x a (update b i v) c d =
      update (assemble e x a b c d) (e (Sum.inr (Sum.inl i))) v := by
  apply extend_update
  rintro (j | j | j | j) <;> simp only [Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,
    Sum.inr.injEq,update_apply,reduceCtorEq,↓reduceIte]

theorem assemble_c (a : A → Bool) (b : B → Bool) (c : C → Bool) (d : D → Bool)
    (i : C) (v : Bool) :
    assemble e x a b (update c i v) d =
      update (assemble e x a b c d) (e (Sum.inr (Sum.inr (Sum.inl i)))) v := by
  apply extend_update
  rintro (j | j | j | j) <;> simp only [Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,
    Sum.inr.injEq,update_apply,reduceCtorEq,↓reduceIte]

theorem assemble_d (a : A → Bool) (b : B → Bool) (c : C → Bool) (d : D → Bool)
    (i : D) (v : Bool) :
    assemble e x a b c (update d i v) =
      update (assemble e x a b c d) (e (Sum.inr (Sum.inr (Sum.inr i)))) v := by
  apply extend_update
  rintro (j | j | j | j) <;> simp only [Sum.elim_inl,Sum.elim_inr,
    Sum.inr.injEq,update_apply,reduceCtorEq,↓reduceIte]

end
end ShuffleCS
