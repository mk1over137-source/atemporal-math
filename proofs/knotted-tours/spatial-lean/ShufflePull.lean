/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleAssemble

/-! # Restricting the Gauss sum to the four roles -/
open Function CassonGauss
namespace ShuffleCS
noncomputable section
variable {A B C D ι : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [LinearOrder ι]
variable (e : (A ⊕ B ⊕ C ⊕ D) ↪ ι) (x : ι → Bool)

/-- Positions in the four groups, listed by role before sorting in traversal order. -/
def positions (i : A) (j : B) (k : C) (l : D) : List ι :=
  [e (.inl i), e (.inr (.inl j)), e (.inr (.inr (.inl k))), e (.inr (.inr (.inr l)))]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [LinearOrder ι] in
theorem positions_nodup (i : A) (j : B) (k : C) (l : D) :
    (positions e i j k l).Nodup := by
  simp [positions,e.injective.eq_iff]

theorem restriction (f : Exchange.Cube ι) (i : A) (j : B) (k : C) (l : D)
    (a : A → Bool) (b : B → Bool) (c : C → Bool) (d : D → Bool) :
    delta (edge l d) (delta (edge k c) (delta (edge j b) (delta (edge i a)
      (fun x₁ x₂ x₃ x₄ => f (assemble e x x₁ x₂ x₃ x₄))))) =
      Exchange.diff (positions e i j k l) f (assemble e x a b c d) := by
  simp only [positions,Exchange.diff,Exchange.delta,delta,edge,LinearMap.comp_apply,
    LinearMap.id_apply,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,assemble_a,assemble_b,
    assemble_c,assemble_d]

variable [Fintype ι]

theorem of_ordered {R : Exchange.Cube ι} {X Y : ι → ι → Bool → Bool → ℝ}
    (hR : Short R) (K : A → B → C → D → ℝ)
    (h : ∀ i j k l, ∃ q : Quad ι, (positions e i j k l).toFinset = slots q ∧
      CassonGauss.mixed (X (q 0) (q 2)) * CassonGauss.mixed (Y (q 1) (q 3)) = K i j k l) :
    Entries (fun a b c d => (R + ordered X Y) (assemble e x a b c d)) K := by
  intro i j k l a b c d
  obtain ⟨q,hq,hval⟩ := h i j k l
  rw [restriction, fourth_any hR q _ (positions_nodup _ _ _ _ _) hq]
  exact hval

end
end ShuffleCS
