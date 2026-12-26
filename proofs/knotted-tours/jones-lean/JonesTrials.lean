/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import JonesWindows
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# A counting argument for one window trial

A family of permutations takes each outcome still in a stage to a successful
outcome under at least one choice of permutation. The inverse images therefore
cover the stage. Distinct choices need not have disjoint inverse images.
-/

open Finset

namespace JonesBounds

/-- The local switching condition for the window lemma. A single family must
serve the whole trial. The index of a successful switch may depend on the
outcome. The sets at the ends of the stages cover the failure event. -/
def Switches {Ω : Type*} (n m R : ℕ) (bad : Ω → Prop) : Prop :=
  ∃ H : Fin (m * R) → ℕ → Finset Ω,
    (∀ i t, t < n / (8 * m * R) / 2 →
      H i (t + 1) ⊆ H i t ∧
      ∃ σ : (Fin 8 → Fin (12 * (2 * m + R) + 24)) → Equiv.Perm Ω,
        ∀ x ∈ H i t, ∃ u, σ u x ∈ H i t ∧ σ u x ∉ H i (t + 1)) ∧
    ∀ ω, bad ω → ∃ i, ω ∈ H i (n / (8 * m * R) / 2)

/-- If each element of a finite set can be switched into a target set,
the number of switches times the target size bounds the source size. -/
theorem card_le_switches {Ω U : Type*} [Fintype U] (σ : U → Equiv.Perm Ω)
    {A D : Finset Ω} (hit : ∀ x ∈ A, ∃ u, σ u x ∈ D) :
    #A ≤ Fintype.card U * #D := by
  classical
  let pre (u : U) := D.map (σ u).symm.toEmbedding
  have cover : A ⊆ univ.biUnion pre := by
    intro x hx
    obtain ⟨u, hu⟩ := hit x hx
    exact mem_biUnion.mpr ⟨u, mem_univ _, mem_map.mpr
      ⟨σ u x, hu, (σ u).symm_apply_apply x⟩⟩
  exact (card_le_card cover).trans
    (card_biUnion_le_card_mul univ pre #D fun _ _ => (card_map _).le)

/-- Local switches force the contraction at each step of the window history. -/
theorem switches_history {Ω : Type*} {n m R : ℕ} {bad : Ω → Prop}
    (h : Switches n m R bad) : WindowHistory n m R bad := by
  classical
  obtain ⟨H, hstep, hbad⟩ := h
  refine ⟨H, ?_, hbad⟩
  intro i t ht
  obtain ⟨hsub, σ, hit⟩ := hstep i t ht
  let D := H i t \ H i (t + 1)
  have hcount : #(H i t) ≤ (12 * (2 * m + R) + 24) ^ 8 * #D := by
    have hc := card_le_switches σ (A := H i t) (D := D) (by
      intro x hx
      obtain ⟨u, hu⟩ := hit x hx
      exact ⟨u, mem_sdiff.mpr hu⟩)
    simpa using hc
  have hcount' : (#(H i t) : ℝ) ≤ (12 * (2 * (m : ℝ) + R) + 24) ^ 8 * #D := by
    exact_mod_cast hcount
  have hsplit : (#D : ℝ) + #(H i (t + 1)) = #(H i t) := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  rw [sub_mul, one_mul, one_div, ← div_eq_inv_mul]
  have hfrac := (div_le_iff₀' (by positivity : (0 : ℝ) < (12 * (2 * (m : ℝ) + R) + 24) ^ 8)).mpr
    hcount'
  linarith

end JonesBounds
