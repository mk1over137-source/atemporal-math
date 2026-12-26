/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleLocal
import ShufflePairEntries

/-! # The order estimate applied to a two-arrow expansion -/

open Function Equiv Finset Trigap
open scoped BigOperators
namespace ShuffleCS
noncomputable section

theorem ArrowExpansion.opposites {n N L k : ℕ} {F : Experiment n (Fin N) → ℝ}
    {B : ℕ} {u : Fin (n+N) ↪o Fin B} {X Y : PairData B} (hF : ArrowExpansion u F X Y)
    (h : L*3*k ≤ n) (ω : Perm (Fin n) × Unused (slots h)) :
    Opposites (slots h) ω.1 (across (active u X)) (finalPair (active u Y))
      (fun x => F (experiment (slots h) ω x)) := by
  intro s t
  obtain ⟨R,hR,he⟩ := hF (arrange (slots h) s t ω.1)
  obtain ⟨x,hx⟩ := role_bits (N := N) (slots h) s t ω
  let σ := spread u (arrange (slots h) s t ω.1)
  have eq : (fun a b c d => F (experiment (slots h) ω (curry a,curry b,curry c,d,s,t))) =
      fun a b c d => (R + CassonGauss.ordered (fun i j => X (σ i) (σ j))
        (fun i j => Y (σ i) (σ j))) (pad u (assemble (roleSlot (slots h) s t) x a b c d)) := by
    funext a b c d
    rw [← hx]
    exact he _ _
  rw [eq]
  exact local_entries h s t ω.1 u X Y hR x

end
end ShuffleCS
