/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShufflePull
import ShufflePair

/-! # Shuffle concentration from the four entrywise coefficients -/
open Function Equiv Finset Trigap
open scoped BigOperators
namespace ShuffleCS
noncomputable section
variable {I A D : Type*} [LinearOrder I] [Fintype I] [Fintype A] [Fintype D]
    [DecidableEq A] [DecidableEq D] {n : ℕ}

variable (e : Fin 3 × I × A ↪ Fin n) (π : Perm (Fin n))
    (l : Fin n → Fin n → ℝ) (m : Fin n → D → ℝ)

/-- The unsummed, four individual role differences at all background bits. -/
def Opposites (f : Input A A A D I → ℝ) : Prop :=
  ∀ s t : I → Bool,
    Entries (fun a b c d => f (curry a,curry b,curry c,d,s,t))
      (fun a b c d => opposite l m s t a.1 b.1 c.1 (π (e (0,a))) (π (e (1,b))) (π (e (2,c))) d)

theorem fourth_evaluation (f : Input A A A D I → ℝ)
    (p : Sample A A A D I) (h : Opposites e π l m f) (s t : I → Bool) :
    four f p s t = fourthSum e π l m p s t := by
  let copies (u : (I → A → Bool) × (I → A → Bool)) := (uncurry u.1,uncurry u.2)
  let p' := (copies p.1,copies p.2.1,copies p.2.2.1,p.2.2.2)
  let f' (u : Six (I × A → Bool) (I × A → Bool) (I × A → Bool) (D → Bool)
      (I → Bool) (I → Bool)) :=
    f (curry u.1,curry u.2.1,curry u.2.2.1,u.2.2.2)
  exact four_entries f' p' s t _ (h s t)

theorem from_entries [Nonempty I] [Nonempty A] {Z : Type*} [Fintype Z] [Nonempty Z]
    (hl : ∀ i j, l i j = l j i)
    (f : Perm (Fin n) × Z → Input A A A D I → ℝ) (r : ℝ)
    {η M : ℝ} (hη : 0 < η) (hM : 0 < M) (hV : M^2 ≤ Fintype.card (A × A × A))
    (hn : n ≤ 6 * Fintype.card I * Fintype.card A)
    (h : ∀ ω, Opposites e ω.1 l m (f ω)) :
    ‖𝔼 ω, 𝔼 x, phase (r * f ω x)‖ ^ 64 ≤ (exceptional η M (pairTensor l m r)).dens +
      2 * Real.exp (-rate η (η^2/(8*36^2)) * Fintype.card I) := by
  apply shuffle e f r (pairTensor l m r) hη hM hV hn
  intro ω x
  exact mixed_pairs e ω.1 l m hl (f ω) x r (fourth_evaluation e ω.1 l m _ _ (h ω))

end
end ShuffleCS
