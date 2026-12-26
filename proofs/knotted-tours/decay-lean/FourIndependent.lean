/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import FourDiagram
import FourFailure

/-! # The diagram estimate from per-group failure probabilities -/
open Trigap Finset
open scoped BigOperators
namespace FourWalk

/-- Each group fails according to its own independent record. The
expansion is required only when a strict majority of groups succeed. -/
theorem independent_diagrams {b₀ : ℝ} (hb₀ : 0 < b₀) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] {g k m n : ℕ} {b t : ℝ},
    0 < |b*t - (round (b*t) : ℝ)| → 0 < n →
    g = ⌊b₀ * ((n : ℝ)^2 * |b*t - (round (b*t) : ℝ)|) ^ (1/6 : ℝ)⌋₊ →
    g ≤ 2*k → m = width |b*t - (round (b*t) : ℝ)| →
    ∀ (f : (Fin g → Ω) → Input k m → ℝ) (bad : Fin g → Ω → Bool),
    (∀ i, (𝔼 w, if bad i w then (1:ℝ) else 0) ≤ 1/8) →
    (∀ w : Fin g → Ω, 2 * (univ.filter fun i => bad i (w i)).card < g → Expansion b (f w)) →
    ‖𝔼 ω, 𝔼 x, phase (t * f ω x)‖ ≤
      C * Real.exp (-d * ((n : ℝ)^2 * |b*t - (round (b*t) : ℝ)|) ^ (1/6 : ℝ)) := by
  obtain ⟨C,d,hC,hd,h⟩ := diagram_decay hb₀
  refine ⟨C,d,hC,hd,?_⟩
  intro Ω _ _ g k m n b t ht hn hg hk hm f bad hb hf
  let cost := fun w : Fin g → Ω =>
    if g ≤ 2 * (univ.filter fun i => bad i (w i)).card then (1:ℝ) else 0
  refine h ht hn hg hk hm f cost (fun w => ?_) (fun w => ?_) (failures bad hb)
  · unfold cost
    split <;> simp
  · unfold cost
    split
    · exact Or.inr le_rfl
    · exact Or.inl (hf w (by omega))

end FourWalk
