/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import FourExpansion
import FourAverage
import FourCapacity
import FourExponent

/-! # From window counts to exponential decay -/
open Trigap
open scoped BigOperators
namespace FourWalk
noncomputable section

/-- Derive the exponential bound from a four-window expansion outside an
exceptional family. The power r is 10 in the straight tour application.
The shape of the grid loss can also be handled using the group estimate. -/
theorem window_decay {c : ℝ} (hc : 0 < c) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] {g m n r : ℕ} {b t x : ℝ},
    0 < |b*t - (round (b*t) : ℝ)| →
    m = width |b*t - (round (b*t) : ℝ)| → 0 < g → g = ⌊x⌋₊ → g^(r+1) ≤ n →
    ∀ (f : Ω → Input g m → ℝ) (bad : Ω → ℝ), (∀ ω, 0 ≤ bad ω) →
    (∀ ω, Expansion b (f ω) ∨ 1 ≤ bad ω) →
    (𝔼 ω, bad ω) ≤ 4*(g:ℝ)*Real.exp (-c*n/(g:ℝ)^r) →
    ‖𝔼 ω, 𝔼 v, phase (t * f ω v)‖ ≤ C * Real.exp (-d * x) := by
  obtain ⟨A,d,ha,hd,h⟩ := absorb hc
  refine ⟨A * Real.exp d,d,by positivity,hd,?_⟩
  intro Ω _ _ g m n r b t x ht hm hg hx hr f bad hbad hf hb
  have h₁ := average_decay ht hm f bad hbad (fun ω => (hf ω).imp_left Expansion.blocks)
  have h₂ := hb.trans (tail_cost hg hc hr)
  refine h₁.trans ((add_le_add_right h₂ _).trans ((h g).trans ?_))
  rw [hx]
  exact of_floor ha hd x

end
end FourWalk
