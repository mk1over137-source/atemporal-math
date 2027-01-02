/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularLimit

@[expose] public section

/-!
# The mode energy series for a circle law
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Poisson

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ}
  {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ}

theorem self_mode_sum (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (d : CircleData ν P ρ) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * ‖circleModes ν ρ k‖ ^ 2) (pairing ν ρ ρ) := by
  have hi := d.density_integrable hn
  have ht := finite hi d.h0 d.hS
  let a := evolution ν hν (γ := 0) le_rfl zero_le_one ht (fun _ => p_positive ν d.h0 hn d.mass_eq)
  obtain ⟨b⟩ : Nonempty (Along a) :=
    boundary ν hν le_rfl zero_le_one d.hρ d.h0 d.hS hn d.mass_eq
  obtain ⟨A, hA, -⟩ := V_bounded hi d.h0 d.hS
  have he := b.energy (L := -A) (fun r _ x => (abs_le.mp (hA r x)).1)
    (fun _ hr _ => ite_eq_left hr)
  rw [pairing, he]
  exact ht.hasSum
end Thermal.Stability.Rate
