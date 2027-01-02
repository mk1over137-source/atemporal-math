/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingSharpGap
public import Thermal.LeadingWindows

@[expose] public section

/-!
# Sharp upper estimate for all laws on compact parameter intervals
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

theorem sharp_windows (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (m : ℕ) (hm : 0 < m) :
    windowUpper ν m := by
  intro γ w g c L hg hl hc hL hγ hx s hJ P ρ d sub ret η hη
  obtain ⟨C, hC, hs⟩ := fit_budget hν hm hg hl hγ hx s hc hL
  have a : Track ν γ w g c L C :=
    ⟨hν, hm, hg, hl, hc, hL, hC, hγ, hx, s, hJ, hs⟩
  exact (a.entropy d sub ret η hη).and (a.sharp_gap hη)

/-- Uniform fitted upper input, including sequences crossing the critical parameter. -/
theorem upper_input (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (n : ℕ) (hn : 2 ≤ n) (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    fittedUpper ν n a b := by
  obtain _ | m := n
  · omega
  have hm : 0 < m := by omega
  exact upper_of_windows hν hm ha hb (sharp_windows ν hν m hm)

end Thermal.Stability.Rate.Leading
