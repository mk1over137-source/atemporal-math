/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBudget
public import Thermal.LeadingEntropy

@[expose] public section

/-!
# Common estimates in the selected frame
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ}
  {g c L C : ℝ} {γ : ℕ → ℝ} {w : ℕ → Window m}

/-- The quantitative bound costs a single constant along a selected sequence. -/
structure Track (ν : Measure Circle) {m : ℕ} (γ : ℕ → ℝ)
    (w : ℕ → Window m) (g c L C : ℝ) : Prop where
  mass : ν.real univ = 2 * π
  hm : 0 < m
  hg : 0 < g
  hl : g < 1
  hc : 0 < c
  hL : 0 < L
  hC : 0 < C
  param : Tendsto γ atTop (𝓝 g)
  depth : Tendsto (fun j => (w j).x) atTop atTop
  sel : ∀ j, Selected ν (γ j) c L (w j)
  base : Tendsto (fun j => poolError ν m (width (w j).x) (w j).ρ) atTop (𝓝 0)
  small : ∀ᶠ j in atTop, (w j).H + (w j).p ≤ C * budget γ w j

variable (a : Track ν γ w g c L C)
include a

theorem Track.pos : ∀ᶠ j in atTop, 0 < budget γ w j :=
  budget_pos a.hm a.hg a.hl a.param a.depth

theorem Track.decay : Tendsto (budget γ w) atTop (𝓝 0) :=
  profile_decay (show 2 ≤ m + 1 from Nat.succ_le_succ a.hm) a.hg a.hl a.param a.depth

theorem Track.cost :
    ∃ D > (0 : ℝ), ∀ᶠ j in atTop, width (w j).x ≤ D * budget γ w j :=
  width_budget a.hm a.hg a.hl a.param a.depth

variable [ν.IsHaarMeasure]

theorem Track.factor {R : ℝ} (hR : 1 < R) :
    ∀ᶠ j in atTop, dominatedPair (w j) R := by
  obtain ⟨ha, hb⟩ :=
    centres_converge a.mass a.hm a.hg a.hl a.param a.depth a.sel a.base a.small
  exact pair_factor a.sel ha hb hR

theorem Track.entropy {P : ℕ → (Fin (m + 1) → Circle) → ℝ} {ρ : ℕ → Circle → ℝ}
    (d : ∀ j, admissible ν (P j) (ρ j))
    (sub : ∀ j, deficit ν (γ j) (P j) (ρ j) ≤ threshold (m + 1) (γ j))
    (ret : ∀ j, returnsFits ν (P j) (w j).P) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, Stability.joint ν (γ j) (P j) ≤
      (w j).x + offset (m + 1) (γ j) + ε := by
  obtain ⟨ha, hb⟩ :=
    centres_converge a.mass a.hm a.hg a.hl a.param a.depth a.sel a.base a.small
  exact entropy_upper a.mass a.hm a.hc.le a.hL.le a.hg a.hl a.param a.depth
    a.sel a.small ha hb d sub ret

end Thermal.Stability.Rate.Leading
