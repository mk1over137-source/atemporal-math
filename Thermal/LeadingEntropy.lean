/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingEntropyLimit

@[expose] public section

/-!
# Sharp upper joint entropy from a selected comparison frame
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius

variable {ν : Measure Circle} {m : ℕ} {c L C g : ℝ}
  {γ : ℕ → ℝ} {w : ℕ → Window m}
  {P : ℕ → (Fin (m + 1) → Circle) → ℝ} {ρ : ℕ → Circle → ℝ}

private theorem eventual_centres {R : ℕ → ℂ → ℂ → Prop}
    (h : ∀ᶠ j in atTop, ∃ a b : ℂ, ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ R j a b) :
    ∃ a b : ℕ → ℂ, (∀ j, ‖a j‖ < 1) ∧ (∀ j, ‖b j‖ < 1) ∧
      ∀ᶠ j in atTop, R j (a j) (b j) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hl (j : ℕ) : ∃ a b : ℂ, ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ (N ≤ j → R j a b) := by
    by_cases hj : N ≤ j
    · obtain ⟨a, b, ha, hb, hr⟩ := hN j hj
      exact ⟨a, b, ha, hb, fun _ => hr⟩
    exact ⟨0, 0, by simp, by simp, fun h => False.elim (hj h)⟩
  choose a b ha hb hr using hl
  exact ⟨a, b, ha, hb, (eventually_ge_atTop N).mono hr⟩

/-- The fit is restored before returning to the original frame. This avoids
imposing a conditional-deficit identity on the event transport. -/
theorem entropy_upper [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hm : 0 < m) (hc : 0 ≤ c) (hL : 0 ≤ L) (hg : 0 < g) (hg' : g < 1)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto (fun j => (w j).x) atTop atTop)
    (s : ∀ j, Selected ν (γ j) c L (w j))
    (small : ∀ᶠ j in atTop, (w j).H + (w j).p ≤ C * profile (m + 1) (γ j) (w j).x)
    (ha : Tendsto (fun j => ‖pole (-south (width (w j).x)) (w j).a‖) atTop (𝓝 0))
    (hb : Tendsto (fun j => ‖pole (south (width (w j).x)) (w j).b‖) atTop (𝓝 0))
    (d : ∀ j, admissible ν (P j) (ρ j))
    (sub : ∀ j, deficit ν (γ j) (P j) (ρ j) ≤ threshold (m + 1) (γ j))
    (ret : ∀ j, returnsFits ν (P j) (w j).P) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, Stability.joint ν (γ j) (P j) ≤
      (w j).x + offset (m + 1) (γ j) + ε := by
  obtain ⟨B, hB⟩ := marginal_budget_moving ν (Nat.succ_pos m) hg hg' hγ
  let H (j) := fullPrice ν m (γ j) B L (w j).x (w j).p (w j).H
  have hf : ∀ᶠ j in atTop, ∃ a b : ℂ, ‖a‖ < 1 ∧ ‖b‖ < 1 ∧
      separation a b = separation (w j).a (w j).b ∧ pairFit ν m (ρ j) a b (H j) := by
    filter_upwards [hB, hγ.eventually_const_lt hg, hγ.eventually_lt_const hg'] with j hj hl hu
    exact return_full_fit (ret j) (d j).1 (s j).data (s j).ha (s j).hb
      ((s j).full_fit hν hm hc hL hl hu hj)
  obtain ⟨a, b, ha', hb', he⟩ := eventual_centres hf
  have hs : Tendsto (fun j => (w j).x + log (separation (a j) (b j))) atTop (𝓝 0) := by
    refine (selected_depth hx s ha hb).congr' ?_
    filter_upwards [he] with j hj
    rw [hj.1]
  refine entropy_limit_of_fit hν hm hg hg' ha' hb' hγ hx hs
    (fullPrice_decay hm hg hg' hγ hx s small B) (he.mono fun _ h => h.2) ?_ d sub
  filter_upwards [he] with j hj
  have hd : width (w j).x ≤ 1 := exp_le_one_iff.mpr (by linarith only [(s j).hx])
  rw [hj.1]
  exact fitted_separation (exp_pos _) hd (s j).ha (s j).hb (s j).left (s j).right

end Thermal.Stability.Rate.Leading
