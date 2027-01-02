/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateCompactEstimate

@[expose] public section

/-!
# Put the singleton first
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- Two small-deficit laws in the ordering needed for diskSplit. -/
def singletonBlocks {m : ℕ} (ν : Measure Circle) (γ : ℝ)
    (P : (Fin (m + 1) → Circle) → ℝ) (p ε : ℝ) : Prop :=
  ∃ (I : Set Circle) (u : Circle → ℝ) (f : (Fin 1 → Circle) → ℝ)
    (g : (Fin m → Circle) → ℝ), MeasurableSet I ∧
    (∫ x in badCount (m + 1) I, P x ∂configBase ν (m + 1)) = p ∧
    CircleData ν (retained p (badCount (m + 1) I) P) u ∧
    CircleData ν f (I.indicator u) ∧ CircleData ν g (Iᶜ.indicator u) ∧
    deficit ν γ f (I.indicator u) + deficit ν γ g (Iᶜ.indicator u) < ε

theorem singleton_orient {ν : Measure Circle} {m k l : ℕ} {γ p ε : ℝ}
    {P : (Fin (m + 1) → Circle) → ℝ} {I : Set Circle} {u : Circle → ℝ}
    (hn : m + 1 = k + l) (hI : MeasurableSet I)
    (he : (∫ x in (countSet (m + 1) k I)ᶜ, P x ∂configBase ν (m + 1)) = p)
    (du : CircleData ν (retained p (countSet (m + 1) k I)ᶜ P) u) (h : k = 1 ∨ l = 1)
    (hb : ∃ (f : (Fin k → Circle) → ℝ) (g : (Fin l → Circle) → ℝ),
      CircleData ν f (I.indicator u) ∧ CircleData ν g (Iᶜ.indicator u) ∧
      deficit ν γ f (I.indicator u) + deficit ν γ g (Iᶜ.indicator u) < ε) :
    singletonBlocks ν γ P p ε := by
  rcases h with h | h
  · subst k
    have hl : l = m := by omega
    subst l
    obtain ⟨f, g, df, dg, hv⟩ := hb
    rw [count_bad_eq] at he du
    exact ⟨I, u, f, g, hI, he, du, df, dg, hv⟩
  · subst l
    have hk : k = m := by omega
    subst k
    obtain ⟨f, g, df, dg, hv⟩ := hb
    rw [countSet_compl I hn, count_bad_eq] at he du
    refine ⟨Iᶜ, u, g, f, hI.compl, he, du, dg, ?_, ?_⟩
    · rwa [compl_compl]
    · rwa [compl_compl, add_comm]
end Thermal.Stability.Rate
