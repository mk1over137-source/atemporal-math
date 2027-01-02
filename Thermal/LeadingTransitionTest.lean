/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionAverage

@[expose] public section

/-!
# Additional bounded factors in a singular integral
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {m n : ℕ} {p : Circle} {x γ : ℕ → ℝ} {a : ℕ → ℂ} {I : ℕ → Set Circle}
    {f : ℕ → (Fin (m + 1) → Circle) → ℝ} {C c : ℝ}

/-- Test factors with a common limiting value when the entire block is at its pole. -/
structure Test (a : ℕ → ℂ) (p : Circle) (f : ℕ → (Fin n → Circle) → ℝ)
    (C : ℝ) : Prop where
  meas : ∀ᶠ k in atTop, Measurable (f k)
  bounded : ∃ B : ℝ, ∀ᶠ k in atTop, ∀ z, ‖f k z‖ ≤ B
  limit : ∀ {z : ℕ → Fin n → Circle},
    (∀ i, Tendsto (fun k => move (a k) (z k i)) atTop (𝓝 (-p))) →
      Tendsto (fun k => f k (z k)) atTop (𝓝 C)

theorem constant_test (a : ℕ → ℂ) (p : Circle) (n : ℕ) :
    Test (n := n) a p (fun _ _ => 1) 1 :=
  ⟨Eventually.of_forall fun _ => measurable_const, ⟨1, Eventually.of_forall fun _ _ => by simp⟩,
    fun _ => tendsto_const_nhds⟩

theorem Mark.block {z : ℕ → Circle} {v : ℕ → ℝ} {y : Fin m → Circle}
    (hz : Mark a p z v) (hf : Frame x a I p) (hy : ∀ i, y i ≠ p) (i : Fin (m + 1)) :
    Tendsto (fun k => move (a k) (prepend (z k) y i)) atTop (𝓝 (-p)) := by
  refine Fin.cases (hz.image hf) (fun j => ?_) i
  simp_rw [prepend, Fin.cons_succ]
  exact move_tendsto hf.tends hf.inside (hy j)

/-- Insert the mark at zero and swap the remaining test back to its prescribed label. -/
def weighted (i : Fin (m + 1)) (a : ℂ) (I : Set Circle) (c g : ℝ)
    (f : (Fin (m + 1) → Circle) → ℝ) (z : Fin (m + 1) → Circle) :=
  smooth (m + 1) a I c g z * f (z ∘ (Equiv.swap 0 i))

theorem test_profile (hf : Frame x a I p) (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hc : 0 ≤ c)
    (h : Test a p f C) (i : Fin (m + 1)) :
    Profile a p (fun k => weighted i (a k) (I k) c (γ k) (f k)) (insertion m (1 / 2) * C) := by
  constructor
  · filter_upwards [hf.inside, h.meas, interior hγ] with k ha hm hg
    have he : Measurable (fun z : Fin (m + 1) → Circle => z ∘ (Equiv.swap 0 i)) :=
      Measurable.of_eval fun j => measurable_pi_apply _
    exact (smooth_meas _ ha (hf.measurable k) hc hg.1.le).mul (hm.comp he)
  · obtain ⟨A,hA,ha⟩ := smooth_uniform m hf hc hγ
    obtain ⟨B,hb⟩ := h.bounded
    refine ⟨A * B, ?_⟩
    filter_upwards [ha, hb] with k h₁ h₂ z
    rw [weighted, norm_mul]
    exact mul_le_mul (h₁ _) (h₂ _) (norm_nonneg _) hA.le
  intro z v y hz hy
  have he := h.limit (z := fun k => prepend (z k) y ∘ Equiv.swap 0 i)
    (fun j => hz.block hf hy (Equiv.swap 0 i j))
  have hh := (hz.smooth_limit hf hγ hy c).mul he
  rw [mul_right_comm] at hh
  exact hh

end Thermal.Stability.Rate.Leading.Transition
