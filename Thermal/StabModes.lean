/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabLower
public import Thermal.StabCircleData

@[expose] public section

/-!
# The original deficit controls every fixed mode after centring
-/

open MeasureTheory Filter Real
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Stability

variable {n : ℕ} {γ s : ℝ} {t : ℕ → ℂ}

open Poisson Set

variable {ν : Measure Circle} {ρ : Circle → ℝ}
  {P : (Fin n → Circle) → ℝ}

theorem CircleData.mass_eq (d : CircleData ν P ρ) : ∫ z, ρ z ∂ν = n :=
  intensity d.hρ d.h0 d.hp d.hm d.h1

variable [ν.IsHaarMeasure]

theorem CircleData.gap (d : CircleData ν P ρ)
    (hν : ν.real univ = 2 * π) (hγ : 0 < γ) (hg : γ < 1) (hn : 0 < n) (hs : 0 < s) :
    0 ≤ -flowGap ν n γ (circleModes ν ρ) s ∧
      -flowGap ν n γ (circleModes ν ρ) s ≤ deficit ν γ P ρ :=
  flowGap_bound ν hν hγ hg.le hn d.hρ d.h0 d.hP d.hp d.hm d.h1 d.hE d.hH d.hS hs

theorem CircleData.nonneg (d : CircleData ν P ρ)
    (hν : ν.real univ = 2 * π) (hγ : 0 < γ) (hg : γ < 1) (hn : 0 < n) :
    0 ≤ deficit ν γ P ρ :=
  (d.gap hν hγ hg hn one_pos).1.trans (d.gap hν hγ hg hn one_pos).2

theorem mode_bound (hν : ν.real univ = 2 * π) (hγ : 0 < γ) (hg : γ < 1)
    (hn : 0 < n) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → circleModes ν ρ 0 = 0 →
      ‖circleModes ν ρ k‖^2 ≤ C * deficit ν γ P ρ := by
  obtain ⟨C, hC, h⟩ := mode_rate hν hγ hg hn k
  refine ⟨C, hC, ?_⟩
  intro P ρ d hz
  have hx := d.mass_eq
  have hi := Integrable.of_integral_ne_zero (hx.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have ht := finite hi d.h0 d.hS
  let a := evolution ν hν hγ.le hg.le ht (fun _ => p_positive ν d.h0 hn hx)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope a.gap a.rate (show (1:ℝ) < 2 by norm_num)
    (fun t ht => (a.derivative t (one_pos.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => a.derivative t (one_pos.trans ht.1))
  refine (h ρ d.h0 hx ht hz s (Ioo_subset_Icc_self hs)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  change a.rate s ≤ _
  have h1 : -a.gap 1 ≤ deficit ν γ P ρ := (d.gap hν hγ hg hn one_pos).2
  have h2 : 0 ≤ -a.gap 2 := (d.gap hν hγ hg hn (by norm_num : (0:ℝ) < 2)).1
  rw [he]
  norm_num
  linarith

end Thermal.Stability
