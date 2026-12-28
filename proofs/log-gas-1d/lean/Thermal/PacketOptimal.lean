/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.PacketTranslate
import Thermal.PacketCut
import Thermal.PacketSum
import Thermal.InverseSharp
import Thermal.PacketMixture

/-!
# No smaller uniform constant works at any inverse temperature
-/

open MeasureTheory Real Filter Set
open scoped ENNReal Topology

noncomputable section

namespace Thermal.Packet

open Cayley

variable {n : ℕ} {γ c : ℝ}

private theorem split {p : Fin n → ℝ → ℝ} {A B H J : ℝ}
    (hD : ∀ i, energy (p i) (p i) = A) (hS : ∀ i, entropy (p i) = B)
    (hH : 2 * H = ∑ i, ∑ j ∈ Finset.univ.erase i, energy (p i) (p j))
    (hJ : J = (∑ i, entropy (p i)) - log n.factorial) (γ : ℝ) :
    γ * (∑ i, ∑ j, energy (p i) (p j)) + (1 - γ) * (∑ i, entropy (p i)) -
      (2 * γ * H + J) = γ * n * (A - B) + log n.factorial := by
  have hu (i) : (∑ j, energy (p i) (p j)) =
      A + ∑ j ∈ Finset.univ.erase i, energy (p i) (p j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hD]
  simp_rw [hu, hJ, hS]
  rw [Finset.sum_add_distrib, ← hH]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem realize (γ : ℝ) (hn : 0 < n) {f : ℝ → ℝ} (hf : UnitLaw f) :
    ∃ (P : (Fin n → ℝ) → ℝ) (ρ : ℝ → ℝ), LineData P ρ ∧
      let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
      γ * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) + (1 - γ) * (∫ x, ρ x * log (ρ x)) -
        (2 * γ * (∫ x, P x * pairSum x ∂μ) + (∫ x, P x * log (P x) ∂μ)) =
      γ * n * (energy f f - entropy f) + log n.factorial := by
  obtain ⟨p, hp, hc, hd, hD, hS⟩ := copies n hf
  obtain ⟨hr, h0, hmom, hent, hrS⟩ := marginal_data hp hd
  obtain ⟨P, hP, hP0, h1, hm, hJ, hH, eJ, eH⟩ := mixture hp hc hd
  refine ⟨P, fun x => ∑ i, p i x,
    ⟨hn, hP, hP0, h1, hr, h0, hm, hmom, hent, hJ, hH⟩, ?_⟩
  dsimp only
  unfold entropy at hrS
  rw [total_energy hc, hrS]
  exact split hD hS eH eJ γ

/-- Every strictly smaller constant fails on an admissible finite joint density. -/
theorem counterexample (hγ : 0 < γ) (hn : 0 < n) (hc : c < cost n γ) :
    ∃ (P : (Fin n → ℝ) → ℝ) (ρ : ℝ → ℝ), LineData P ρ ∧
      let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
      2 * γ * (∫ x, P x * pairSum x ∂μ) + (∫ x, P x * log (P x) ∂μ) <
        γ * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) + (1 - γ) * (∫ x, ρ x * log (ρ x)) - c := by
  by_cases hg : γ ≤ 1
  · obtain ⟨hd, he⟩ := Sharp.line_attains hn hγ hg
    refine ⟨_, _, hd, ?_⟩
    dsimp only
    rw [← he]
    exact sub_lt_sub_left hc _
  rw [cost, ite_eq_right hg] at hc
  have hpos : 0 < γ * n := by positivity
  obtain ⟨f, hf, hb⟩ := approx ((div_lt_iff₀ hpos).mpr
    (show c - log n.factorial < log (2 * π) * (γ * n) by linarith only [hc]))
  obtain ⟨P, ρ, hd, he⟩ := realize γ hn hf
  refine ⟨P, ρ, hd, ?_⟩
  dsimp only at he ⊢
  linarith only [he, (div_lt_iff₀ hpos).mp hb]

end Thermal.Packet
