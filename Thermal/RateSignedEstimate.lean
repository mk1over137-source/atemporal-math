/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedScalar

@[expose] public section

/-!
# A finite mode budget for a mixture
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ}
  {P Q T : (Fin n → Circle) → ℝ} {ρ u v : Circle → ℝ} {p : ℝ}

/-- Squared discrepancy in a single mode, with the full pairing normalization. -/
def modeGap (ν : Measure Circle) (v ρ : Circle → ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * ‖circleModes ν v k - circleModes ν ρ k‖ ^ 2

theorem modeGap_nonneg (ν : Measure Circle) (v ρ : Circle → ℝ) (k : ℕ) :
    0 ≤ modeGap ν v ρ k := by
  unfold modeGap
  positivity

theorem mixture_mode_budget (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (d : CircleData ν P ρ) (a : CircleData ν Q u) (b : CircleData ν T v)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hm : ρ = mix p u v) (s : Finset ℕ) :
    p * ∑ k ∈ s, modeGap ν v ρ k ≤ p * (1 - p) * differenceEnergy ν v u := by
  let g (k : ℕ) := (1 - p) * (((k : ℝ) + 1) * ‖circleModes ν u k‖ ^ 2) +
    p * (((k : ℝ) + 1) * ‖circleModes ν v k‖ ^ 2) - ((k : ℝ) + 1) * ‖circleModes ν ρ k‖ ^ 2
  have hl (k : ℕ) : p * modeGap ν v ρ k ≤ g k := by
    unfold modeGap g
    rw [hm, mix_modes (a.density_integrable hn) (b.density_integrable hn)]
    exact mode_variance_bound p hq _ _ k
  have h : HasSum g ((1 - p) * pairing ν u u + p * pairing ν v v - pairing ν ρ ρ) :=
    (((self_mode_sum hν hn a).mul_left (1 - p)).add
      ((self_mode_sum hν hn b).mul_left p)).sub (self_mode_sum hν hn d)
  have hu := h.summable.sum_le_tsum s (fun k _ =>
    (mul_nonneg hp (modeGap_nonneg ν v ρ k)).trans (hl k))
  rw [h.tsum_eq] at hu
  have e := energy_balance p (profile_of_law hn a) (profile_of_law hn b)
    (hm ▸ profile_of_law hn d)
  rw [← hm] at e
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun k _ => hl k)).trans (hu.trans ?_)
  exact le_of_eq (by linarith only [e])
end Thermal.Stability.Rate
