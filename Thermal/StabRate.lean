/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabTrial

@[expose] public section

/-!
# A strict remainder for the derivative of the partition gap
-/

open MeasureTheory Filter Real
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Angle

variable {n : ℕ} {γ s : ℝ} {t : ℕ → ℂ}

open Thermal.Outer Thermal.Poisson

private theorem replace_first (ν : Measure Circle) [ν.IsHaarMeasure] (hγ : 0 < γ) (hg : γ ≤ 1)
    {f G : Boundary n} (h : Graph f G) {u : ℕ → Boundary n} {v : ℕ → Fin n → Boundary n}
    (hu : ∀ k, Disk (u k)) (hv : ∀ k i, Disk (v k i)) (hz : u 0 = ContinuousMap.const _ 0)
    {L : ℝ} (he : HasSum (fun k => trial ν γ f (f * u k) (fun i => f * v k i) k) L) :
    L + recovery n γ * (∫ x, ‖∑ i, v 0 i x‖ ^ 2 ∂law ν γ f) ≤ dot ν γ f G := by
  obtain ⟨a,b,ha,hb,hab⟩ := gain_first ν hγ.le f (v 0) (hv 0)
  let U := Function.update u 0 a
  let W := Function.update v 0 b
  have hu' (j) : Disk (U j) := by
    by_cases hj : j = 0 <;> simp [U, hj, ha, hu]
  have hv' (j i) : Disk (W j i) := by
    by_cases hj : j = 0 <;> simp [W, hj, hb, hv]
  have hx := h.bound ν hγ hg (u := fun j => f * U j) (v := fun j i => f * W j i)
    (fun j => h.disk.mul (hu' j)) (fun j i => h.disk.mul (hv' j i))
  have hl := he.update 0 (trial ν γ f (f * a) (fun i => f * b i) 0)
  have lim := hl.congr_fun (g := fun j => trial ν γ f (f * U j) (fun i => f * W j i) j)
    (fun j => by by_cases hj : j = 0 <;> simp [U, W, hj])
  have hi := le_of_tendsto lim.tendsto_sum_nat (Eventually.of_forall hx)
  rw [hz, hab] at hi
  linarith only [hi]

/-- The first analytic tail, divided by its outer factor and by z. -/
def firstTest {p : Circle → ℝ} (B : Factor p) (z : Circle) : ℂ :=
  ratioTerm B z 0 / (z : ℂ)

private theorem recover_score (ν : Measure Circle) [ν.IsHaarMeasure] (hγ : 0 < γ) (hg : γ ≤ 1)
    (hn : 0 < n) (ht : Summable fun k : ℕ => ((k : ℝ)+1) * ‖t k‖ ^ 2)
    (hs : 0 < s) (hp : ∀ z, 0 < p n t s z) (B : Factor (p n t s))
    {f H : Boundary n} (h : Graph f (f * H)) (he : ∀ x, H x = slope γ B x)
    (hz : t 0 = 0) :
    (∫ x, -score γ (V' t) (p n t) (p' n t) s x / 2 -
      γ * ∑' k, ‖radialMode t s k‖ ^ 2 ∂law ν γ f) +
      recovery n γ * (∫ x, ‖∑ i, firstTest B (x i)‖ ^ 2 ∂law ν γ f) ≤ 0 := by
  let := law_finite ν hγ.le f
  choose u hu hv using fun k i => disk_ratio B k (i : Fin n)
  have htst (k) := integral_test ν hγ.le B f k (hv k)
  have hi := (score_continuous γ ht hs hp).integrable_of_hasCompactSupport
    (μ := law ν γ f) (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => (H x).re) (law ν γ f) :=
    H.continuous.re.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : Integrable (fun x => -score γ (V' t) (p n t) (p' n t) s x / 2 -
      γ * ∑' k, ‖radialMode t s k‖ ^ 2) (law ν γ f) :=
    (hi.neg.div_const _).sub (integrable_const _)
  have lim := integrated_limit (law ν γ f) γ hs ht B (fun k => (htst k).1)
  simp_rw [fun x => (earning_sum γ hn hs ht B x).tsum_eq, ← he, integral_add hj hm,
    ← fun k => (htst k).2] at lim
  have hr := replace_first ν hγ hg h (fun j => disk_const (radialMode t s j)) hu
    (by simp [radialMode, hz]) lim
  have hv' (i : Fin n) (x : Fin n → Circle) : u 0 i x = firstTest B (x i) := by
    rw [firstTest, ← hv]
    simp [Circle.coe_ne_zero]
  simp_rw [dot_right ν hγ.le, hv'] at hr
  linarith only [hr]

/-- Dissipation sees the sum of the first backward shifts even when the
first Fourier coefficient of the density vanishes. -/
theorem rate_recovery (ν : Measure Circle) [ν.IsHaarMeasure] (hγ : 0 < γ) (hg : γ ≤ 1)
    (hn : 0 < n) (ht : Summable fun k : ℕ => ((k : ℝ)+1) * ‖t k‖ ^ 2)
    (hs : 0 < s) (hp : ∀ z, 0 < p n t s z) (B : Factor (p n t s))
    {f H : Boundary n} (h : Graph f (f * H)) (he : ∀ x, H x = slope γ B x)
    (hf : ∀ x, ‖f x‖ ^ 2 = tilt γ (V t) (p n t) s x)
    [NeZero (law ν γ f)]
    (hz : t 0 = 0) :
    2 * recovery n γ * (∫ x, ‖∑ i, firstTest B (x i)‖ ^ 2 ∂law ν γ f) ≤
    (law ν γ f).real Set.univ *
      (logPartitionRate (ensemble ν (chordProduct (n := n)) γ (angleCost n γ)) γ
        (V t) (V' t) (p n t) (p' n t) s + 2 * γ * ∑' k, ‖radialMode t s k‖ ^ 2) := by
  let := law_finite ν hγ.le f
  have hr := recover_score ν hγ hg hn ht hs hp B h he hz
  have hi := (score_continuous γ ht hs hp).integrable_of_hasCompactSupport
    (μ := law ν γ f) (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (show Integrable (fun x => -score γ (V' t) (p n t) (p' n t) s x / 2) _
    from hi.neg.div_const _) (integrable_const _), integral_div, integral_neg,
    integral_const, smul_eq_mul] at hr
  rw [rate_eq_law ν hγ.le _ hf, mul_add, mul_div_cancel₀ _ measureReal_univ_pos.ne']
  linarith only [hr]

end Thermal.Angle
