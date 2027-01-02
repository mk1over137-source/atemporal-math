/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualGibbsGap
public import Thermal.StabDefs

@[expose] public section

/-!
# Control of each positive-time Poisson gap by the original free-energy deficit

The boundary sampling, normalisation and Gibbs argument use the same conventions
as Thermal.RateBound. Keeping the comparison at a finite positive time is useful
when the initial densities vary.
-/

open MeasureTheory Real Set Filter Topology

noncomputable section

namespace Thermal.Stability

open Poisson

variable {n : ℕ} {γ : ℝ}

/-- The logarithm of the normalised Poisson partition function less its cost.
Its sign is nonpositive for data from an admissible marginal. -/
def flowGap (ν : Measure Circle) (n : ℕ) (γ : ℝ) (t : ℕ → ℂ) (s : ℝ) : ℝ :=
  log (partition (ensemble ν (chordProduct (n := n)) γ (angleCost n γ)) γ
    (V t) (p n t) s) - γ * fourierCost t s

private theorem at_time {t : ℕ → ℂ} (a : Evolution n γ Circle t)
    (hrate : ∀ s, 0 < s → 0 ≤ a.rate s)
    {τ : ℝ → ℝ} (hτ : Tendsto τ (𝓝[>] 0) (𝓝[>] 0))
    {c : ℝ} (hz : Tendsto (a.gap ∘ τ) (𝓝[>] 0) (𝓝 c)) {s : ℝ} (hs : 0 < s) :
    c ≤ a.gap s ∧ a.gap s ≤ 0 := by
  have hmo : MonotoneOn a.gap (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (a.derivative x hx).continuousAt.continuousWithinAt) ?_ ?_
    · rw [isOpen_Ioi.interior_eq]
      exact fun x hx => (a.derivative x hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioi.interior_eq]
      exact fun x hx => (a.derivative x hx).deriv.symm ▸ hrate x hx
  constructor
  · apply le_of_tendsto hz
    have hu := tendsto_nhdsWithin_iff.mp hτ
    filter_upwards [hu.2, hu.1.eventually (gt_mem_nhds hs)] with u hv hw
    exact hmo hv hs (le_of_lt hw)
  · apply ge_of_tendsto a.limit
    filter_upwards [eventually_ge_atTop s] with u hu using hmo hs (hs.trans_le hu) hu

/-- At a positive time the minus log partition gap is between zero and the
finite free-energy deficit. The time is arbitrary. -/
theorem flowGap_bound (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hγ : 0 < γ) (hg : γ ≤ 1) (hn : 0 < n)
    {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν)
    {s : ℝ} (hs : 0 < s) :
    0 ≤ -flowGap ν n γ (circleModes ν ρ) s ∧
      -flowGap ν n γ (circleModes ν ρ) s ≤ deficit ν γ P ρ := by
  have hx := intensity hρ h0 hp hm h1
  have hi := Integrable.of_integral_ne_zero (hx.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have ht := finite hi h0 hS
  have hpos : ∀ r, 0 < r → ∀ x, 0 < p n (circleModes ν ρ) r x :=
    fun _ => p_positive ν h0 hn hx
  let a := evolution ν hν hγ.le hg ht hpos
  have hrate : ∀ r, 0 < r → 0 ≤ a.rate r :=
    fun r hr => poisson_sign ν hγ hg hn _ ht r hr (hpos r hr)
  obtain ⟨b⟩ : Nonempty (Along a) := boundary ν hν hγ.le hg hρ h0 hS hn hx
  obtain ⟨A, hA, hU⟩ := V_bounded hi h0 hS
  have he := b.energy (L := -A) (fun r _ x => (abs_le.mp (hA r x)).1)
    (fun _ hr _ => ite_eq_left hr)
  have hm' := (circle_dual_data ν hν hγ hg hn hρ h0 hP hp hm h1 hE hH hS).1
  have hz := (log_boundary b.data chordProduct_nonneg
    (fun r hu => hpos _ (b.pos r hu)) hm'.ne').sub
    (((tendsto_fourierCost_zero a.finite).comp b.limit).const_mul γ)
  rw [← he] at hz
  obtain ⟨hl, hu⟩ := at_time a hrate b.limit hz hs
  refine ⟨neg_nonneg.mpr hu, (neg_le_neg hl).trans ?_⟩
  let _ := Weighted.haar_nullSingleton ν
  have hd := distinct_ae (n := n) ν
  have heq := hd.mono fun x h => congrArg (fun r => P x * r) (pairSum_eq h)
  have hiU := hi.mul_bdd b.data.potential.aestronglyMeasurable
    (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hU y))
  let D := ∫ y, ρ y * circlePotential ν ρ y ∂ν
  let W := gibbsWeight γ (chordProduct (n := n)) ρ (circlePotential ν ρ)
  let z := log (∫ x, W x ∂Measure.pi fun _ => ν)
  have h := (hm.freeEnergy (C := z - γ * D) hn hP hp hρ h0 b.data.potential
    chordProduct_nonneg (hd.mono fun _ h _ => chordProduct_pos h)
    (Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)) h1 hE (hH.congr heq)
    hiU hS b.data.integrable (le_of_eq (sub_add_cancel z (γ * D)).symm)).1
  dsimp only [deficit, dysonCost]
  rw [integral_congr_ae heq]
  unfold z W D at h
  linarith only [h]

end Thermal.Stability
