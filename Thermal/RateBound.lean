/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.CayleyModel

@[expose] public section

/-!
# Free energy from the sign of the derivative

The monotonicity argument can use a sampled boundary path. This allows
almost-everywhere convergence along an extracted sequence from an L¹ limit.
The derivative and the equilibrium limit always refer to the original path.
-/

open MeasureTheory Filter Topology Real

noncomputable section

namespace Thermal

variable {n : ℕ} {γ L : ℝ} {ν : Measure Circle}
  {ρ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}

/-- The time parameter for testing the boundary can approach zero in any way. -/
structure Along (a : Evolution n γ Circle (circleModes ν ρ)) where
  /-- Positive time sampling. -/
  τ : ℝ → ℝ
  pos : ∀ s, 0 < s → 0 < τ s
  limit : Tendsto τ (𝓝[>] 0) (𝓝[>] 0)
  data : BoundaryInputs ν a.ref γ chordProduct ρ (circlePotential ν ρ)
    (a.V ∘ τ) (a.p ∘ τ) (angleCost n γ)

namespace Along

variable {a : Evolution n γ Circle (circleModes ν ρ)} (b : Along a)
include b

theorem energy (hl : ∀ s, 0 < s → ∀ x, L ≤ a.V s x)
    (hex : ∀ s, 0 < s → ∀ x, a.V s x =
      ∑' k : ℕ, (abelMode (circleModes ν ρ) s k * (x : ℂ) ^ (k + 1)).re) :
    (∫ y, ρ y * circlePotential ν ρ y ∂ν) =
      ∑' k : ℕ, ((k : ℝ) + 1) * ‖circleModes ν ρ k‖ ^ 2 := by
  obtain ⟨A, hA, -⟩ := b.data.potentialBound
  have hlim : Tendsto (fun s => ∫ x, ρ x * a.V (b.τ s) x ∂ν) (𝓝[>] 0)
      (𝓝 (∫ x, ρ x * circlePotential ν ρ x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖ρ x‖ * (|L| + |A|))
      (Eventually.of_forall fun s => (b.data.density.mul (b.data.approximant s)).aestronglyMeasurable)
      ?_ (b.data.finite.norm.mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine ae_of_all _ fun x => ?_
      rw [norm_mul, Real.norm_eq_abs (a.V (b.τ s) x)]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr
        ⟨by linarith [hl _ (b.pos s hs) x, neg_le_abs L, abs_nonneg A],
          by linarith [show a.V (b.τ s) x ≤ A from hA s x, le_abs_self A, abs_nonneg L]⟩) (norm_nonneg _)
    · filter_upwards [b.data.potentialLimit] with x hx using hx.const_mul (ρ x)
  have hhalf : Tendsto (fun s : ℝ => s / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (continuousAt_id (x := (0 : ℝ))) (s := Set.Ioi 0)).div_const 2
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact half_pos (show 0 < s from hs)
  apply tendsto_nhds_unique hlim
  refine ((tendsto_fourierCost_zero a.finite).comp (hhalf.comp b.limit)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using
    (abel_integral a.finite (b.pos s hs) b.data.finite Circle.measurable_coe
      Circle.norm_coe (hex _ (b.pos s hs)) (circle_moment ν ρ)).symm

variable [IsFiniteMeasure ν]

private theorem dual (hrate : ∀ s, 0 < s → 0 ≤ a.rate s)
    (hl : ∀ s, 0 < s → ∀ x, L ≤ a.V s x)
    (hex : ∀ s, 0 < s → ∀ x, a.V s x =
      ∑' k : ℕ, (abelMode (circleModes ν ρ) s k * (x : ℂ) ^ (k + 1)).re)
    (hmass : (∫ x, gibbsWeight γ chordProduct ρ (circlePotential ν ρ) x
      ∂Measure.pi (fun _ : Fin n => ν)) ≠ 0) :
    log (∫ x, gibbsWeight γ chordProduct ρ (circlePotential ν ρ) x
      ∂Measure.pi (fun _ : Fin n => ν)) ≤
      angleCost n γ + γ * ∫ y, ρ y * circlePotential ν ρ y ∂ν := by
  have hp (s : ℝ) (hs : 0 < s) : ∀ x, 0 < a.p (b.τ s) x := by
    obtain ⟨_, _, h, _, _, hpos, _⟩ := (a.regular _ (b.pos s hs)).localData
    exact hpos _ (mem_of_mem_nhds h)
  have hz := (log_boundary b.data chordProduct_nonneg hp hmass).sub
    (((tendsto_fourierCost_zero a.finite).comp b.limit).const_mul γ)
  have hmo : MonotoneOn a.gap (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (a.derivative x hx).continuousAt.continuousWithinAt) ?_ ?_
    · rw [isOpen_Ioi.interior_eq]
      exact fun x hx => (a.derivative x hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioi.interior_eq]
      exact fun x hx => (a.derivative x hx).deriv.symm ▸ hrate x hx
  rw [b.energy hl hex, add_comm]
  apply sub_le_iff_le_add.mp
  apply sub_nonpos.mp
  apply le_of_tendsto hz
  filter_upwards [self_mem_nhdsWithin] with s hs
  change a.gap (b.τ s) ≤ 0
  apply ge_of_tendsto a.limit
  filter_upwards [eventually_ge_atTop (b.τ s)] with t ht using
    hmo (b.pos s hs) ((b.pos s hs).trans_le ht) ht

end Along

variable [IsFiniteMeasure ν] [NullSingletonClass ν]

/-- Free energy for the circle from a nonnegative derivative at all positive
times. It suffices to approach zero along an arbitrary positive sampling. -/
theorem circle_with_equality_of_rate_along (a : Evolution n γ Circle (circleModes ν ρ))
    (hrate : ∀ s, 0 < s → 0 ≤ a.rate s)
    (b : Along a)
    (hn : 0 < n)
    (hl : ∀ s, 0 < s → ∀ x, L ≤ a.V s x)
    (hex : ∀ s, 0 < s → ∀ x, a.V s x =
      ∑' k : ℕ, (abelMode (circleModes ν ρ) s k * (x : ℂ) ^ (k + 1)).re)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let W := gibbsWeight γ (chordProduct (n := n)) ρ (circlePotential ν ρ)
    let lhs := γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) +
      (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) - dysonCost n γ
    let rhs := 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ
    0 < (∫ x, W x ∂μ) ∧ lhs ≤ rhs ∧
    (lhs = rhs ↔ log (∫ x, W x ∂μ) = angleCost n γ + γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) ∧
      P =ᵐ[μ] fun x => W x / ∫ y, W y ∂μ) := by
  have hd := distinct_ae (n := n) ν
  have he := hd.mono fun x hx => congrArg (fun r => P x * r) (pairSum_eq hx)
  have hU : Integrable (fun y => ρ y * circlePotential ν ρ y) ν := by
    obtain ⟨A, _, hu⟩ := b.data.potentialBound
    refine (b.data.finite.norm.mul_const (|L| + |A|)).mono'
      (b.data.density.mul b.data.potential).aestronglyMeasurable ?_
    filter_upwards [b.data.potentialLimit] with y hy
    have hly : L ≤ circlePotential ν ρ y :=
      ge_of_tendsto hy (eventually_mem_nhdsWithin.mono fun s hs => hl _ (b.pos s hs) y)
    rw [norm_mul, Real.norm_eq_abs (circlePotential ν ρ y)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [neg_le_abs L, abs_nonneg A], by linarith [hu y, le_abs_self A, abs_nonneg L]⟩)
      (norm_nonneg _)
  dsimp only
  rw [integral_congr_ae he]
  have hPI := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have hΔ := chordProduct_nonneg (n := n) (X := Circle)
  have hd' : ∀ᵐ x ∂Measure.pi (fun _ => ν), 0 < P x → 0 < chordProduct x :=
    hd.mono fun _ hx _ => chordProduct_pos hx
  have hs := (hm.pairing γ hn hP hp b.data.density b.data.nonneg b.data.potential
    hd' hPI h1 (hH.congr he) hU hS).1
  have hw : 0 ≤ᵐ[Measure.pi (fun _ : Fin n => ν)]
      gibbsWeight γ chordProduct ρ (circlePotential ν ρ) := by
    refine ae_of_all _ fun x => mul_nonneg (rpow_nonneg (hΔ x) _) ?_
    refine Finset.prod_nonneg fun i _ => mul_nonneg (exp_pos _).le ?_
    exact rpow_nonneg (div_nonneg (b.data.nonneg _) (Nat.cast_nonneg n)) _
  have hmass := mass_pos_of_support b.data.integrable (ae_of_all _ hp) hw h1 hs
  exact ⟨hmass, hm.freeEnergy hn hP hp b.data.density b.data.nonneg b.data.potential hΔ hd' hPI h1
    hE (hH.congr he) hU hS b.data.integrable (b.dual hrate hl hex hmass.ne')⟩

/-- Free energy for the circle from a nonnegative derivative at all positive
times. It suffices to approach zero along an arbitrary positive sampling. -/
theorem circle_of_rate_along (a : Evolution n γ Circle (circleModes ν ρ))
    (hrate : ∀ s, 0 < s → 0 ≤ a.rate s)
    (b : Along a)
    (hn : 0 < n)
    (hl : ∀ s, 0 < s → ∀ x, L ≤ a.V s x)
    (hex : ∀ s, 0 < s → ∀ x, a.V s x =
      ∑' k : ℕ, (abelMode (circleModes ν ρ) s k * (x : ℂ) ^ (k + 1)).re)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) + (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) -
      dysonCost n γ ≤ 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ := by
  exact (circle_with_equality_of_rate_along a hrate b hn hl hex hP hp hm h1 hE hH hS).2.1

/-- The identity sampling gives the version with full boundary data. -/
theorem circle_of_rate (a : Evolution n γ Circle (circleModes ν ρ))
    (hrate : ∀ s, 0 < s → 0 ≤ a.rate s)
    (bd : BoundaryInputs ν a.ref γ chordProduct ρ (circlePotential ν ρ) a.V a.p (angleCost n γ))
    (hn : 0 < n)
    (hl : ∀ s, 0 < s → ∀ x, L ≤ a.V s x)
    (hex : ∀ s, 0 < s → ∀ x, a.V s x =
      ∑' k : ℕ, (abelMode (circleModes ν ρ) s k * (x : ℂ) ^ (k + 1)).re)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => ν) ν P ρ)
    (h1 : ∫ x, P x ∂Measure.pi (fun _ : Fin n => ν) = 1)
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ : Fin n => ν))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ : Fin n => ν))
    (hS : Integrable (fun y => ρ y * log (ρ y)) ν) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    γ * (∫ y, ρ y * circlePotential ν ρ y ∂ν) + (1 - γ) * (∫ y, ρ y * log (ρ y) ∂ν) -
      dysonCost n γ ≤ 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ := by
  exact circle_of_rate_along a hrate ⟨id, fun _ hs => hs, tendsto_id, bd⟩
    hn hl hex hP hp hm h1 hE hH hS

end Thermal

namespace Thermal.Cayley

variable {n : ℕ} {P : (Fin n → ℝ) → ℝ} {ρ : ℝ → ℝ} {γ : ℝ}

/-- Reduction to the derivative sign for the evolution with sampled limits. -/
theorem allLine_of_rate_along {L : ℝ}
    (a : Evolution n (min γ 1) Circle (circleModes angle (density ρ)))
    (hrate : ∀ s, 0 < s → 0 ≤ a.rate s)
    (bd : Along a)
    (hl : ∀ s, 0 < s → ∀ x, L ≤ a.V s x)
    (hex : ∀ s, 0 < s → ∀ x, a.V s x =
      ∑' k : ℕ, (abelMode (circleModes angle (density ρ)) s k * (x : ℂ) ^ (k + 1)).re)
    (hn : 0 < n)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x) (h1 : ∫ x, P x ∂Measure.pi (fun _ => volume) = 1)
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume P ρ)
    (hmom : Integrable fun x => ρ x * log (1 + |x|))
    (hent : Integrable fun x => ρ x * log⁺ (ρ x))
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ => volume))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ => volume)) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    γ * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) + (1 - γ) * (∫ x, ρ x * log (ρ x)) -
      cost n γ ≤ 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ := by
  have h : LineData P ρ := ⟨hn, hP, hp, h1, hρ, h0, hm, hmom, hent, hE, hH⟩
  have hν : NullSingletonClass angle := Weighted.haar_nullSingleton angle
  obtain ⟨hJ', hH', hS', -⟩ := h.transfer γ
  exact h.all_temperatures (circle_of_rate_along a hrate bd hn hl hex
    (measurable_joint hP) (joint_nonneg hp) (marginal hP hρ hm) h.joint_mass hJ' hH' hS')

/-- The full boundary-limit version. -/
theorem allLine_of_rate {L : ℝ}
    (a : Evolution n (min γ 1) Circle (circleModes angle (density ρ)))
    (hrate : ∀ s, 0 < s → 0 ≤ a.rate s)
    (bd : BoundaryInputs angle a.ref (min γ 1) chordProduct (density ρ)
      (circlePotential angle (density ρ)) a.V a.p (angleCost n (min γ 1)))
    (hl : ∀ s, 0 < s → ∀ x, L ≤ a.V s x)
    (hex : ∀ s, 0 < s → ∀ x, a.V s x =
      ∑' k : ℕ, (abelMode (circleModes angle (density ρ)) s k * (x : ℂ) ^ (k + 1)).re)
    (hn : 0 < n)
    (hP : Measurable P) (hp : ∀ x, 0 ≤ P x) (h1 : ∫ x, P x ∂Measure.pi (fun _ => volume) = 1)
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hm : HasSummedMarginal (Measure.pi fun _ : Fin n => volume) volume P ρ)
    (hmom : Integrable fun x => ρ x * log (1 + |x|))
    (hent : Integrable fun x => ρ x * log⁺ (ρ x))
    (hE : Integrable (fun x => P x * log (P x)) (Measure.pi fun _ => volume))
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ => volume)) :
    let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    γ * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) + (1 - γ) * (∫ x, ρ x * log (ρ x)) -
      cost n γ ≤ 2 * γ * (∫ x, P x * pairSum x ∂μ) + ∫ x, P x * log (P x) ∂μ := by
  exact allLine_of_rate_along a hrate ⟨id, fun _ hs => hs, tendsto_id, bd⟩
    hl hex hn hP hp h1 hρ h0 hm hmom hent hE hH

end Thermal.Cayley
