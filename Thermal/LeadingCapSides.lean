/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapMajorant

@[expose] public section

/-!
# The two sides of a moving cutoff

The separating radius need not converge. Both sides eventually contain
the images of all fixed coordinates except for their exceptional pole.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

/-- A moving cutoff away from the limiting pole of the change of variables. -/
structure Side (a : ℕ → ℂ) (I : ℕ → Set Circle) (p : Circle) : Prop where
  tends : Tendsto a atTop (𝓝 (conj (p : ℂ)))
  inside : ∀ᶠ k in atTop, ‖a k‖ < 1
  aligned : ∀ᶠ k in atTop, radial (a k) p
  measurable : ∀ k, MeasurableSet (I k)
  away : ∀ᶠ k in atTop, ∀ z ∈ I k, 3 / 4 ≤ dist z p
  enters : ∀ y, y ≠ p → ∀ᶠ k in atTop, move (a k) y ∈ I k

variable {x t : ℕ → ℝ}

theorem heavy_side (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4)) :
    Side (fun k => poleAt (x k)) (fun k => (Metric.ball (1 : Circle) (t k))ᶜ) 1 := by
  have h₀ := hx.eventually (eventually_ge_atTop 0)
  have hi := h₀.mono fun _ hk => poleAt_internal hk
  have hp : Tendsto (fun k => poleAt (x k)) atTop (𝓝 (conj ((1 : Circle) : ℂ))) := by
    simpa only [Circle.coe_one, map_one] using pole_tendsto hx
  refine ⟨hp, hi, h₀.mono fun _ hk => radial_pole hk,
    fun _ => measurableSet_ball.compl, ?_, ?_⟩
  · filter_upwards [ht] with k hk z hz
    exact hk.1.trans (not_lt.mp fun h => hz (Metric.mem_ball.mpr h))
  intro y hy
  have h := (move_tendsto hp hi hy).dist (tendsto_const_nhds (x := (1 : Circle)))
  rw [distance_opposite] at h
  filter_upwards [ht, h.eventually (eventually_gt_nhds (by norm_num : (5 / 4 : ℝ) < 2))]
    with k hk h'
  exact fun he => (hk.2.trans_lt h').not_ge (Metric.mem_ball.mp he).le

theorem singleton_side (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4)) :
    Side (fun k => -poleAt (x k)) (fun k => Metric.ball (1 : Circle) (t k)) (-1) := by
  have h₀ := hx.eventually (eventually_ge_atTop 0)
  have hi := h₀.mono fun _ hk => opposite (poleAt_internal hk)
  have hp : Tendsto (fun k => -poleAt (x k)) atTop (𝓝 (conj ((-1 : Circle) : ℂ))) := by
    simpa only [Circle.coe_neg, Circle.coe_one, map_neg, map_one] using (pole_tendsto hx).neg
  refine ⟨hp, hi, h₀.mono fun _ hk => (radial_pole hk).neg, fun _ => measurableSet_ball, ?_, ?_⟩
  · filter_upwards [ht] with k hk z hz
    have h := dist_triangle (-1 : Circle) z 1
    rw [distance_opposite, dist_comm (-1) z] at h
    linarith only [h, (Metric.mem_ball.mp hz).trans_le hk.2]
  intro y hy
  have h := move_tendsto hp hi hy
  rw [neg_neg, tendsto_iff_dist_tendsto_zero] at h
  filter_upwards [ht, h.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 3 / 4))]
    with k hk h'
  exact Metric.mem_ball.mpr (h'.trans_le hk.1)

/-- All coordinates in one assigned block obey the cutoff. -/
def allowed (n : ℕ) (a : ℂ) (I : Set Circle) : Set (Fin n → Circle) :=
  {z | ∀ i, move a (z i) ∈ I}

theorem allowed_measurable (n : ℕ) (a : ℂ) {I : Set Circle} (hI : MeasurableSet I) :
    MeasurableSet (allowed n a I) := by
  rw [allowed, ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    ((move_continuous a).comp (continuous_apply i)).measurable hI

theorem Side.eventually_allowed {n : ℕ} {a : ℕ → ℂ} {I : ℕ → Set Circle}
    {p : Circle} (h : Side a I p) {z : Fin n → Circle} (hz : ∀ i, z i ≠ p) :
    ∀ᶠ k in atTop, z ∈ allowed n (a k) (I k) :=
  eventually_all.mpr fun i => h.enters (z i) (hz i)

end Thermal.Stability.Rate.Leading.Cap
