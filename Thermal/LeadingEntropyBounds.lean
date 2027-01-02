/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingWindow
public import Thermal.LeadingEntropyMix

@[expose] public section

/-!
# Logarithmic upper costs in a selected window
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius

variable {ν : Measure Circle} {m n : ℕ} {x γ c L K : ℝ} {a b : ℂ}
  {u v : Circle → ℝ} {w : Window m}

private theorem close_width (hx : 0 ≤ x) (ha : ‖a‖ < 1) (hb : ‖b‖ = 1 - width x)
    (h : ‖pole b a‖ ≤ 1 / 2) : width x ^ 2 / 16384 ≤ 1 - ‖a‖ ^ 2 := by
  have hd : 0 < width x := exp_pos _
  have hd' : width x ≤ 1 := exp_le_one_iff.mpr (by linarith only [hx])
  have ht := fitted_width (by linarith only [hd, hb] : ‖b‖ < 1) ha h
  linarith only [ht, hb, hd, mul_le_mul_of_nonneg_left hd' hd.le]

theorem Selected.widths (s : Selected ν γ c L w) :
    width w.x ^ 2 / 16384 ≤ 1 - ‖w.a‖ ^ 2 ∧
      width w.x ^ 2 / 16384 ≤ 1 - ‖w.b‖ ^ 2 := by
  have hd : width w.x ≤ 1 := exp_le_one_iff.mpr (by linarith only [s.hx])
  exact ⟨close_width s.hx s.ha ((norm_neg _).trans (south_norm hd)) s.left,
    close_width s.hx s.hb (south_norm hd) s.right⟩

theorem relative_exception [ν.IsHaarMeasure] (hn : 0 < n) (ha : ‖a‖ < 1) (dv : Profile ν v)
    (hv : (∫ z, v z ∂ν) = n) (hw : width x ^ 2 / 16384 ≤ 1 - ‖a‖ ^ 2) :
    relative ν v (fun z => n * poissonP a z) ≤
      marginal ν n v + n * (x + log 16384 + 2 * log 2) := by
  have h (z : Circle) : -(x + log 16384 + 2 * log 2) ≤ log (K a z) := by
    have hl := width_log_lower (by norm_num) hw
    have hr := log_le_log (pole_denom ha z) ((pole_denom_upper a z).trans
      (show 1 + ‖a‖ ≤ 2 by linarith only [ha]))
    rw [log_K ha]
    linarith only [hl, hr]
  have hl := integral_mono (dv.mass.mul_const (-(x + log 16384 + 2 * log 2)))
    (log_K_integrable ha dv.mass) (fun z => mul_le_mul_of_nonneg_left (h z) (dv.nn z))
  rw [integral_mul_const, hv] at hl
  rw [relative_gap hn ha dv hv]
  linarith only [hl]

/-- Bound the potential of the retained density on the balanced side. -/
def keptPotentialCost (ν : Measure Circle) (m : ℕ) (x : ℝ) : ℝ :=
  (m + 1 : ℝ) * (x + log 32768) + fitCost ν m

theorem Selected.kept_potential [ν.IsHaarMeasure] (s : Selected ν γ c L w)
    (hν : ν.real univ = 2 * π) (hm : 0 < m) (du : CircleData ν w.Q u) :
    ∀ᵐ z ∂ν, |circlePotential ν u z| ≤ keptPotentialCost ν m w.x := by
  have h := (s.fit.change (same_intensity s.law du)).potential hν hm s.ha s.hb
    (by linarith only [s.small])
  filter_upwards [h] with z hz
  have hp : |circlePotential ν (pool m w.a w.b) z| ≤ (m + 1 : ℝ) * (w.x + log 32768) := by
    rw [pool_potential hν m s.ha s.hb]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, Nat.abs_cast]
    linarith only [pool_log_control s.hx s.ha s.widths.1 z, mul_le_mul_of_nonneg_left
      (pool_log_control s.hx s.hb s.widths.2 z) (Nat.cast_nonneg m)]
  rw [keptPotentialCost]
  linarith only [hp, (abs_sub_abs_le_abs_sub _ _).trans hz]

private theorem pairing_abs (dv : Profile ν v)
    (h : ∀ᵐ z ∂ν, |circlePotential ν u z| ≤ K) :
    |pairing ν v u| ≤ (∫ z, v z ∂ν) * K := by
  rw [pairing, ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (dv.mass.mul_const _) ?_
  filter_upwards [h] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dv.nn z)]
  exact mul_le_mul_of_nonneg_left hz (dv.nn z)

theorem exceptional_energy (du : Profile ν u) (dv : Profile ν v)
    (hu : (∫ z, u z ∂ν) = n) (hv : (∫ z, v z ∂ν) = n)
    (h : ∀ᵐ z ∂ν, |circlePotential ν u z| ≤ K) :
    pairing ν v v ≤ differenceEnergy ν v u + 3 * n * K := by
  have hl := pairing_abs du h
  have hr := pairing_abs dv h
  rw [hu] at hl
  rw [hv] at hr
  rw [differenceEnergy]
  linarith only [(abs_le.mp hl).1, (abs_le.mp hr).2]

end Thermal.Stability.Rate.Leading
