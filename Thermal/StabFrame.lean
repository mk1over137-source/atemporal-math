/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabCoercive
public import Thermal.StabCenterTransfer

@[expose] public section

/-!
# Entropy and distance in every centred frame
-/

open MeasureTheory Filter Real
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Stability

variable {n : ℕ} {γ s : ℝ} {t : ℕ → ℂ}

open Mobius Set

variable {ν : Measure Circle} [ν.IsHaarMeasure]

/-- The reference ensemble pulled back along a common disk shift. -/
def reference {a : ℂ} (ha : ‖a‖ < 1) (γ : ℝ) (x : Fin n → Circle) : ℝ :=
  jac a x * Sharp.P n γ (shifts ha x)

theorem reference_measurable {a : ℂ} (ha : ‖a‖ < 1) (hγ : 0 < γ) :
    Measurable (reference (n := n) ha γ) :=
  ((jac_continuous ha).mul ((Sharp.P_continuous n hγ.le).comp
    (shifts_continuous ha))).measurable

private theorem distance {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {η : Measure Y} {T : X → Y} {J P : X → ℝ} {Q R : Y → ℝ}
    (h : Cayley.Jacobian μ η T J) (hQ : Measurable Q) (hR : Measurable R)
    (hp : ∀ x, J x * Q (T x) = P x) :
    (∫ x, |P x - J x * R (T x)| ∂μ) = ∫ y, |Q y - R y| ∂η := by
  rw [h.integral (g := fun y => |Q y - R y|) (hQ.sub hR).abs]
  apply integral_congr_ae
  filter_upwards with x
  rw [← hp x, ← mul_sub, abs_mul, abs_of_pos (h.positive x)]

/-- The same constant works in every frame in which the first moment vanishes.
It controls the sum of the joint and marginal relative entropies. -/
theorem centred (hν : ν.real univ = 2 * π) (hγ : 0 < γ) (hg : γ < 1) (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → (∫ z, ρ z • (z : ℂ) ∂ν) = 0 → deficit ν γ P ρ < c →
      c * (joint ν γ P + marginal ν n ρ) ≤ deficit ν γ P ρ ∧
      c * joint ν γ P ≤ deficit ν γ P ρ ∧ deficit ν γ P ρ ≤ joint ν γ P ∧
      (∫ x, |P x - Sharp.P n γ x| ∂Measure.pi (fun _ => ν)) ≤
        √(2 * deficit ν γ P ρ / c) := by
  obtain ⟨c, hc, h⟩ := coercive hν hγ hg hn
  refine ⟨c, hc, ?_⟩
  intro P ρ d hz hf
  simp only [Complex.real_smul] at hz
  have hb := h P ρ d (by simp [circleModes, hz]) hf
  have hk := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (d.marginal_nonneg hν hn) (a := joint ν γ P)) hc.le).trans hb
  refine ⟨hb, hk, d.upper hν hγ hg hn, le_sqrt_of_sq_le ?_⟩
  refine (joint_pinsker ν hν hγ.le d.hp d.h1 d.hE d.hH).trans ?_
  rw [le_div_iff₀ hc]
  linarith only [hk]

/-- Theorem S8 on the circle, including control of distance in the original
coordinates. The theorem `centred` applies to any other centred representative. -/
theorem circle_stability (hν : ν.real univ = 2 * π) (hγ : 0 < γ) (hg : γ < 1) (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → deficit ν γ P ρ < c →
      ∃ (a : ℂ) (ha : ‖a‖ < 1),
        (∫ z, movedDensity ha ρ z • (z : ℂ) ∂ν) = 0 ∧
        c * joint ν γ (movedJoint ha P) ≤ deficit ν γ P ρ ∧
        deficit ν γ P ρ ≤ joint ν γ (movedJoint ha P) ∧
        (∫ x, |P x - reference ha γ x| ∂Measure.pi (fun _ => ν)) ≤
          √(2 * deficit ν γ P ρ / c) := by
  obtain ⟨c, hc, h⟩ := centred hν hγ hg hn
  refine ⟨c, hc, ?_⟩
  intro P ρ d hf
  let := Weighted.haar_nullSingleton ν
  obtain ⟨a, ha, he⟩ := exists_density_center (d.density_integrable hn) d.h0
  rw [← moved_moment ha ρ ν] at he
  obtain ⟨d', hd⟩ := d.move hn γ ha
  obtain ⟨-, hl, hu, hL⟩ := h _ _ d' he (hd.trans_lt hf)
  rw [hd] at hl hu hL
  refine ⟨a, ha, he, hl, hu, ?_⟩
  exact (distance (configuration ν ha) d'.hP (Sharp.P_continuous n hγ.le).measurable
    (pull_joint ha P)).trans_le hL

/-- Deficit in the original line coordinates, each unordered pair counted once. -/
def lineDeficit (γ : ℝ) (P : (Fin n → ℝ) → ℝ) (ρ : ℝ → ℝ) : ℝ :=
  let μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
  2 * γ * (∫ x, P x * pairSum x ∂μ) + (∫ x, P x * log (P x) ∂μ) -
    (γ * (∫ x, ∫ y, ρ x * ρ y * -log |x - y|) +
      (1 - γ) * (∫ x, ρ x * log (ρ x)) - dysonCost n γ)

/-- Theorem S8 on the line. The entropy is computed after transport to the
centred circle, the distance in the original coordinates. -/
theorem line_stability (hγ : 0 < γ) (hg : γ < 1) (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : (Fin n → ℝ) → ℝ) (ρ : ℝ → ℝ),
      Cayley.LineData P ρ → lineDeficit γ P ρ < c →
      ∃ (a : ℂ) (ha : ‖a‖ < 1),
        (∫ z, movedDensity ha (Cayley.density ρ) z • (z : ℂ) ∂Cayley.angle) = 0 ∧
        c * joint Cayley.angle γ (movedJoint ha (Cayley.joint P)) ≤ lineDeficit γ P ρ ∧
        lineDeficit γ P ρ ≤ joint Cayley.angle γ (movedJoint ha (Cayley.joint P)) ∧
        (∫ x, |P x - Cayley.det x * reference ha γ (Cayley.points x)|
          ∂Measure.pi (fun _ => volume)) ≤ √(2 * lineDeficit γ P ρ / c) := by
  have hν : Cayley.angle.real univ = 2 * π := by
    rw [Measure.real, Cayley.angle_mass, ENNReal.toReal_ofReal two_pi_pos.le]
  obtain ⟨c, hc, h⟩ := circle_stability hν hγ hg hn
  refine ⟨c, hc, ?_⟩
  intro P ρ d hf
  obtain ⟨d', hd, -⟩ := d.to_circle γ
  change deficit _ _ _ _ = lineDeficit γ P ρ at hd
  obtain ⟨a, ha, he, hl, hu, hL⟩ := h _ _ d' (hd.trans_lt hf)
  rw [hd] at hl hu hL
  refine ⟨a, ha, he, hl, hu, ?_⟩
  exact (distance Cayley.configuration_change d'.hP (reference_measurable ha hγ)
    (Cayley.pull_joint P)).trans_le hL

end Thermal.Stability
