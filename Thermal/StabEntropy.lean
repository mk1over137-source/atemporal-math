/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabModes
public import Thermal.StabTangentLimit
public import Thermal.StabTangentJoint

@[expose] public section

/-!
# Entropy bounds in a circular frame
-/

open MeasureTheory Filter Real
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Stability

variable {n : ℕ} {γ s : ℝ} {t : ℕ → ℂ}

open Poisson Set

variable {ν : Measure Circle} [ν.IsHaarMeasure] {ρ : Circle → ℝ}
    {P : (Fin n → Circle) → ℝ}

theorem CircleData.marginal_nonneg (d : CircleData ν P ρ)
    (hν : ν.real univ = 2 * π) (hn : 0 < n) :
    0 ≤ marginal ν n ρ := by
  have h := marginal_pinsker ν hν hn d.h0 d.mass_eq d.hS
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) (by positivity)

theorem CircleData.upper (d : CircleData ν P ρ)
    (hν : ν.real univ = 2 * π) (hγ : 0 < γ) (hg : γ < 1) (hn : 0 < n) :
    deficit ν γ P ρ ≤ joint ν γ P := by
  have hx := d.mass_eq
  have hi := Integrable.of_integral_ne_zero (hx.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have ht := finite hi d.h0 d.hS
  let a := evolution ν hν hγ.le hg.le ht (fun _ => p_positive ν d.h0 hn hx)
  obtain ⟨b⟩ : Nonempty (Along a) := boundary ν hν hγ.le hg.le d.hρ d.h0 d.hS hn hx
  obtain ⟨A, hA, -⟩ := V_bounded hi d.h0 d.hS
  have he := b.energy (L := -A) (fun r _ x => (abs_le.mp (hA r x)).1)
    (fun _ hr _ => ite_eq_left hr)
  rw [deficit_eq ν γ hn, he]
  exact (sub_le_self _ (mul_nonneg hγ.le (tsum_nonneg fun k => by positivity))).trans
    (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hg.le) (d.marginal_nonneg hν hn)))

/-- Combined entropy used to normalise a hypothetical sequence of counterexamples. -/
def size (ν : Measure Circle) (γ : ℝ) (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ) :=
  joint ν γ P + marginal ν n ρ

/-- Excess mass of the tilted reference density over one. -/
def error (ν : Measure Circle) (n : ℕ) (γ : ℝ) (ρ : Circle → ℝ) :=
  (∫ x, comparison n γ ρ x ∂Measure.pi (fun _ => ν)) - 1

/-- Compare the sum of both entropies to the deficit and the two errors. -/
theorem CircleData.compare (d : CircleData ν P ρ)
    (hγ : 0 < γ) (hg : γ < 1) (hn : 0 < n) :
    γ * size ν γ P ρ ≤ 2 * deficit ν γ P ρ +
      2 * γ * (∫ x, ρ x * circlePotential ν ρ x ∂ν) + (2 - γ) * error ν n γ ρ := by
  obtain ⟨ha, hb⟩ := marginal_le_joint_add_log ν hγ.le hn d.hρ d.h0 d.hP d.hp
    d.hm d.h1 d.hE d.hH d.hS
  have h : marginal ν n ρ - joint ν γ P ≤ error ν n γ ρ :=
    sub_le_iff_le_add'.mpr (hb.trans (add_le_add_right (log_le_sub_one_of_pos ha) _))
  rw [deficit_eq ν γ hn]
  unfold size
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 - γ by linarith)]

end Thermal.Stability
