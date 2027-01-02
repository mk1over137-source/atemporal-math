/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularBoundary
public import Thermal.AngularGain

@[expose] public section

/-!
# Analytic tests from the normalized backward Taylor tails
-/

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology
open Complex (I)

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

open Thermal.Outer Filter

/-- A one-coordinate power series gives a valid boundary test without
choosing a Hilbert space representation. -/
theorem disk_series (c : ℕ → ℂ) (hc : Summable fun j => ‖c j‖) (i : Fin n) :
    ∃ u : Boundary n, Disk u ∧ ∀ x, u x = ∑' j : ℕ, c j * (x i : ℂ) ^ j := by
  let m := fun j => c j • (X i ^ j : MvPolynomial (Fin n) ℂ)
  have he (j : ℕ) (x : Fin n → Circle) : ev (m j) x = c j * (x i : ℂ) ^ j := by
    rw [show m j = _ from rfl, map_smul, smul_apply, smul_eq_mul]
    change c j * eval _ (X i ^ j) = _
    rw [map_pow, eval_X]
  have hs : Summable fun j => ev (m j) := by
    refine Summable.of_norm_bounded hc fun j => (ContinuousMap.norm_le _ (norm_nonneg _)).mpr ?_
    intro x
    simp [he, norm_pow, Circle.norm_coe]
  refine ⟨∑' j, ev (m j), ⟨fun r => ∑ j ∈ Finset.range r, m j, ?_⟩, ?_⟩
  · simp_rw [map_sum]
    exact hs.hasSum.tendsto_sum_nat
  intro x
  have h : HasSum (fun j => ev (m j) x) ((∑' j, ev (m j)) x) :=
    (ContinuousMap.evalCLM ℂ x).hasSum hs.hasSum
  simp_rw [he] at h
  exact h.tsum_eq.symm

variable {p : Circle → ℝ}

theorem disk_ratio (B : Factor p) (k : ℕ) (i : Fin n) :
    ∃ u : Boundary n, Disk u ∧ ∀ x, (x i : ℂ) ^ (k+1) * u x = ratioTerm B (x i) k := by
  obtain ⟨a, ha, ea⟩ := disk_series B.inv.coeff B.inv.finite i
  obtain ⟨b, hb, eb⟩ := disk_series (fun j => B.b.coeff (j+(k+1)))
    ((summable_nat_add_iff _).mpr B.b.finite) i
  refine ⟨a*b, ha.mul hb, fun x => ?_⟩
  have h : a x = Complex.exp (-(B.g (x i))) := (ea x).trans (B.inv.eval (x i)).tsum_eq
  rw [mul_apply, h, eb, ratioTerm, rem, Complex.exp_neg, div_eq_inv_mul, mul_left_comm,
    ← tsum_mul_left]
  congr 1
  refine tsum_congr fun j => ?_
  unfold wave
  rw [pow_add]
  ring

/-- A summable uniform majorant for the remainders divided by the outer factor. -/
theorem ratio_bound (B : Factor p) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ k z, ‖ratioTerm B z k‖ ≤ a k := by
  let M := ∑' j, ‖B.inv.coeff j‖
  let c := fun k => ∑' j : ℕ, ‖B.b.coeff (j+(k+1))‖
  have hc : Summable c := (hardy_tails (fun j => norm_nonneg (B.b.coeff j))
    B.b.degree).summable.congr fun k => shifted_sum (fun j => ‖B.b.coeff j‖) (k+1)
  refine ⟨fun k => M * c k, hc.mul_left M, fun k z => ?_⟩
  rw [ratioTerm, div_eq_inv_mul, ← Complex.exp_neg, norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
  · rw [← (B.inv.eval z).tsum_eq]
    have hh : Summable fun j => ‖B.inv.coeff j * (z : ℂ)^j‖ := by simpa using B.inv.finite
    simpa [M] using norm_tsum_le_tsum_norm hh
  · unfold rem c
    have hh : Summable fun j => ‖wave B.b.coeff z (j+(k+1))‖ := by
      simp_rw [wave_norm]
      exact (summable_nat_add_iff (k+1)).mpr B.b.finite
    simpa only [wave_norm] using norm_tsum_le_tsum_norm hh

theorem gain_bound (B : Factor p) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ k z, ‖gain (ratioTerm B z k)‖ ≤ b k := by
  obtain ⟨a, ha, he⟩ := ratio_bound B
  have ha' (k) : 0 ≤ a k := (norm_nonneg _).trans (he k 1)
  refine ⟨_, ha.mul_left (2 + ∑' k, a k), fun k z => ?_⟩
  have hk := he k z
  have hl := hk.trans (ha.le_tsum k (fun j _ => ha' j))
  unfold gain
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    Real.norm_of_nonneg (sq_nonneg _), sq, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hk)
    (by norm_num)) (mul_le_mul hl hk (norm_nonneg _) (le_trans (norm_nonneg _) hl))


end Thermal.Angle
