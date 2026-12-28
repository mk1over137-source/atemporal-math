/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.KornHarmonic
import Rigidity.CZSplit

/-!
# Lemma 2.5 for `1 < p < ∞` (reduction of Korn's inequality to harmonic functions)

`korn_harmonic_Lp`: if `u ∈ L¹_loc(Ω;ℝᵈ)` has weak gradient `G ∈ L^p(Ω)`, `Ω` open and bounded, then
`u = w + z` componentwise, `w` smooth and harmonic, and every entry of `Dz` is bounded in
`L^p(Ω)` by `3 C(d,p) ∑_{k,l} ‖(Eu)_{kl}‖_{L^p(Ω)}`.  As for `p = 2` (`KornHarmonic.korn_harmonic`),
`Δuⱼ = div fⱼ` with `f = 2Eu − Id Tr Eu`, now combined with `CZ.harmonic_split_Lp`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

namespace Rigidity
namespace KornHarmonic

open HarmonicSplit CZ

variable {d : ℕ} [NeZero d]

/-- **Lemma 2.5, `1 < p < ∞`.** -/
theorem korn_harmonic_Lp {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p : ℝ} (hp : 1 < p) {u : E d → E d}
    (hu : ∀ j, LocallyIntegrableOn (fun x => u x j) Ω volume)
    {G : Fin d → Fin d → E d → ℝ}
    (hG : ∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω)
    (hGp : ∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) :
    ∃ (w z : E d → E d) (Gz : Fin d → Fin d → E d → ℝ),
      (∀ j, (fun x => u x j) =ᵐ[volume.restrict Ω] (fun x => w x j + z x j)) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun x => w x j) Ω) ∧
      (∀ j, InnerProductSpace.HarmonicOnNhd (fun x => w x j) Ω) ∧
      (∀ j, LocallyIntegrableOn (fun x => z x j) Ω volume) ∧
      (∀ i j, MemLp (Gz i j) (ENNReal.ofReal p) (volume.restrict Ω)) ∧
      (∀ i j, DeGiorgi.HasWeakPartialDeriv i (Gz i j) (fun x => z x j) Ω) ∧
      (∀ i j, DeGiorgi.HasWeakPartialDeriv i (fun x => G i j x - Gz i j x)
        (fun x => w x j) Ω) ∧
      ∀ i j, eLpNorm (Gz i j) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal (3 * czConst d p) * ∑ k, ∑ l,
          eLpNorm (fun x => (G k l x + G l k x) / 2) (ENNReal.ofReal p) (volume.restrict Ω) := by
  classical
  set μ := volume.restrict Ω with hμ
  set P := ENNReal.ofReal p with hPdef
  have hP1 : (1 : ℝ≥0∞) ≤ P := by
    rw [hPdef, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  set f : Fin d → Fin d → E d → ℝ := fun i j x =>
    G i j x + G j i x - (if i = j then ∑ k, G k k x else 0) with hf_def
  have hf : ∀ i j, MemLp (f i j) P μ := by
    intro i j
    have h1 := (hGp i j).add (hGp j i)
    by_cases h : i = j
    · have h2 : MemLp (fun x => ∑ k, G k k x) P μ := memLp_finsetSum _ fun k _ => hGp k k
      have := h1.sub h2
      convert this using 1
      ext x; simp [hf_def, h]
    · convert h1 using 1
      ext x; simp [hf_def, h]
  have hGl : ∀ i j, LocallyIntegrableOn (G i j) Ω volume := fun i j =>
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hGp i j).locallyIntegrable hP1)
  have hex : ∀ j, ∃ (wj zj : E d → ℝ) (Gzj : Fin d → E d → ℝ),
      (fun x => u x j) =ᵐ[μ] (fun x => wj x + zj x) ∧
      ContDiffOn ℝ ∞ wj Ω ∧ InnerProductSpace.HarmonicOnNhd wj Ω ∧
      LocallyIntegrableOn zj Ω volume ∧ (∀ i, MemLp (Gzj i) P μ) ∧
      (∀ i, DeGiorgi.HasWeakPartialDeriv i (Gzj i) zj Ω) ∧
      (∀ i, DeGiorgi.HasWeakPartialDeriv i (fun x => G i j x - Gzj i x) wj Ω) ∧
      eLpNorm (nrm1 Gzj) P μ ≤ ENNReal.ofReal (czConst d p) *
        eLpNorm (nrm1 fun i => f i j) P μ := fun j =>
    harmonic_split_Lp hΩ hb hp (hu j) (fun i => hGl i j) (fun i => hG i j) (fun i => hf i j)
      (fun φ h1 h2 h3 => weak_eq hΩ hG hGl j (φ := φ) ⟨h1, h2, h3⟩)
  choose wj zj Gzj h1 h2 h3 h4 h5 h6 h7 h8 using hex
  refine ⟨fun x => WithLp.toLp 2 (fun j => wj j x), fun x => WithLp.toLp 2 (fun j => zj j x),
    fun i j => Gzj j i, h1, h2, h3, h4, fun i j => h5 j i, fun i j => h6 j i,
    fun i j => h7 j i, fun i j => ?_⟩
  -- the estimate
  set S : Fin d → Fin d → E d → ℝ := fun k l x => (G k l x + G l k x) / 2 with hS
  have hSm : ∀ k l, AEStronglyMeasurable (S k l) μ := fun k l =>
    (((hGp k l).add (hGp l k)).const_mul (1 / 2)).aestronglyMeasurable.congr
      (Eventually.of_forall fun x => by simp only [hS, Pi.add_apply]; ring)
  -- `|f|₁ ≤ 3 ∑ |S|` pointwise
  have hpt : ∀ x, ‖nrm1 (fun i => f i j) x‖ ≤ (3 : ℝ) * ∑ k, ∑ l, |S k l x| := by
    intro x
    have hS0 : 0 ≤ ∑ k, ∑ l, |S k l x| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [Real.norm_of_nonneg (nrm1_nonneg _ x)]
    have hdiag : ∀ k, |S k k x| = |G k k x| := fun k => by simp [hS]
    have hrow : ∀ i, |f i j x| ≤ 2 * |S i j x| + (if i = j then ∑ k, |S k k x| else 0) := by
      intro i
      have e : G i j x + G j i x = 2 * S i j x := by simp only [hS]; ring
      simp only [hf_def]
      split_ifs with hij
      · calc |G i j x + G j i x - ∑ k, G k k x| ≤ |G i j x + G j i x| + |∑ k, G k k x| :=
              abs_sub _ _
          _ ≤ 2 * |S i j x| + ∑ k, |S k k x| := by
              rw [e, abs_mul, abs_two]
              gcongr
              exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq
                (Finset.sum_congr rfl fun k _ => (hdiag k).symm))
      · rw [sub_zero, add_zero, e, abs_mul, abs_two]
    have h1 : nrm1 (fun i => f i j) x ≤ 2 * ∑ i, |S i j x| + ∑ k, |S k k x| := by
      unfold nrm1
      calc ∑ i, |f i j x| ≤ ∑ i, (2 * |S i j x| + (if i = j then ∑ k, |S k k x| else 0)) :=
            Finset.sum_le_sum fun i _ => hrow i
        _ = 2 * ∑ i, |S i j x| + ∑ k, |S k k x| := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
            simp
    have h2 : ∑ i, |S i j x| ≤ ∑ k, ∑ l, |S k l x| := Finset.sum_le_sum fun k _ =>
      Finset.single_le_sum (f := fun l => |S k l x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 : ∑ k, |S k k x| ≤ ∑ k, ∑ l, |S k l x| := Finset.sum_le_sum fun k _ =>
      Finset.single_le_sum (f := fun l => |S k l x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    linarith
  have hnrm : eLpNorm (nrm1 fun i => f i j) P μ ≤ 3 * ∑ k, ∑ l, eLpNorm (S k l) P μ := by
    refine (eLpNorm_mono_real (aestronglyMeasurable_nrm1 fun i => (hf i j).aestronglyMeasurable)
      hpt).trans ?_
    have e : (fun x => (3 : ℝ) * ∑ k, ∑ l, |S k l x|) = (3 : ℝ) • ∑ k, ∑ l, fun x => |S k l x| := by
      funext x; simp [Finset.sum_apply]
    refine (le_of_eq (congrArg (fun F => eLpNorm F P μ) e)).trans ?_
    have h3 : ‖(3 : ℝ)‖ₑ = 3 := by
      rw [Real.eNorm_of_nonneg (by norm_num)]; exact ENNReal.ofReal_ofNat 3
    rw [eLpNorm_const_smul, h3]
    refine mul_le_mul' le_rfl ((eLpNorm_sum_le hP1).trans (Finset.sum_le_sum fun k _ =>
      (eLpNorm_sum_le hP1).trans (le_of_eq (Finset.sum_congr rfl fun l _ =>
        eLpNorm_congr_norm_ae (hSm k l).norm (hSm k l)
          (Eventually.of_forall fun x => by simp)))))
  have hcomp : eLpNorm (Gzj j i) P μ ≤ eLpNorm (nrm1 (Gzj j)) P μ :=
    eLpNorm_mono_real (h5 j i).aestronglyMeasurable fun x => by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun k => |Gzj j k x|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
  calc eLpNorm (Gzj j i) P μ ≤ eLpNorm (nrm1 (Gzj j)) P μ := hcomp
    _ ≤ ENNReal.ofReal (czConst d p) * eLpNorm (nrm1 fun i => f i j) P μ := h8 j
    _ ≤ ENNReal.ofReal (czConst d p) * (3 * ∑ k, ∑ l, eLpNorm (S k l) P μ) :=
        mul_le_mul' le_rfl hnrm
    _ = ENNReal.ofReal (3 * czConst d p) * ∑ k, ∑ l, eLpNorm (S k l) P μ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring

end KornHarmonic
end Rigidity
