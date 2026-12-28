-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.HarmonicSplit
import Rigidity.BabyKorn

/-!
# Reduction to harmonic functions (Lemma 2.5 for `p = 2`)

For `u : ℝᵈ → ℝᵈ` with `uⱼ ∈ L²(Ω)` and weak partials `Gᵢⱼ = ∂ᵢ uⱼ ∈ L²(Ω)`, each component
satisfies `Δ uⱼ = div fⱼ` weakly with `f = 2 Eu - Id Tr Eu`.  Applying
`HarmonicSplit.harmonic_split` componentwise gives `u = w + z` with `w` harmonic and `z ∈ H¹₀`, and
`‖Dz‖₂² ≤ (4 + d²) ‖Eu‖₂²`.

The code was written by Claude Opus 5.5 and Claude Sonnet 5.5 (Anthropic), under the guidance
of the author.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


noncomputable section

namespace Rigidity.KornHarmonic

open HarmonicSplit

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Symmetry of second derivatives of a smooth function. -/
lemma pdf_pdf_comm {φ : E d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i j : Fin d) (x : E d) :
    HarmonicSplit.pdf (HarmonicSplit.pdf φ i) j x =
      HarmonicSplit.pdf (HarmonicSplit.pdf φ j) i x := by
  have hg1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have e : ∀ i j, HarmonicSplit.pdf (HarmonicSplit.pdf φ i) j x =
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    intro i j
    unfold HarmonicSplit.pdf
    have : DifferentiableAt ℝ (fderiv ℝ φ) x := (hg1.differentiable (by simp)) x
    rw [fderiv_clm_apply this (differentiableAt_const _)]
    simp
  rw [e, e]
  have hs : IsSymmSndFDerivAt ℝ φ x :=
    (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [hs]

omit [NeZero d] in
lemma isTest_pdf {Ω : Set (E d)} {φ : E d → ℝ} (h : IsTest Ω φ) (i : Fin d) :
    IsTest Ω (HarmonicSplit.pdf φ i) :=
  ⟨BabyKorn.pd_contDiff h.1 i, h.pd_compact i,
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))).trans h.2.2⟩

omit [NeZero d] in
/-- Pointwise algebra: `|2E - Id Tr E|² ≤ (4 + d²) |E|²`. -/
lemma pointwise_f (G : Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, (G i j + G j i - (if i = j then ∑ k, G k k else 0)) ^ 2 ≤
      (4 + (d : ℝ) ^ 2) * ∑ i, ∑ j, ((G i j + G j i) / 2) ^ 2 := by
  set T := ∑ k, G k k with hT
  have e : ∀ i j, (G i j + G j i - (if i = j then T else 0)) ^ 2 =
      4 * ((G i j + G j i) / 2) ^ 2 - 4 * T * (if i = j then G i i else 0) +
        (if i = j then T ^ 2 else 0) := by
    intro i j
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h]; ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← hT]
  have h1 : T ^ 2 ≤ d * ∑ i, G i i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun i => G i i)
    simpa [hT] using this
  have h2 : ∑ i, G i i ^ 2 ≤ ∑ i, ∑ j, ((G i j + G j i) / 2) ^ 2 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have : ((G i i + G i i) / 2) ^ 2 = G i i ^ 2 := by ring
    rw [← this]
    exact Finset.single_le_sum (f := fun j => ((G i j + G j i) / 2) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  set A := ∑ i, ∑ j, ((G i j + G j i) / 2) ^ 2
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h3 : T ^ 2 ≤ d * A := h1.trans (mul_le_mul_of_nonneg_left h2 hd)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left h3 hd, sq_nonneg T]

omit [NeZero d] in
/-- The weak equation `Δ uⱼ = div fⱼ`. -/
lemma weak_eq {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    {G : Fin d → Fin d → E d → ℝ}
    (hG : ∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω)
    (hGl : ∀ i j, LocallyIntegrableOn (G i j) Ω volume) (j : Fin d)
    {φ : E d → ℝ} (hφ : IsTest Ω φ) :
    ∫ x in Ω, ∑ i, G i j x * HarmonicSplit.pdf φ i x =
      ∫ x in Ω, ∑ i, (G i j x + G j i x - (if i = j then ∑ k, G k k x else 0)) *
        HarmonicSplit.pdf φ i x := by
  have hT : ∀ i k l, Integrable (fun x => G i k x * HarmonicSplit.pdf φ l x) (volume.restrict Ω) :=
    fun i k l => Weyl.integrableOn_mul_testFunction (hGl i k) hΩ (hφ.pd_cont l)
      (hφ.pd_compact l) ((tsupport_fderiv_apply_subset ℝ _).trans hφ.2.2)
  have hint : ∀ i k, Integrable (fun x => G i k x * HarmonicSplit.pdf φ j x) (volume.restrict Ω) :=
    fun i k => hT i k j
  have hint' : ∀ i k, Integrable (fun x => G i k x * HarmonicSplit.pdf φ i x) (volume.restrict Ω) :=
    fun i k => hT i k i
  have hint'' : ∀ i, Integrable (fun x => G j i x * HarmonicSplit.pdf φ i x) (volume.restrict Ω) :=
    fun i => hT j i i
  have hTj : Integrable (fun x => (∑ k, G k k x) * HarmonicSplit.pdf φ j x)
      (volume.restrict Ω) := by
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ (fun k _ => hint k k)
  -- the key identity
  have key : ∫ x in Ω, ∑ i, G j i x * HarmonicSplit.pdf φ i x =
      ∫ x in Ω, (∑ k, G k k x) * HarmonicSplit.pdf φ j x := by
    rw [integral_finsetSum _ (fun i _ => hint'' i)]
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ (fun k _ => hint k k)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have a1 := hG j i (HarmonicSplit.pdf φ i) (isTest_pdf hφ i).1 (isTest_pdf hφ i).2.1
      (isTest_pdf hφ i).2.2
    have a2 := hG i i (HarmonicSplit.pdf φ j) (isTest_pdf hφ j).1 (isTest_pdf hφ j).2.1
      (isTest_pdf hφ j).2.2
    have hc : ∀ x, HarmonicSplit.pdf (HarmonicSplit.pdf φ i) j x =
        HarmonicSplit.pdf (HarmonicSplit.pdf φ j) i x := pdf_pdf_comm hφ.1 i j
    have : ∫ x in Ω, G j i x * HarmonicSplit.pdf φ i x =
        ∫ x in Ω, G i i x * HarmonicSplit.pdf φ j x := by
      have b1 : ∫ x in Ω, G j i x * HarmonicSplit.pdf φ i x =
          -∫ x in Ω, u x i * HarmonicSplit.pdf (HarmonicSplit.pdf φ i) j x := by
        rw [show (∫ x in Ω, u x i * HarmonicSplit.pdf (HarmonicSplit.pdf φ i) j x) =
          -∫ x in Ω, G j i x * HarmonicSplit.pdf φ i x from a1]
        ring
      have b2 : ∫ x in Ω, G i i x * HarmonicSplit.pdf φ j x =
          -∫ x in Ω, u x i * HarmonicSplit.pdf (HarmonicSplit.pdf φ j) i x := by
        rw [show (∫ x in Ω, u x i * HarmonicSplit.pdf (HarmonicSplit.pdf φ j) i x) =
          -∫ x in Ω, G i i x * HarmonicSplit.pdf φ j x from a2]
        ring
      rw [b1, b2]
      simp_rw [hc]
    exact this
  have hrhs : ∀ x, ∑ i, (G i j x + G j i x - (if i = j then ∑ k, G k k x else 0)) *
        HarmonicSplit.pdf φ i x =
      ∑ i, G i j x * HarmonicSplit.pdf φ i x + (∑ i, G j i x * HarmonicSplit.pdf φ i x -
        (∑ k, G k k x) * HarmonicSplit.pdf φ j x) := by
    intro x
    have : ∀ i, (G i j x + G j i x - (if i = j then ∑ k, G k k x else 0)) *
        HarmonicSplit.pdf φ i x =
        G i j x * HarmonicSplit.pdf φ i x + (G j i x * HarmonicSplit.pdf φ i x -
          (if i = j then (∑ k, G k k x) * HarmonicSplit.pdf φ i x else 0)) := by
      intro i; split_ifs <;> ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp
  simp_rw [hrhs]
  have hs : Integrable (fun x => ∑ i, G j i x * HarmonicSplit.pdf φ i x -
      (∑ k, G k k x) * HarmonicSplit.pdf φ j x) (volume.restrict Ω) :=
    (integrable_finsetSum _ (fun i _ => hint'' i)).sub hTj
  rw [integral_add (integrable_finsetSum _ (fun i _ => hint' i j)) hs,
    integral_sub (integrable_finsetSum _ (fun i _ => hint'' i)) hTj, key]
  ring

/-- **Lemma 2.5 for `p = 2`** (reduction to harmonic functions).  `u = w + z` a.e. componentwise,
`w` smooth harmonic, `z ∈ H¹₀`, `∂ᵢ wⱼ = Gᵢⱼ - Gzᵢⱼ`, and
`∫ ∑ (∂ᵢ zⱼ)² ≤ (4 + d²) ∫ |Eu|²`. -/
theorem korn_harmonic {Ω : Set (E d)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : E d → E d}
    (hu : ∀ j, MemLp (fun x => u x j) 2 (volume.restrict Ω))
    {G : Fin d → Fin d → E d → ℝ}
    (hG : ∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω)
    (hG2 : ∀ i j, MemLp (G i j) 2 (volume.restrict Ω)) :
    ∃ (w z : E d → E d) (Gz : Fin d → Fin d → E d → ℝ),
      (∀ j, (fun x => u x j) =ᵐ[volume.restrict Ω] (fun x => w x j + z x j)) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun x => w x j) Ω) ∧
      (∀ j, InnerProductSpace.HarmonicOnNhd (fun x => w x j) Ω) ∧
      (∀ j, DeGiorgi.MemH01 (fun x => z x j) Ω) ∧
      (∀ i j, MemLp (Gz i j) 2 (volume.restrict Ω)) ∧
      (∀ i j, DeGiorgi.HasWeakPartialDeriv i (Gz i j) (fun x => z x j) Ω) ∧
      (∀ i j, MemLp (fun x => G i j x - Gz i j x) 2 (volume.restrict Ω)) ∧
      (∀ i j, DeGiorgi.HasWeakPartialDeriv i (fun x => G i j x - Gz i j x)
        (fun x => w x j) Ω) ∧
      (∫ x in Ω, ∑ i, ∑ j, (Gz i j x) ^ 2) ≤
        (4 + (d : ℝ) ^ 2) * ∫ x in Ω, ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2 := by
  classical
  set f : Fin d → Fin d → E d → ℝ := fun i j x =>
    G i j x + G j i x - (if i = j then ∑ k, G k k x else 0) with hf_def
  have hf : ∀ i j, MemLp (f i j) 2 (volume.restrict Ω) := by
    intro i j
    have h1 := (hG2 i j).add (hG2 j i)
    by_cases h : i = j
    · have h2 : MemLp (fun x => ∑ k, G k k x) 2 (volume.restrict Ω) :=
        memLp_finsetSum (Finset.univ) (fun k _ => hG2 k k)
      have := h1.sub h2
      convert this using 1
      ext x; simp [hf_def, h]
    · have := h1
      convert this using 1
      ext x; simp [hf_def, h]
  have hex : ∀ j, ∃ (wj zj : E d → ℝ) (Gzj : Fin d → E d → ℝ),
      (fun x => u x j) =ᵐ[volume.restrict Ω] (fun x => wj x + zj x) ∧
      ContDiffOn ℝ ∞ wj Ω ∧ InnerProductSpace.HarmonicOnNhd wj Ω ∧
      DeGiorgi.MemH01 zj Ω ∧ (∀ i, MemLp (Gzj i) 2 (volume.restrict Ω)) ∧
      (∀ i, DeGiorgi.HasWeakPartialDeriv i (Gzj i) zj Ω) ∧
      (∫ x in Ω, ∑ i, Gzj i x ^ 2) ≤ ∫ x in Ω, ∑ i, f i j x ^ 2 ∧
      (∀ i, MemLp (fun x => G i j x - Gzj i x) 2 (volume.restrict Ω)) ∧
      (∀ i, DeGiorgi.HasWeakPartialDeriv i (fun x => G i j x - Gzj i x) wj Ω) := by
    intro j
    exact harmonic_split hΩ hb (hu j) (fun i => hG2 i j) (fun i => hG i j) (fun i => hf i j)
      (fun φ h1 h2 h3 => weak_eq hΩ hG (fun i j => Weyl.locallyIntegrableOn_of_memLp (hG2 i j)) j
        (φ := φ) ⟨h1, h2, h3⟩)
  choose wj zj Gzj h1 h2 h3 h4 h5 h6 h7 h8 h9 using hex
  refine ⟨fun x => WithLp.toLp 2 (fun j => wj j x), fun x => WithLp.toLp 2 (fun j => zj j x),
    fun i j => Gzj j i, h1, h2, h3, h4, fun i j => h5 j i, fun i j => h6 j i,
    fun i j => h8 j i, fun i j => h9 j i, ?_⟩
  -- the energy estimate
  have hI : ∀ i j, Integrable (fun x => Gzj j i x ^ 2) (volume.restrict Ω) :=
    fun i j => (h5 j i).integrable_sq
  have hIf : ∀ i j, Integrable (fun x => f i j x ^ 2) (volume.restrict Ω) :=
    fun i j => (hf i j).integrable_sq
  have hS : ∀ i j, Integrable (fun x => ((G i j x + G j i x) / 2) ^ 2) (volume.restrict Ω) := by
    intro i j
    have := ((hG2 i j).const_mul (1 / 2 : ℝ)).add ((hG2 j i).const_mul (1 / 2 : ℝ))
    refine (this.ae_eq (Filter.Eventually.of_forall fun x => ?_)).integrable_sq
    simp only [Pi.add_apply]
    ring
  have e1 : ∫ x in Ω, ∑ i, ∑ j, (Gzj j i x) ^ 2 = ∑ j, ∫ x in Ω, ∑ i, (Gzj j i x) ^ 2 := by
    rw [BabyKorn.int_sum2 _ hI, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_finsetSum _ (fun i _ => hI i j)]
  have e2 : ∫ x in Ω, ∑ i, ∑ j, (f i j x) ^ 2 = ∑ j, ∫ x in Ω, ∑ i, (f i j x) ^ 2 := by
    rw [BabyKorn.int_sum2 _ hIf, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_finsetSum _ (fun i _ => hIf i j)]
  calc ∫ x in Ω, ∑ i, ∑ j, (Gzj j i x) ^ 2
      = ∑ j, ∫ x in Ω, ∑ i, (Gzj j i x) ^ 2 := e1
    _ ≤ ∑ j, ∫ x in Ω, ∑ i, (f i j x) ^ 2 := Finset.sum_le_sum (fun j _ => h7 j)
    _ = ∫ x in Ω, ∑ i, ∑ j, (f i j x) ^ 2 := e2.symm
    _ ≤ ∫ x in Ω, (4 + (d : ℝ) ^ 2) * ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2 := by
        refine integral_mono (BabyKorn.integrable_sum2 _ hIf)
          ((BabyKorn.integrable_sum2 _ hS).const_mul _) (fun x => ?_)
        exact pointwise_f (fun i j => G i j x)
    _ = _ := integral_const_mul _ _

end Rigidity.KornHarmonic
