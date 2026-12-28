-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Basic
import Sobolev.DeGiorgi.SobolevSpace

/-!
# Baby Korn inequality (Lemma 2.4 of the notes, `p = 2`)

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Rigidity.BabyKorn

variable {d : ℕ}

/-- Partial derivative `∂ᵢ f x`. -/
noncomputable def pd (i : Fin d) (f : E d → ℝ) (x : E d) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

lemma ibp_smooth {f g : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) (i j : Fin d) :
    ∫ x, pd i f x * pd j g x =
      -∫ x, f x * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
  have hg1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun x => pd j g x) := by
    unfold pd
    exact hg1.clm_apply contDiff_const
  have hφc : HasCompactSupport (fun x => pd j g x) := hgc.fderiv_apply ℝ _
  have h := DeGiorgi.HasWeakPartialDeriv.of_contDiff (Ω := Set.univ) (i := i)
    isOpen_univ (hf.of_le (by exact_mod_cast le_top)) _ hφ hφc (by simp)
  simp only [Measure.restrict_univ] at h
  have e : ∀ x, fderiv ℝ (fun x => pd j g x) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro x
    unfold pd
    have : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hg1.differentiable (by simp)) x
    rw [fderiv_clm_apply this (differentiableAt_const _)]
    simp
  simp only [e] at h
  rw [h, neg_neg]
  rfl


lemma pd_contDiff {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (pd i f) := by
  have hg1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact hg1.clm_apply contDiff_const

lemma pd_integrable_mul {f g : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (i j : Fin d) : Integrable (fun x => pd i f x * pd j g x) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact ((pd_contDiff hf i).continuous).mul (pd_contDiff hg j).continuous
  · exact (hfc.fderiv_apply ℝ (EuclideanSpace.single i (1:ℝ))).mul_right

lemma swap_smooth {f g : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (i j : Fin d) :
    ∫ x, pd i f x * pd j g x = ∫ x, pd j f x * pd i g x := by
  rw [ibp_smooth hf hg hgc, ibp_smooth hf hg hgc]
  congr 2
  ext x
  have hs : IsSymmSndFDerivAt ℝ g x :=
    (hg.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [hs]

lemma int_sum2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (G : Fin d → Fin d → Ω → ℝ)
    (hG : ∀ i j, Integrable (G i j) μ) :
    ∫ x, ∑ i, ∑ j, G i j x ∂μ = ∑ i, ∑ j, ∫ x, G i j x ∂μ := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hG i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hG i j)]

lemma integrable_sum2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (G : Fin d → Fin d → Ω → ℝ)
    (hG : ∀ i j, Integrable (G i j) μ) :
    Integrable (fun x => ∑ i, ∑ j, G i j x) μ :=
  integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hG i j))

/-- Pointwise identity: `2 |sym D|² = |D|² + ∑ D_ij D_ji`. -/
lemma sym_identity (D : Fin d → Fin d → ℝ) :
    2 * ∑ i, ∑ j, ((D i j + D j i) / 2) ^ 2 =
      ∑ i, ∑ j, (D i j) ^ 2 + ∑ i, ∑ j, D i j * D j i := by
  have h : ∑ i, ∑ j, (D j i) ^ 2 = ∑ i, ∑ j, (D i j) ^ 2 := Finset.sum_comm
  have : ∀ i j, 2 * ((D i j + D j i) / 2) ^ 2 =
      ((D i j) ^ 2 + (D j i) ^ 2) / 2 + D i j * D j i := fun i j => by ring
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, this, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_add_distrib, h]
  ring

/-- Smooth compactly supported case. -/
lemma korn_smooth (a : Fin d → E d → ℝ) (ha : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (a j))
    (hac : ∀ j, HasCompactSupport (a j)) :
    ∫ x, ∑ i, ∑ j, (pd i (a j) x) ^ 2 ≤
      2 * ∫ x, ∑ i, ∑ j, ((pd i (a j) x + pd j (a i) x) / 2) ^ 2 := by
  have hint : ∀ i j k l, Integrable (fun x => pd i (a j) x * pd k (a l) x) :=
    fun i j k l => pd_integrable_mul (ha j) (hac j) (ha l) i k
  have hsq : ∀ i j, Integrable (fun x => (pd i (a j) x) ^ 2) := fun i j => by
    simpa [sq] using hint i j i j
  have hsym : ∀ i j, Integrable (fun x => ((pd i (a j) x + pd j (a i) x) / 2) ^ 2) := by
    intro i j
    have := (((hsq i j).add (hsq j i)).add ((hint i j j i).const_mul 2)).div_const 4
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have h2 : ∫ x, ∑ i, ∑ j, pd i (a j) x * pd j (a i) x =
      ∫ x, (∑ i, pd i (a i) x) ^ 2 := by
    rw [int_sum2 _ (fun i j => hint i j j i)]
    have : ∀ x, (∑ i, pd i (a i) x) ^ 2 = ∑ i, ∑ j, pd j (a j) x * pd i (a i) x := fun x => by
      rw [sq, Finset.sum_mul_sum, Finset.sum_comm]
    simp_rw [this]
    rw [int_sum2 _ (fun i j => hint j j i i)]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    exact swap_smooth (ha j) (ha i) (hac i) i j
  have h3 : 0 ≤ ∫ x, ∑ i, ∑ j, pd i (a j) x * pd j (a i) x := by
    rw [h2]
    exact integral_nonneg (fun x => sq_nonneg _)
  have h4 : 2 * ∫ x, ∑ i, ∑ j, ((pd i (a j) x + pd j (a i) x) / 2) ^ 2 =
      (∫ x, ∑ i, ∑ j, (pd i (a j) x) ^ 2) + ∫ x, ∑ i, ∑ j, pd i (a j) x * pd j (a i) x := by
    rw [← integral_const_mul, ← integral_add (integrable_sum2 _ hsq)
      (integrable_sum2 _ (fun i j => hint i j j i))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show _ = _
    exact sym_identity (fun i j => pd i (a j) x)
  linarith


section Limit

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma integral_sq_eq_norm_sq {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, (f x) ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  simp [sq]

lemma tendsto_integral_sq {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (f n x) ^ 2 ∂μ) atTop (𝓝 (∫ x, (g x) ^ 2 ∂μ)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2 h
  have h2 := (h1.norm.pow 2)
  simp_rw [← integral_sq_eq_norm_sq] at h2
  simpa only [integral_sq_eq_norm_sq (hf _), integral_sq_eq_norm_sq hg] using h2

lemma tendsto_eLpNorm_sym {f f' : ℕ → α → ℝ} {g g' : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf' : ∀ n, MemLp (f' n) 2 μ)
    (hg : MemLp g 2 μ) (hg' : MemLp g' 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0))
    (h' : Tendsto (fun n => eLpNorm (f' n - g') 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun x => (f n x + f' n x) / 2) -
      (fun x => (g x + g' x) / 2)) 2 μ) atTop (𝓝 0) := by
  have hs := h.add h'
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le)
    (fun n => ?_)
  have hm : AEStronglyMeasurable ((fun x => (f n x + f' n x) / 2) -
      (fun x => (g x + g' x) / 2)) μ :=
    ((((hf n).aemeasurable.add (hf' n).aemeasurable).div_const 2).sub
      ((hg.aemeasurable.add hg'.aemeasurable).div_const 2)).aestronglyMeasurable
  refine le_trans (eLpNorm_mono (g := (f n - g) + (f' n - g')) hm (fun x => ?_)) ?_
  · simp only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs]
    have : (f n x + f' n x) / 2 - (g x + g' x) / 2 =
        ((f n x - g x) + (f' n x - g' x)) / 2 := by ring
    rw [this, abs_div]
    have := abs_nonneg ((f n x - g x) + (f' n x - g' x))
    simp only [abs_two]
    linarith
  · exact eLpNorm_add_le (by norm_num)

end Limit


lemma pd_eq_zero_of_notMem {f : E d → ℝ} {Ω : Set (E d)} (hf : tsupport f ⊆ Ω) (i : Fin d)
    {x : E d} (hx : x ∉ Ω) : pd i f x = 0 := by
  unfold pd
  rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hf h))]
  simp

/-- **Baby Korn** (Lemma 2.4, `lemmakorn1`): for `u ∈ H₀¹(Ω; ℝⁿ)` with weak partial derivatives
`G i j = ∂ᵢ uⱼ` in `L²(Ω)`, `∫ |Du|² ≤ 2 ∫ |Eu|²`, where `Eu = (Du + Duᵀ)/2`. -/
theorem baby_korn {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    (hu : ∀ j, DeGiorgi.MemH01 (fun x => u x j) Ω)
    {G : Fin d → Fin d → E d → ℝ}
    (hG : ∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω)
    (hG2 : ∀ i j, MemLp (G i j) 2 (volume.restrict Ω)) :
    ∫ x in Ω, ∑ i, ∑ j, (G i j x) ^ 2 ≤
      2 * ∫ x in Ω, ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2 := by
  -- approximants
  have hex : ∀ j, ∃ φ : ℕ → E d → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧ (∀ n, tsupport (φ n) ⊆ Ω) ∧
      ∀ i, Tendsto (fun n => eLpNorm (pd i (φ n) - G i j) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
    intro j
    obtain ⟨-, hw, φ, h1, h2, h3, -, h5⟩ := hu j
    refine ⟨φ, h1, h2, h3, fun i => ?_⟩
    have hae : (fun x => hw.weakGrad x i) =ᵐ[volume.restrict Ω] G i j :=
      DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ (hw.isWeakGrad i) (hG i j)
        ((hw.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
        ((hG2 i j).locallyIntegrable (by norm_num))
    refine (h5 i).congr (fun n => ?_)
    refine eLpNorm_congr_ae ?_
    filter_upwards [hae] with x hx
    simp only [Pi.sub_apply, pd, hx]
  choose φ hφs hφc hφt hφl using hex
  have hD : ∀ n i j, MemLp (pd i (φ j n)) 2 (volume.restrict Ω) := by
    intro n i j
    exact ((pd_contDiff (hφs j n) i).continuous.memLp_of_hasCompactSupport
      ((hφc j n).fderiv_apply ℝ _)).restrict _
  have hGs : ∀ i j, MemLp (fun x => (G i j x + G j i x) / 2) 2 (volume.restrict Ω) := by
    intro i j
    have := ((hG2 i j).const_mul (1 / 2 : ℝ)).add ((hG2 j i).const_mul (1 / 2 : ℝ))
    refine this.ae_eq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have hA : ∀ i j, Tendsto (fun n => ∫ x in Ω, (pd i (φ j n) x) ^ 2) atTop
      (𝓝 (∫ x in Ω, (G i j x) ^ 2)) := fun i j =>
    tendsto_integral_sq (fun n => hD n i j) (hG2 i j) (hφl j i)
  have hB : ∀ i j, Tendsto (fun n => ∫ x in Ω, ((pd i (φ j n) x + pd j (φ i n) x) / 2) ^ 2)
      atTop (𝓝 (∫ x in Ω, ((G i j x + G j i x) / 2) ^ 2)) := by
    intro i j
    refine tendsto_integral_sq (f := fun n x => (pd i (φ j n) x + pd j (φ i n) x) / 2) ?_
      (hGs i j) (tendsto_eLpNorm_sym (fun n => hD n i j) (fun n => hD n j i) (hG2 i j)
        (hG2 j i) (hφl j i) (hφl i j))
    intro n
    have := ((hD n i j).const_mul (1 / 2 : ℝ)).add ((hD n j i).const_mul (1 / 2 : ℝ))
    refine this.ae_eq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have hsumA : Tendsto (fun n => ∫ x in Ω, ∑ i, ∑ j, (pd i (φ j n) x) ^ 2) atTop
      (𝓝 (∫ x in Ω, ∑ i, ∑ j, (G i j x) ^ 2)) := by
    simp_rw [int_sum2 _ (fun i j => (hD _ i j).integrable_sq)]
    rw [int_sum2 _ (fun i j => (hG2 i j).integrable_sq)]
    exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => hA i j))
  have hsumB : Tendsto (fun n => ∫ x in Ω, ∑ i, ∑ j,
      ((pd i (φ j n) x + pd j (φ i n) x) / 2) ^ 2) atTop
      (𝓝 (∫ x in Ω, ∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2)) := by
    have hI : ∀ n i j, Integrable (fun x => ((pd i (φ j n) x + pd j (φ i n) x) / 2) ^ 2)
        (volume.restrict Ω) := by
      intro n i j
      have := ((hD n i j).const_mul (1 / 2 : ℝ)).add ((hD n j i).const_mul (1 / 2 : ℝ))
      refine (this.ae_eq (Filter.Eventually.of_forall fun x => ?_)).integrable_sq
      simp only [Pi.add_apply]
      ring
    simp_rw [int_sum2 _ (fun i j => hI _ i j)]
    rw [int_sum2 _ (fun i j => (hGs i j).integrable_sq)]
    exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => hB i j))
  have key : ∀ n, ∫ x in Ω, ∑ i, ∑ j, (pd i (φ j n) x) ^ 2 ≤
      2 * ∫ x in Ω, ∑ i, ∑ j, ((pd i (φ j n) x + pd j (φ i n) x) / 2) ^ 2 := by
    intro n
    have h := korn_smooth (fun j => φ j n) (fun j => hφs j n) (fun j => hφc j n)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact h
    · intro x hx
      simp [pd_eq_zero_of_notMem (hφt _ n) _ hx]
    · intro x hx
      simp [pd_eq_zero_of_notMem (hφt _ n) _ hx]
  exact le_of_tendsto_of_tendsto' hsumA (hsumB.const_mul 2) key

end Rigidity.BabyKorn
