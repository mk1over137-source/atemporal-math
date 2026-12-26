/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import InfiniteRank
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace KernelRank

open MeasureTheory Filter TopologicalSpace
open scoped RealInnerProductSpace

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- The action of an integral operator, with an exceptional set allowed to depend on f. -/
def Acts (K : X → X → ℝ) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ f, ∀ᵐ x ∂μ, T f x = ∫ y, K x y * f y ∂μ

private theorem finite_vectors (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hf : FiniteDimensional ℝ (LinearMap.range T.toLinearMap)) :
    ∃ g h : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap)) → Lp ℝ 2 μ,
      ∀ f, T f = ∑ i, ⟪h i, f⟫ • g i := by
  let b := stdOrthonormalBasis ℝ (LinearMap.range T.toLinearMap)
  let g := fun i => (b i).val
  refine ⟨g, fun i => ContinuousLinearMap.adjoint T (g i), fun f => ?_⟩
  have h := congrArg (LinearMap.range T.toLinearMap).subtype (b.sum_repr (T.rangeRestrict f))
  simp only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply] at h
  simp only [ContinuousLinearMap.adjoint_inner_left]
  exact h.symm

private theorem sum_rep (g : Fin n → Lp ℝ 2 μ) (a : Fin n → ℝ) :
    ∀ᵐ x ∂μ, (∑ i, a i • g i : Lp ℝ 2 μ) x = ∑ i, a i * g i x := by
  have hs := Lp.coeFn_finsetSum Finset.univ (fun i => a i • g i)
  have hc : ∀ᵐ x ∂μ, ∀ i, (a i • g i : Lp ℝ 2 μ) x = a i * g i x :=
    ae_all_iff.mpr fun i => Lp.coeFn_smul (a i) (g i)
  filter_upwards [hs, hc] with x hx he
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => he i

private theorem dense_ext [SeparableSpace (Lp ℝ 2 μ)] {u v : Lp ℝ 2 μ}
    (h : ∀ j, ⟪u, denseSeq (Lp ℝ 2 μ) j⟫ = ⟪v, denseSeq (Lp ℝ 2 μ) j⟫) : u = v := by
  have eq : (fun x => ⟪u, x⟫) = (fun x => ⟪v, x⟫) :=
    (denseRange_denseSeq _).equalizer (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id) (funext h)
  exact ext_inner_right ℝ (congrFun eq)

private theorem row [SeparableSpace (Lp ℝ 2 μ)] (u : X → ℝ)
    (hu : MemLp u 2 μ) (v : Lp ℝ 2 μ)
    (h : ∀ j, (∫ y, u y * denseSeq (Lp ℝ 2 μ) j y ∂μ) =
      ⟪v, denseSeq (Lp ℝ 2 μ) j⟫) :
    u =ᵐ[μ] v := by
  have eq : hu.toLp u = v := by
    apply dense_ext
    intro j
    rw [L2.inner_def, ← h j]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with y hy
    rw [Real.inner_apply, hy]
  rw [← eq]
  exact hu.coeFn_toLp.symm

private theorem tests (K : X → X → ℝ) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (ht : Acts K T) (g h : Fin n → Lp ℝ 2 μ)
    (he : ∀ f, T f = ∑ i, ⟪h i, f⟫ • g i) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (∫ y, K x y * f y ∂μ) = ⟪∑ i, g i x • h i, f⟫ := by
  filter_upwards [ht f, sum_rep g (fun i => ⟪h i, f⟫)] with x hx hg
  rw [← hx, he, hg, sum_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, mul_comm]

section
variable [SFinite μ]

/-- A finite-dimensional range forces an almost everywhere product expansion.
The factors are real square-integrable functions. -/
theorem expansion [SeparableSpace (Lp ℝ 2 μ)] (K : X → X → ℝ)
    (hm : Measurable (Function.uncurry K)) (hs : ∀ᵐ x ∂μ, MemLp (K x) 2 μ)
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (ht : Acts K T)
    (hf : FiniteDimensional ℝ (LinearMap.range T.toLinearMap)) :
    ∃ g h : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap)) → Lp ℝ 2 μ,
      ∀ᵐ z ∂μ.prod μ, K z.1 z.2 = ∑ i, g i z.1 * h i z.2 := by
  obtain ⟨g, h, he⟩ := finite_vectors T hf
  refine ⟨g,h,?_⟩
  have hm' : Measurable (fun z : X × X => ∑ i, g i z.1 * h i z.2) :=
    Finset.measurable_fun_sum _ fun i _ =>
      ((Lp.stronglyMeasurable (g i)).measurable.comp measurable_fst).mul
        ((Lp.stronglyMeasurable (h i)).measurable.comp measurable_snd)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm hm')).mpr
  have all := ae_all_iff.mpr (fun j => tests K T ht g h he (denseSeq (Lp ℝ 2 μ) j))
  filter_upwards [hs, all] with x hx ha
  have hv := row _ hx _ ha
  filter_upwards [hv, sum_rep h (fun i => g i x)] with y hy hs'
  exact hy.trans hs'

end

section
variable [IsProbabilityMeasure μ]

/-- If the finite geometric identities hold almost surely, the integral operator
has infinite-dimensional range. The kernel need only have square-integrable rows. -/
theorem infinite_range [MeasurableSpace.CountablyGenerated X]
    (K : X × X → X × X → ℝ) (hm : Measurable (Function.uncurry K))
    (hs : ∀ᵐ x ∂μ.prod μ, MemLp (K x) 2 (μ.prod μ))
    (sample : ∀ n : ℕ, 0 < n → ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), InfiniteRank.Sample K x)
    (T : Lp ℝ 2 (μ.prod μ) →L[ℝ] Lp ℝ 2 (μ.prod μ)) (ht : Acts K T) :
    ¬FiniteDimensional ℝ (LinearMap.range T.toLinearMap) := by
  intro hf
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨g, h, he⟩ := expansion K hm hs T ht hf
  exact InfiniteRank.no_expansion μ K (sample _ (by omega)) (fun x i => g i x) (fun y i => h i y) he

private theorem norm_bound {u : X → ℝ} {C : ℝ} (hu : MemLp u 2 μ)
    (hc : ∀ᵐ x ∂μ, ‖u x‖ ≤ C) : ‖hu.toLp u‖ ≤ C := by
  obtain ⟨x,hx⟩ := hc.exists
  have h : ∀ᵐ x ∂μ, ‖hu.toLp u x‖ ≤ C := by
    filter_upwards [hu.coeFn_toLp, hc] with y he h
    rwa [he]
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound ((norm_nonneg _).trans hx) h

private def integralFn (K : X → X → ℝ) (f : Lp ℝ 2 μ) (x : X) : ℝ :=
  ∫ y, K x y * f y ∂μ

omit [IsProbabilityMeasure μ] in
private theorem integral_inner (K : X → X → ℝ) {x : X} (hu : MemLp (K x) 2 μ)
    (f : Lp ℝ 2 μ) : integralFn K f x = ⟪hu.toLp (K x), f⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with y hy
  rw [Real.inner_apply, hy]

private theorem integral_bounded (K : X → X → ℝ) (hm : Measurable (Function.uncurry K))
    {C : ℝ} (hc : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ C) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, ‖integralFn K f x‖ ≤ C * ‖f‖ := by
  filter_upwards [Measure.ae_ae_of_ae_prod hc] with x hx
  have hu : MemLp (K x) 2 μ := MemLp.of_bound hm.of_uncurry_left.aestronglyMeasurable C hx
  rw [integral_inner K hu]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_bound hu hx) (norm_nonneg _))

private theorem integral_mem (K : X → X → ℝ) (hm : Measurable (Function.uncurry K))
    {C : ℝ} (hc : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ C) (f : Lp ℝ 2 μ) :
    MemLp (integralFn K f) 2 μ := by
  apply MemLp.of_bound _ _ (integral_bounded K hm hc f)
  have h := hm.stronglyMeasurable.mul ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)
  exact h.integral_prod_right'.aestronglyMeasurable

private theorem rows_mem (K : X → X → ℝ) (hm : Measurable (Function.uncurry K))
    {C : ℝ} (hc : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ C) :
    ∀ᵐ x ∂μ, MemLp (K x) 2 μ :=
  (Measure.ae_ae_of_ae_prod hc).mono fun _ hx =>
    MemLp.of_bound hm.of_uncurry_left.aestronglyMeasurable C hx

private def integralLinear (K : X → X → ℝ) (hm : Measurable (Function.uncurry K))
    {C : ℝ} (hc : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ C) :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (integral_mem K hm hc f).toLp _
  map_add' f g := by
    apply Lp.ext
    apply EventuallyEq.trans (integral_mem K hm hc _).coeFn_toLp
    apply EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
    filter_upwards [(integral_mem K hm hc f).coeFn_toLp,
      (integral_mem K hm hc g).coeFn_toLp, rows_mem K hm hc] with x hf hg hu
    rw [Pi.add_apply, hf, hg, integral_inner K hu, integral_inner K hu, integral_inner K hu,
      inner_add_right]
  map_smul' a f := by
    apply Lp.ext
    apply EventuallyEq.trans (integral_mem K hm hc _).coeFn_toLp
    apply EventuallyEq.trans _ (Lp.coeFn_smul _ _).symm
    filter_upwards [(integral_mem K hm hc f).coeFn_toLp, rows_mem K hm hc] with x hf hu
    rw [Pi.smul_apply, hf, integral_inner K hu, integral_inner K hu, real_inner_smul_right]
    rfl

/-- The bounded integral operator associated to a measurable, essentially bounded real
kernel on a probability space. -/
def operator (K : X → X → ℝ) (hm : Measurable (Function.uncurry K))
    {C : ℝ} (hc : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ C) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (integralLinear K hm hc).mkContinuous C fun f =>
    norm_bound (integral_mem K hm hc f) (integral_bounded K hm hc f)

theorem operator_acts (K : X → X → ℝ) (hm : Measurable (Function.uncurry K))
    {C : ℝ} (hc : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ C) :
    Acts K (operator K hm hc) :=
  fun f => (integral_mem K hm hc f).coeFn_toLp

/-- Infinite rank of the integral operator, conditional only on the finite
geometric sample identities and the kernel hypotheses. -/
theorem kernel_infinite_rank [MeasurableSpace.CountablyGenerated X]
    (K : X × X → X × X → ℝ) (hm : Measurable (Function.uncurry K))
    {C : ℝ} (hc : ∀ᵐ z ∂(μ.prod μ).prod (μ.prod μ), ‖K z.1 z.2‖ ≤ C)
    (sample : ∀ n : ℕ, 0 < n → ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), InfiniteRank.Sample K x) :
    ¬FiniteDimensional ℝ (LinearMap.range (operator K hm hc).toLinearMap) :=
  infinite_range K hm (rows_mem K hm hc) sample _ (operator_acts K hm hc)

open InfiniteRank TriangleRank

/-- The geometric input before averaging. On each disjoint triangle pair the sum
uses one common pair of auxiliary vertices. -/
def ChainSample (μ : Measure X) (J : X × X → X × X → X × X → ℝ) {m : ℕ}
    (x : Fin m → X) : Prop :=
  ∃ (L : Finset (Fin m) → Finset (Fin m) → ℤ)
    (edge : Finset (Fin m) → Fin 3 → Fin m × Fin m),
    Tetra (reduced L) ∧ Tetra (flip (reduced L)) ∧ Parity (reduced L) ∧ Endpoints edge ∧
    ∀ T U, T.card = 3 → U.card = 3 → Disjoint T U → ∀ᵐ z ∂μ.prod μ,
      (∑ j, ∑ k, J (x (edge T j).1, x (edge T j).2)
        (x (edge U k).1, x (edge U k).2) z) = (L T U : ℝ)

variable (J : X × X → X × X → X × X → ℝ)
  (hm : Measurable (fun p : ((X × X) × (X × X)) × (X × X) => J p.1.1 p.1.2 p.2))
  {C : ℝ} (hc : ∀ e f, ∀ᵐ z ∂μ.prod μ, ‖J e f z‖ ≤ C)

omit [IsProbabilityMeasure μ] in
include hm in
private theorem average_measurable [SFinite μ] : Measurable (Function.uncurry (average μ J)) :=
  hm.stronglyMeasurable.integral_prod_right'.measurable

include hc in
private theorem average_bound :
    ∀ᵐ z ∂(μ.prod μ).prod (μ.prod μ), ‖average μ J z.1 z.2‖ ≤ C := by
  apply ae_of_all
  intro z
  simpa [average] using norm_integral_le_of_norm_le_const (hc z.1 z.2)

include hm hc in
private theorem from_chain {m : ℕ} {x : Fin m → X} (s : ChainSample μ J x) :
    Sample (average μ J) x := by
  have hi : ∀ e f, Integrable (J e f) (μ.prod μ) := by
    intro e f
    have hj : Measurable (J e f) :=
      hm.comp (measurable_const (a := (e,f)) |>.prodMk measurable_id)
    exact Integrable.of_bound hj.aestronglyMeasurable C (hc e f)
  obtain ⟨L, edge, hl, hr, cg, he, hs⟩ := s
  exact sample_of_chain μ J x L edge hl hr cg he
    fun T U ht hu hd => ⟨fun _ _ => hi _ _, hs T U ht hu hd⟩

/-- The actual integral operator after averaging over two auxiliary vertices. -/
def averageOperator : Lp ℝ 2 (μ.prod μ) →L[ℝ] Lp ℝ 2 (μ.prod μ) :=
  operator (average μ J) (average_measurable J hm) (average_bound J hc)

theorem average_infinite_rank [MeasurableSpace.CountablyGenerated X]
    (hs : ∀ m : ℕ, 0 < m → ∀ᵐ x ∂Measure.pi (fun _ : Fin m => μ), ChainSample μ J x) :
    ¬FiniteDimensional ℝ (LinearMap.range (averageOperator J hm hc).toLinearMap) :=
  kernel_infinite_rank (average μ J) (average_measurable J hm) (average_bound J hc)
    (fun m h => (hs m h).mono fun _ s => from_chain J hm hc s)

end

end

end KernelRank
