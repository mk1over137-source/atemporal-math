-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.HarmonicSplitAux
import Rigidity.Weyl

/-!
# The harmonic split (Lemma 2.5 for `p = 2`, Lemma 3.7)

Let `Ω ⊆ ℝᵈ` be open and bounded, `u ∈ W^{1,2}(Ω)` with weak gradient `G`, and `f ∈ L²(Ω;ℝᵈ)` with
`Δu = div f` weakly.  Then `u = w + z` a.e. with `w` smooth harmonic in `Ω` and `z ∈ H¹₀(Ω)` with
`‖Dz‖₂ ≤ ‖f‖₂`.

Proof: in the Hilbert space `L²(Ω)^d` let `H` be the closure of `{∇φ : φ ∈ C_c^∞(Ω)}` and `e` the
orthogonal projection of `f` onto `H`.  By the Poincaré inequality for test functions, approximants
`φ_k` with `∇φ_k → e` converge in `L²` to some `z`, which is then in `H¹₀(Ω)` with `Dz = e`.
Then `f - e ⟂ H` gives `Δ(u - z) = 0` weakly, and Weyl's lemma finishes.

The code was written by Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


noncomputable section

namespace Rigidity.HarmonicSplit

variable {d : ℕ} [NeZero d]

/-- Partial derivative `∂ᵢ φ`. -/
def pdf (φ : E d → ℝ) (i : Fin d) (x : E d) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))

/-- The Hilbert space `L²(Ω)`. -/
abbrev L2 (Ω : Set (E d)) := Lp ℝ 2 (volume.restrict Ω)

/-- The Hilbert space `L²(Ω)^d`. -/
abbrev V (Ω : Set (E d)) := PiLp 2 (fun _ : Fin d => L2 Ω)

variable {Ω : Set (E d)}

omit [NeZero d] in
lemma IsTest.memLp {φ : E d → ℝ} (h : IsTest Ω φ) : MemLp φ 2 (volume.restrict Ω) :=
  h.1.continuous.memLp_of_hasCompactSupport h.2.1

omit [NeZero d] in
lemma IsTest.memLp_pdf {φ : E d → ℝ} (h : IsTest Ω φ) (i : Fin d) :
    MemLp (pdf φ i) 2 (volume.restrict Ω) :=
  (h.pd_cont i).memLp_of_hasCompactSupport (h.pd_compact i)

omit [NeZero d] in
lemma inner_L2 (a b : L2 Ω) : ⟪a, b⟫_ℝ = ∫ x in Ω, a x * b x := by
  rw [MeasureTheory.L2.inner_def]
  simp [mul_comm]

omit [NeZero d] in
lemma sq_norm_L2 (a : L2 Ω) : ‖a‖ ^ 2 = ∫ x in Ω, a x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_L2]
  simp [sq]

omit [NeZero d] in
lemma sq_norm_L2_of_ae (a : L2 Ω) {F : E d → ℝ} (h : a =ᵐ[volume.restrict Ω] F) :
    ‖a‖ ^ 2 = ∫ x in Ω, F x ^ 2 := by
  rw [sq_norm_L2]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx using by rw [hx]

omit [NeZero d] in
lemma sq_norm_V (v : V Ω) : ‖v‖ ^ 2 = ∑ i, ‖v.ofLp i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ v

omit [NeZero d] in
lemma integral_mul_eq_inner (a : L2 Ω) {h : E d → ℝ} (hh : MemLp h 2 (volume.restrict Ω)) :
    ⟪a, hh.toLp h⟫_ℝ = ∫ x in Ω, a x * h x := by
  rw [inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp] with x hx using by rw [hx]

/-- The gradient of a test function, as an element of `L²(Ω)^d`. -/
def grad {φ : E d → ℝ} (h : IsTest Ω φ) : V Ω :=
  WithLp.toLp 2 (fun i => (h.memLp_pdf i).toLp (pdf φ i))

omit [NeZero d] in
lemma grad_ae {φ : E d → ℝ} (h : IsTest Ω φ) (i : Fin d) :
    ((grad h).ofLp i : E d → ℝ) =ᵐ[volume.restrict Ω] pdf φ i := by
  simp only [grad, WithLp.ofLp_toLp]
  exact (h.memLp_pdf i).coeFn_toLp

/-- The `V`-element associated with an `L²` vector field. -/
def toV (F : Fin d → E d → ℝ) (hF : ∀ i, MemLp (F i) 2 (volume.restrict Ω)) : V Ω :=
  WithLp.toLp 2 (fun i => (hF i).toLp (F i))

omit [NeZero d] in
lemma toV_ae (F : Fin d → E d → ℝ) (hF : ∀ i, MemLp (F i) 2 (volume.restrict Ω)) (i : Fin d) :
    ((toV F hF).ofLp i : E d → ℝ) =ᵐ[volume.restrict Ω] F i := by
  simp only [toV, WithLp.ofLp_toLp]
  exact (hF i).coeFn_toLp

omit [NeZero d] in
lemma inner_V (v w : V Ω) : ⟪v, w⟫_ℝ = ∑ i, ∫ x in Ω, v.ofLp i x * w.ofLp i x := by
  rw [PiLp.inner_apply]
  simp only [inner_L2]

omit [NeZero d] in
lemma sq_norm_V_eq (v : V Ω) : ‖v‖ ^ 2 = ∑ i, ∫ x in Ω, (v.ofLp i x) ^ 2 := by
  rw [sq_norm_V]
  simp only [sq_norm_L2]

/-- The subspace of gradients of test functions. -/
def H0 (Ω : Set (E d)) : Submodule ℝ (V Ω) where
  carrier := {v | ∃ φ, IsTest Ω φ ∧ ∀ i, (v.ofLp i : E d → ℝ) =ᵐ[volume.restrict Ω] pdf φ i}
  add_mem' := by
    rintro v w ⟨φ, hφ, hv⟩ ⟨ψ, hψ, hw⟩
    refine ⟨φ + ψ, hφ.add hψ, fun i => ?_⟩
    filter_upwards [Lp.coeFn_add (v.ofLp i) (w.ofLp i), hv i, hw i] with x h1 h2 h3
    simp only [PiLp.add_apply, h1, Pi.add_apply, h2, h3, pdf]
    rw [fderiv_apply_add hφ.1 hψ.1]
  zero_mem' := by
    refine ⟨0, IsTest.zero Ω, fun i => ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
    simpa [pdf] using hx
  smul_mem' := by
    rintro c v ⟨φ, hφ, hv⟩
    refine ⟨c • φ, hφ.smul c, fun i => ?_⟩
    filter_upwards [Lp.coeFn_smul c (v.ofLp i), hv i] with x h1 h2
    simp only [PiLp.smul_apply, h1, Pi.smul_apply, h2, pdf, smul_eq_mul]
    rw [fderiv_apply_smul hφ.1]

omit [NeZero d] in
lemma tendsto_eLpNorm_of_tendsto {a : ℕ → L2 Ω} {az : L2 Ω} (h : Tendsto a atTop (𝓝 az))
    {F : ℕ → E d → ℝ} (hF : ∀ k, a k =ᵐ[volume.restrict Ω] F k) :
    Tendsto (fun k => eLpNorm (fun x => F k x - az x) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
  have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' a az).mp h
  refine (tendsto_congr (fun k => eLpNorm_congr_ae ?_)).mp this
  filter_upwards [hF k] with x hx
  simp [hx]

/-- Poincaré inequality in the form used for the Cauchy property. -/
lemma poincare_norm {R : ℝ} (hΩ : Ω ⊆ closedBall 0 R) {φ : E d → ℝ} (hφ : IsTest Ω φ)
    (a : L2 Ω) (ha : a =ᵐ[volume.restrict Ω] φ) (b : V Ω)
    (hb : ∀ i, (b.ofLp i : E d → ℝ) =ᵐ[volume.restrict Ω] pdf φ i) :
    ‖a‖ ≤ 2 * |R| * ‖b‖ := by
  have h1 : ‖a‖ ^ 2 = ∫ x in Ω, φ x ^ 2 := sq_norm_L2_of_ae a ha
  have h2 : ‖b‖ ^ 2 = ∑ i, ∫ x in Ω, (pdf φ i x) ^ 2 := by
    rw [sq_norm_V_eq]
    refine Finset.sum_congr rfl (fun i _ => integral_congr_ae ?_)
    filter_upwards [hb i] with x hx using by rw [hx]
  have h3 := poincare_test hΩ hφ
  have h4 : ∫ x in Ω, (pdf φ 0 x) ^ 2 ≤ ∑ i, ∫ x in Ω, (pdf φ i x) ^ 2 := by
    refine Finset.single_le_sum (f := fun i => ∫ x in Ω, (pdf φ i x) ^ 2) (fun i _ => ?_)
      (Finset.mem_univ _)
    exact integral_nonneg (fun x => sq_nonneg _)
  have h5 : ‖a‖ ^ 2 ≤ (2 * |R| * ‖b‖) ^ 2 := by
    rw [mul_pow, mul_pow, h2, h1, sq_abs]
    have : ∫ x in Ω, (fderiv ℝ φ x (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) ^ 2 =
        ∫ x in Ω, (pdf φ 0 x) ^ 2 := rfl
    rw [this] at h3
    nlinarith [sq_nonneg R]
  exact le_of_sq_le_sq h5 (by positivity) |>.trans_eq rfl

open DeGiorgi in
/-- Every element `e` of the closure of the gradients of test functions is the weak gradient of
some `z ∈ H¹₀(Ω)` (here `Ω` is bounded). -/
theorem exists_z (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (e : V Ω)
    (he : e ∈ (H0 Ω).topologicalClosure) :
    ∃ z : E d → ℝ, MemLp z 2 (volume.restrict Ω) ∧
      (∀ i, HasWeakPartialDeriv i (fun x => e.ofLp i x) z Ω) ∧ MemH01 z Ω := by
  obtain ⟨R, -, hΩR⟩ := hb.subset_closedBall_lt (0 : ℝ) (0 : E d)
  have he' : e ∈ closure (H0 Ω : Set (V Ω)) := by
    rw [← Submodule.topologicalClosure_coe]; exact he
  have hc : ∀ k : ℕ, ∃ v ∈ (H0 Ω : Set (V Ω)), dist e v < 1 / ((k : ℝ) + 1) := fun k =>
    Metric.mem_closure_iff.mp he' _ (by positivity)
  choose b hbH hbd using hc
  have hb' : ∀ k, ∃ φ, IsTest Ω φ ∧ ∀ i, ((b k).ofLp i : E d → ℝ) =ᵐ[volume.restrict Ω] pdf φ i :=
    fun k => hbH k
  choose φ hφ hφb using hb'
  let a : ℕ → L2 Ω := fun k => (hφ k).memLp.toLp (φ k)
  have ha_ae : ∀ k, a k =ᵐ[volume.restrict Ω] φ k := fun k => (hφ k).memLp.coeFn_toLp
  have hbe : Tendsto b atTop (𝓝 e) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]; exact (hbd k).le
  have hcauchy : CauchySeq a := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 4 * |R| / ((N : ℝ) + 1)) (fun n m N hn hm => ?_) ?_
    · rw [dist_eq_norm]
      have hsub : IsTest Ω (φ n - φ m) := (hφ n).sub (hφ m)
      have h1 := poincare_norm hΩR hsub (a n - a m) (by
          filter_upwards [Lp.coeFn_sub (a n) (a m), ha_ae n, ha_ae m] with x h1 h2 h3
          exact h1.trans (by simp only [Pi.sub_apply, h2, h3])) (b n - b m) (fun i => by
          filter_upwards [Lp.coeFn_sub ((b n).ofLp i) ((b m).ofLp i), hφb n i, hφb m i]
            with x h1 h2 h3
          simp only [PiLp.sub_apply, h1, Pi.sub_apply, h2, h3, pdf]
          rw [fderiv_apply_sub (hφ n).1 (hφ m).1])
      have hnb : dist e (b n) ≤ 1 / ((N : ℝ) + 1) :=
        (hbd n).le.trans (one_div_le_one_div_of_le (by positivity) (by
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith))
      have hmb : dist e (b m) ≤ 1 / ((N : ℝ) + 1) :=
        (hbd m).le.trans (one_div_le_one_div_of_le (by positivity) (by
          have : (N : ℝ) ≤ m := by exact_mod_cast hm
          linarith))
      have : ‖b n - b m‖ ≤ 2 / ((N : ℝ) + 1) := by
        calc ‖b n - b m‖ = ‖(b n - e) - (b m - e)‖ := by congr 1; abel
          _ ≤ ‖b n - e‖ + ‖b m - e‖ := norm_sub_le _ _
          _ = dist e (b n) + dist e (b m) := by
            rw [dist_comm e (b n), dist_comm e (b m), dist_eq_norm, dist_eq_norm]
          _ ≤ 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := add_le_add hnb hmb
          _ = 2 / ((N : ℝ) + 1) := by ring
      calc ‖a n - a m‖ ≤ 2 * |R| * ‖b n - b m‖ := h1
        _ ≤ 2 * |R| * (2 / ((N : ℝ) + 1)) := by gcongr
        _ = 4 * |R| / ((N : ℝ) + 1) := by ring
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 * |R|) :
        Tendsto (fun N : ℕ => 4 * |R| * (1 / ((N : ℝ) + 1))) atTop _)
      simpa [div_eq_mul_inv] using this
  obtain ⟨az, haz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzmem : MemLp (az : E d → ℝ) 2 (volume.restrict Ω) := Lp.memLp az
  have hbi : ∀ i, Tendsto (fun k => (b k).ofLp i) atTop (𝓝 (e.ofLp i)) := fun i =>
    ((PiLp.continuous_apply 2 (fun _ : Fin d => L2 Ω) i).tendsto e).comp hbe
  have hweak : ∀ i, HasWeakPartialDeriv i (fun x => e.ofLp i x) (az : E d → ℝ) Ω := by
    intro i ψ hψ hψc hψs
    have hT : IsTest Ω ψ := ⟨hψ, hψc, hψs⟩
    have hD := hT.memLp_pdf i
    have hΨ := hT.memLp
    have t1 : Tendsto (fun k => ⟪a k, hD.toLp _⟫_ℝ) atTop (𝓝 ⟪az, hD.toLp _⟫_ℝ) :=
      haz.inner tendsto_const_nhds
    have t2 : Tendsto (fun k => ⟪(b k).ofLp i, hΨ.toLp _⟫_ℝ) atTop
        (𝓝 ⟪e.ofLp i, hΨ.toLp _⟫_ℝ) := (hbi i).inner tendsto_const_nhds
    have t3 : Tendsto (fun k => ⟪a k, hD.toLp _⟫_ℝ) atTop
        (𝓝 (-⟪e.ofLp i, hΨ.toLp _⟫_ℝ)) := by
      have : ∀ k, ⟪a k, hD.toLp _⟫_ℝ = -⟪(b k).ofLp i, hΨ.toLp _⟫_ℝ := by
        intro k
        rw [integral_mul_eq_inner, integral_mul_eq_inner]
        have hw := HasWeakPartialDeriv.of_contDiff (Ω := Ω) (i := i) hΩ (f := φ k)
          ((hφ k).1.of_le (by exact_mod_cast le_top))
        have h3 := hw ψ hψ hψc hψs
        have e1 : ∫ x in Ω, a k x * pdf ψ i x = ∫ x in Ω, φ k x * pdf ψ i x := by
          refine integral_congr_ae ?_
          filter_upwards [ha_ae k] with x hx using by rw [hx]
        have e2 : ∫ x in Ω, (b k).ofLp i x * ψ x = ∫ x in Ω, pdf (φ k) i x * ψ x := by
          refine integral_congr_ae ?_
          filter_upwards [hφb k i] with x hx using by rw [hx]
        rw [e1, e2]
        exact h3
      simpa only [this] using t2.neg
    have := tendsto_nhds_unique t1 t3
    rw [integral_mul_eq_inner, integral_mul_eq_inner] at this
    exact this
  have hw1 : MemW1p 2 (az : E d → ℝ) Ω := by
    refine ⟨hzmem, fun i => ⟨fun x => e.ofLp i x, Lp.memLp (e.ofLp i), hweak i⟩⟩
  refine ⟨az, hzmem, hweak, hw1, ?_⟩
  let hw : MemW1pWitness 2 (az : E d → ℝ) Ω :=
    { memLp := hzmem
      weakGrad := fun x => WithLp.toLp 2 (fun i => e.ofLp i x)
      weakGrad_component_memLp := fun i => by simpa using Lp.memLp (e.ofLp i)
      isWeakGrad := fun i => by simpa using hweak i }
  refine ⟨hw, φ, fun k => (hφ k).1, fun k => (hφ k).2.1, fun k => (hφ k).2.2, ?_, fun i => ?_⟩
  · exact tendsto_eLpNorm_of_tendsto haz ha_ae
  · have := tendsto_eLpNorm_of_tendsto (hbi i) (fun k => hφb k i)
    simpa [hw, pdf] using this

omit [NeZero d] in
lemma integrable_mul2 {g h : E d → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    (hh : MemLp h 2 (volume.restrict Ω)) : Integrable (fun x => g x * h x) (volume.restrict Ω) :=
  hg.integrable_mul hh

open DeGiorgi in
/-- **Harmonic split** (scalar, `p = 2`).  Let `Ω` be open and bounded, `u ∈ W^{1,2}(Ω)` with weak
gradient `G`, and `f ∈ L²(Ω;ℝᵈ)` with `Δu = div f` weakly.  Then `u = w + z` a.e. on `Ω`, with `w`
smooth and harmonic in `Ω`, `z ∈ H¹₀(Ω)` with weak gradient `Gz ∈ L²`, `‖Gz‖₂ ≤ ‖f‖₂`, and `w` has
weak gradient `G - Gz`. -/
theorem harmonic_split (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {u : E d → ℝ}
    {G f : Fin d → E d → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hG : ∀ i, MemLp (G i) 2 (volume.restrict Ω))
    (hgrad : ∀ i, HasWeakPartialDeriv i (G i) u Ω)
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict Ω))
    (heq : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, ∑ i, G i x * fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) =
        ∫ x in Ω, ∑ i, f i x * fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) :
    ∃ (w z : E d → ℝ) (Gz : Fin d → E d → ℝ),
      u =ᵐ[volume.restrict Ω] (fun x => w x + z x) ∧
      ContDiffOn ℝ ∞ w Ω ∧ InnerProductSpace.HarmonicOnNhd w Ω ∧
      MemH01 z Ω ∧
      (∀ i, MemLp (Gz i) 2 (volume.restrict Ω)) ∧
      (∀ i, HasWeakPartialDeriv i (Gz i) z Ω) ∧
      (∫ x in Ω, ∑ i, Gz i x ^ 2) ≤ ∫ x in Ω, ∑ i, f i x ^ 2 ∧
      (∀ i, MemLp (fun x => G i x - Gz i x) 2 (volume.restrict Ω)) ∧
      (∀ i, HasWeakPartialDeriv i (fun x => G i x - Gz i x) w Ω) := by
  classical
  set Fv : V Ω := toV f hf with hFv
  set K : Submodule ℝ (V Ω) := (H0 Ω).topologicalClosure with hK
  set e : V Ω := K.starProjection Fv with he_def
  have heK : e ∈ K := K.starProjection_apply_mem Fv
  obtain ⟨z, hzmem, hzweak, hzH⟩ := exists_z hΩ hb e heK
  have heL : ∀ i, MemLp (fun x => e.ofLp i x) 2 (volume.restrict Ω) := fun i => Lp.memLp (e.ofLp i)
  have hFae : ∀ i, ((Fv.ofLp i : L2 Ω) : E d → ℝ) =ᵐ[volume.restrict Ω] f i := toV_ae f hf
  -- orthogonality
  have horth : ∀ φ, IsTest Ω φ →
      ∑ i, ∫ x in Ω, (f i x - e.ofLp i x) * pdf φ i x = 0 := by
    intro φ hφ
    have hmem : grad hφ ∈ K := (H0 Ω).le_topologicalClosure ⟨φ, hφ, grad_ae hφ⟩
    have h0 : ⟪Fv - e, grad hφ⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero (K := K) Fv (grad hφ) hmem
    rw [inner_V] at h0
    rw [← h0]
    refine Finset.sum_congr rfl (fun i _ => integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (Fv.ofLp i) (e.ofLp i), hFae i, grad_ae hφ i] with x h1 h2 h3
    simp only [PiLp.sub_apply, h1, Pi.sub_apply, h3]
    rw [h2]
  have hpdf : ∀ φ, IsTest Ω φ → ∀ i, MemLp (pdf φ i) 2 (volume.restrict Ω) := fun φ hφ i =>
    hφ.memLp_pdf i
  -- energy identity for u - z
  have hE : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, ∑ i, (G i x - e.ofLp i x) * fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    intro φ h1 h2 h3
    have hφ : IsTest Ω φ := ⟨h1, h2, h3⟩
    have iG := fun i => integrable_mul2 (hG i) (hpdf φ hφ i)
    have iF := fun i => integrable_mul2 (hf i) (hpdf φ hφ i)
    have iE := fun i => integrable_mul2 (heL i) (hpdf φ hφ i)
    have iD : ∀ i, Integrable (fun x => (f i x - e.ofLp i x) * pdf φ i x) (volume.restrict Ω) :=
      fun i => integrable_mul2 ((hf i).sub (heL i)) (hpdf φ hφ i)
    have iS1 : Integrable (fun x => ∑ i, G i x * pdf φ i x) (volume.restrict Ω) :=
      integrable_finsetSum _ (fun i _ => iG i)
    have iS2 : Integrable (fun x => ∑ i, f i x * pdf φ i x) (volume.restrict Ω) :=
      integrable_finsetSum _ (fun i _ => iF i)
    have iS3 : Integrable (fun x => ∑ i, (f i x - e.ofLp i x) * pdf φ i x) (volume.restrict Ω) :=
      integrable_finsetSum _ (fun i _ => iD i)
    have iBC : Integrable (fun x => ∑ i, f i x * pdf φ i x - ∑ i, (f i x - e.ofLp i x) * pdf φ i x)
        (volume.restrict Ω) := iS2.sub iS3
    have hsplit : ∀ x, ∑ i, (G i x - e.ofLp i x) * pdf φ i x =
        ∑ i, G i x * pdf φ i x -
          (∑ i, f i x * pdf φ i x - ∑ i, (f i x - e.ofLp i x) * pdf φ i x) := by
      intro x
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    have hsum0 : ∫ x in Ω, ∑ i, (f i x - e.ofLp i x) * pdf φ i x = 0 := by
      rw [integral_finsetSum _ (fun i _ => iD i)]
      exact horth φ hφ
    have := heq φ h1 h2 h3
    change ∫ x in Ω, ∑ i, (G i x - e.ofLp i x) * pdf φ i x = 0
    simp only [hsplit]
    rw [integral_sub iS1 iBC, integral_sub iS2 iS3, hsum0]
    simp only [pdf] at this ⊢
    rw [this]; ring
  -- weak gradient of `u - z`
  have hw0 : ∀ i, HasWeakPartialDeriv i (fun x => G i x - e.ofLp i x) (fun x => u x - z x) Ω := by
    intro i ψ hψ hψc hψs
    have hT : IsTest Ω ψ := ⟨hψ, hψc, hψs⟩
    have i1 := integrable_mul2 hu (hpdf ψ hT i)
    have i2 := integrable_mul2 hzmem (hpdf ψ hT i)
    have i3 := integrable_mul2 (hG i) hT.memLp
    have i4 := integrable_mul2 (heL i) hT.memLp
    have a1 := hgrad i ψ hψ hψc hψs
    have a2 := hzweak i ψ hψ hψc hψs
    simp only [pdf] at i1 i2
    simp only [sub_mul]
    rw [integral_sub i1 i2, integral_sub i3 i4]
    rw [a1, a2]; ring
  set Gvec : E d → E d := fun x => WithLp.toLp 2 (fun i => G i x - e.ofLp i x) with hGvec
  have hloc : ∀ i, LocallyIntegrableOn (fun x => Gvec x i) Ω volume := by
    intro i
    apply locallyIntegrableOn_of_locallyIntegrable_restrict
    have h : LocallyIntegrable (fun x => G i x - e.ofLp i x) (volume.restrict Ω) :=
      ((hG i).sub (heL i)).locallyIntegrable (by norm_num)
    exact h
  have hlocw : LocallyIntegrableOn (fun x => u x - z x) Ω volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hu.sub hzmem).locallyIntegrable (by norm_num))
  obtain ⟨g, hgae, hgs, hgh⟩ := Rigidity.Weyl.weyl_of_energy hΩ hlocw hloc
    (fun i => by simpa [hGvec] using hw0 i)
    (fun φ h1 h2 h3 => by simpa [hGvec] using hE φ h1 h2 h3)
  refine ⟨g, z, fun i x => e.ofLp i x, ?_, hgs, hgh, hzH, heL, hzweak, ?_,
    fun i => (hG i).sub (heL i), ?_⟩
  · filter_upwards [hgae] with x hx
    simp only [hx]; ring
  · have h1 : ∫ x in Ω, ∑ i, (e.ofLp i x) ^ 2 = ‖e‖ ^ 2 := by
      rw [sq_norm_V_eq, integral_finsetSum _ (fun i _ => (heL i).integrable_sq)]
    have h2 : ∫ x in Ω, ∑ i, f i x ^ 2 = ‖Fv‖ ^ 2 := by
      rw [sq_norm_V_eq, integral_finsetSum _ (fun i _ => (hf i).integrable_sq)]
      refine Finset.sum_congr rfl (fun i _ => integral_congr_ae ?_)
      filter_upwards [hFae i] with x hx using by rw [hx]
    rw [h1, h2]
    exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le Fv) 2
  · intro i ψ hψ hψc hψs
    have := hw0 i ψ hψ hψc hψs
    rw [← this]
    refine integral_congr_ae ?_
    filter_upwards [hgae] with x hx using by rw [hx]

end Rigidity.HarmonicSplit
