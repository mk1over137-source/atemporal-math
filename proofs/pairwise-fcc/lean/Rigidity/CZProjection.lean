-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.CZOperator
import Rigidity.HarmonicSplit
import Rigidity.BabyKorn

/-!
# Calderón–Zygmund, step 1: the Helmholtz projection on `ℝⁿ`

`helm f` is the orthogonal projection of `f ∈ L²(ℝⁿ;ℝⁿ)` onto the closure `KR n` of
`{∇φ : φ ∈ C_c^∞(ℝⁿ)}` (the Hilbert space `HarmonicSplit.V univ`, as in the harmonic split, but
on all of `ℝⁿ`), and `0` for fields that are not in `L²`.  It satisfies `IsHelmholtz`
(`isHelmholtz_helm`): linearity and the `L²` bound and symmetry are those of an orthogonal
projection; `helm f` is curl-free because `∫ ∂ᵢψ ∂ⱼφ = ∫ ∂ⱼψ ∂ᵢφ` passes to the closure, and
`div(helm f − f) = 0` because `f − helm f ⟂ ∇φ`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter
open scoped InnerProductSpace

noncomputable section

namespace Rigidity
namespace CZ

open HarmonicSplit

variable {n : ℕ} [NeZero n]

/-- `L²(ℝⁿ)ⁿ`. -/
abbrev VR (n : ℕ) : Type := V (univ : Set (E n))

/-- The closure of the gradients of test functions in `L²(ℝⁿ)ⁿ`. -/
abbrev KR (n : ℕ) : Submodule ℝ (VR n) := (H0 (univ : Set (E n))).topologicalClosure

omit [NeZero n] in
lemma ae_univ {p : E n → Prop} (h : ∀ᵐ x ∂(volume.restrict (univ : Set (E n))), p x) :
    ∀ᵐ x ∂volume, p x :=
  ae_mono (Measure.restrict_univ (μ := (volume : Measure (E n)))).ge h

omit [NeZero n] in
lemma ae_univ' {p : E n → Prop} (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂(volume.restrict (univ : Set (E n))), p x :=
  ae_mono (Measure.restrict_univ (μ := (volume : Measure (E n)))).le h

omit [NeZero n] in
lemma memLp_univ {f : E n → ℝ} (h : MemLp f 2 (volume.restrict (univ : Set (E n)))) :
    MemLp f 2 volume :=
  h.mono_measure (Measure.restrict_univ (μ := (volume : Measure (E n)))).ge

omit [NeZero n] in
lemma isL2_restrict {f : Fin n → E n → ℝ} (hf : IsL2 f) (i : Fin n) :
    MemLp (f i) 2 (volume.restrict (univ : Set (E n))) := by
  rw [Measure.restrict_univ]; exact hf i

omit [NeZero n] in
lemma memLp_VR (v : VR n) (i : Fin n) : MemLp (v.ofLp i : E n → ℝ) 2 volume :=
  memLp_univ (Lp.memLp (v.ofLp i))

omit [NeZero n] in
lemma toV_ae' (f : Fin n → E n → ℝ) (hf : IsL2 f) (i : Fin n) :
    ((toV f (isL2_restrict hf)).ofLp i : E n → ℝ) =ᵐ[volume] f i :=
  ae_univ (toV_ae f (isL2_restrict hf) i)

omit [NeZero n] in
lemma VR_ext {v w : VR n} (h : ∀ i, (v.ofLp i : E n → ℝ) =ᵐ[volume] w.ofLp i) : v = w := by
  exact WithLp.ofLp_injective _ (funext fun i => Lp.ext (ae_univ' (h i)))

omit [NeZero n] in
/-- `⟪v, w⟫ = ∫ ∑ᵢ vᵢ wᵢ`. -/
lemma inner_VR (v w : VR n) :
    ⟪v, w⟫_ℝ = ∫ x, ∑ i, (v.ofLp i : E n → ℝ) x * (w.ofLp i : E n → ℝ) x := by
  rw [inner_V]
  simp only [setIntegral_univ]
  exact (integral_finsetSum _ fun i _ => (memLp_VR v i).integrable_mul (memLp_VR w i)).symm

omit [NeZero n] in
/-- `‖v‖² = ∫ ∑ᵢ vᵢ²`. -/
lemma sq_norm_VR (v : VR n) : ‖v‖ ^ 2 = ∫ x, ∑ i, (v.ofLp i : E n → ℝ) x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_VR]
  simp [sq]

/-- The Helmholtz projection of an `L²` field, as an element of `L²(ℝⁿ)ⁿ`. -/
def helmV (f : Fin n → E n → ℝ) (hf : IsL2 f) : VR n :=
  (KR n).starProjection (toV f (isL2_restrict hf))

/-- **The Helmholtz projection** on bare vector fields (`0` outside `L²`). -/
def helm (f : Fin n → E n → ℝ) : Fin n → E n → ℝ := by
  classical
  exact if hf : IsL2 f then fun i => ((helmV f hf).ofLp i : E n → ℝ) else 0

omit [NeZero n] in
lemma helm_eq {f : Fin n → E n → ℝ} (hf : IsL2 f) (i : Fin n) :
    helm f i = ((helmV f hf).ofLp i : E n → ℝ) := by
  simp [helm, hf]

omit [NeZero n] in
lemma toV_add {f g : Fin n → E n → ℝ} (hf : IsL2 f) (hg : IsL2 g) :
    toV (f + g) (isL2_restrict (IsHelmholtz.isL2_add hf hg)) =
      toV f (isL2_restrict hf) + toV g (isL2_restrict hg) := by
  refine VR_ext fun i => ?_
  filter_upwards [toV_ae' (f + g) (IsHelmholtz.isL2_add hf hg) i, toV_ae' f hf i, toV_ae' g hg i,
    ae_univ (Lp.coeFn_add ((toV f (isL2_restrict hf)).ofLp i)
      ((toV g (isL2_restrict hg)).ofLp i))] with x h1 h2 h3 h4
  simp only [PiLp.add_apply] at h4 ⊢
  rw [h1, h4]
  simp only [Pi.add_apply]
  rw [h2, h3]

omit [NeZero n] in
lemma isL2_smul (c : ℝ) {f : Fin n → E n → ℝ} (hf : IsL2 f) : IsL2 (c • f) :=
  fun i => (hf i).const_smul c

omit [NeZero n] in
lemma toV_smul (c : ℝ) {f : Fin n → E n → ℝ} (hf : IsL2 f) :
    toV (c • f) (isL2_restrict (isL2_smul c hf)) = c • toV f (isL2_restrict hf) := by
  refine VR_ext fun i => ?_
  filter_upwards [toV_ae' (c • f) (isL2_smul c hf) i, toV_ae' f hf i,
    ae_univ (Lp.coeFn_smul c ((toV f (isL2_restrict hf)).ofLp i))] with x h1 h2 h3
  simp only [PiLp.smul_apply] at h3 ⊢
  rw [h1, h3]
  simp only [Pi.smul_apply]
  rw [h2]

omit [NeZero n] in
lemma helmV_mem (f : Fin n → E n → ℝ) (hf : IsL2 f) : helmV f hf ∈ KR n :=
  (KR n).starProjection_apply_mem _

omit [NeZero n] in
/-- Gradients of test functions lie in `KR n`. -/
lemma grad_mem_KR {φ : E n → ℝ} (hφ : IsTest univ φ) : grad hφ ∈ KR n :=
  (H0 univ).le_topologicalClosure ⟨φ, hφ, grad_ae hφ⟩

omit [NeZero n] in
lemma grad_ae' {φ : E n → ℝ} (hφ : IsTest univ φ) (i : Fin n) :
    ((grad hφ).ofLp i : E n → ℝ) =ᵐ[volume] pdf φ i :=
  ae_univ (grad_ae hφ i)

omit [NeZero n] in
lemma isTest_univ {φ : E n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    IsTest univ φ :=
  ⟨hφ, hc, subset_univ _⟩

omit [NeZero n] in
/-- Fields in `KR n` are curl-free. -/
lemma curlFree_of_mem_KR {v : VR n} (hv : v ∈ KR n) :
    CurlFree univ fun i => (v.ofLp i : E n → ℝ) := by
  intro φ hφ hc _ i j
  simp only [Measure.restrict_univ]
  have hT := isTest_univ (n := n) (φ := φ) hφ hc
  -- the test field `W_k = δ_{ki} ∂_jφ − δ_{kj} ∂_iφ`
  set W : Fin n → E n → ℝ := fun k x =>
    (if k = i then pdf φ j x else 0) - (if k = j then pdf φ i x else 0) with hW
  have hWL2 : IsL2 W := fun k => by
    simp only [hW]
    refine MemLp.sub (f := fun x => if k = i then pdf φ j x else 0)
      (g := fun x => if k = j then pdf φ i x else 0) ?_ ?_
    · split_ifs
      · exact memLp_univ (hT.memLp_pdf j)
      · exact MemLp.zero
    · split_ifs
      · exact memLp_univ (hT.memLp_pdf i)
      · exact MemLp.zero
  set w := toV W (isL2_restrict hWL2) with hw
  -- `⟪u, w⟫ = ∫ uᵢ ∂ⱼφ − ∫ uⱼ ∂ᵢφ`
  have hform : ∀ u : VR n, ⟪u, w⟫_ℝ = (∫ x, (u.ofLp i : E n → ℝ) x * pdf φ j x) -
      ∫ x, (u.ofLp j : E n → ℝ) x * pdf φ i x := by
    intro u
    rw [inner_VR]
    have hpi : MemLp (pdf φ i) 2 volume := memLp_univ (hT.memLp_pdf i)
    have hpj : MemLp (pdf φ j) 2 volume := memLp_univ (hT.memLp_pdf j)
    rw [← integral_sub (by exact (memLp_VR u i).integrable_mul hpj)
      (by exact (memLp_VR u j).integrable_mul hpi)]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 (toV_ae' W hWL2)] with x hx
    rw [hw]
    simp only [hx]
    simp only [hW, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- it vanishes on gradients, hence on the closure
  have hH0 : H0 univ ≤ (ℝ ∙ w)ᗮ := by
    rintro u ⟨ψ, hψ, hu⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hform]
    have hu' : ∀ k, (u.ofLp k : E n → ℝ) =ᵐ[volume] pdf ψ k := fun k => ae_univ (hu k)
    have e1 : ∫ x, (u.ofLp i : E n → ℝ) x * pdf φ j x = ∫ x, pdf ψ i x * pdf φ j x :=
      integral_congr_ae (by filter_upwards [hu' i] with x hx; rw [hx])
    have e2 : ∫ x, (u.ofLp j : E n → ℝ) x * pdf φ i x = ∫ x, pdf ψ j x * pdf φ i x :=
      integral_congr_ae (by filter_upwards [hu' j] with x hx; rw [hx])
    rw [e1, e2, sub_eq_zero]
    exact BabyKorn.swap_smooth hψ.1 hφ hc i j
  have hcl : KR n ≤ (ℝ ∙ w)ᗮ :=
    Submodule.topologicalClosure_minimal _ hH0 (Submodule.isClosed_orthogonal _)
  have h0 := (Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hcl hv))
  rw [hform, sub_eq_zero] at h0
  exact h0

omit [NeZero n] in
/-- **The Helmholtz projection satisfies `IsHelmholtz`.** -/
theorem isHelmholtz_helm : IsHelmholtz (helm (n := n)) where
  memLp f hf i := by rw [helm_eq hf]; exact memLp_VR _ i
  norm_le f hf := by
    have h1 : ∫ x, ∑ i, helm f i x ^ 2 = ‖helmV f hf‖ ^ 2 := by
      rw [sq_norm_VR]; simp only [helm_eq hf]
    have h2 : ‖toV f (isL2_restrict hf)‖ ^ 2 = ∫ x, ∑ i, f i x ^ 2 := by
      rw [sq_norm_VR]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 (toV_ae' f hf)] with x hx
      simp only [hx]
    rw [h1, ← h2]
    exact pow_le_pow_left₀ (norm_nonneg _) ((KR n).norm_starProjection_apply_le _) 2
  add f g hf hg i := by
    have hfg := IsHelmholtz.isL2_add hf hg
    rw [helm_eq hfg, helm_eq hf, helm_eq hg]
    have : helmV (f + g) hfg = helmV f hf + helmV g hg := by
      simp only [helmV, toV_add hf hg, map_add]
    rw [this]
    rw [PiLp.add_apply]
    exact ae_univ (Lp.coeFn_add ((helmV f hf).ofLp i) ((helmV g hg).ofLp i))
  smul c f hf i := by
    have hcf := isL2_smul c hf
    rw [helm_eq hcf, helm_eq hf]
    have : helmV (c • f) hcf = c • helmV f hf := by
      simp only [helmV, toV_smul c hf, map_smul]
    rw [this]
    rw [PiLp.smul_apply]
    exact ae_univ (Lp.coeFn_smul c ((helmV f hf).ofLp i))
  symm f g hf hg := by
    have e1 : ⟪helmV f hf, toV g (isL2_restrict hg)⟫_ℝ = ∫ x, ∑ i, helm f i x * g i x := by
      rw [inner_VR]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 (toV_ae' g hg)] with x hx
      simp only [hx, helm_eq hf]
    have e2 : ⟪toV f (isL2_restrict hf), helmV g hg⟫_ℝ = ∫ x, ∑ i, f i x * helm g i x := by
      rw [inner_VR]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 (toV_ae' f hf)] with x hx
      simp only [hx, helm_eq hg]
    rw [← e1, ← e2]
    exact Submodule.inner_starProjection_left_eq_right _ _ _
  curlFree f hf := by
    have := curlFree_of_mem_KR (helmV_mem f hf)
    simpa only [← helm_eq hf] using this
  divFree f hf := by
    intro φ hφ hc _
    rw [setIntegral_univ]
    have hT := isTest_univ (n := n) (φ := φ) hφ hc
    have h0 : ⟪toV f (isL2_restrict hf) - helmV f hf, grad hT⟫_ℝ = 0 :=
      (KR n).starProjection_inner_eq_zero (toV f (isL2_restrict hf)) (grad hT) (grad_mem_KR hT)
    rw [inner_VR] at h0
    rw [← neg_eq_zero, ← integral_neg, ← h0]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 (toV_ae' f hf), ae_all_iff.2 (grad_ae' hT),
      ae_all_iff.2 fun i => ae_univ (Lp.coeFn_sub ((toV f (isL2_restrict hf)).ofLp i)
        ((helmV f hf).ofLp i))] with x h1 h2 h3
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.sub_apply, h3 i, Pi.sub_apply, h1, h2, helm_eq hf]
    ring_nf
    rfl

end CZ
end Rigidity
