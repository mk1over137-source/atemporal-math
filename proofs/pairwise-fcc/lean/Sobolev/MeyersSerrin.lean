/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Sobolev.PartitionOfUnity
import Sobolev.DeGiorgi.SobolevSpace

/-!
# Meyers–Serrin approximation (`W^{1,p}_loc`, `p ≥ 1`)

If `u ∈ L^p_loc(Ω)` has weak gradient `G ∈ L^p_loc(Ω)`, then for every `η > 0` there is `v ∈ C^∞(Ω)`
with `∫_Ω |v - u|^p < η` and `∫_Ω |∂ᵢ v - Gᵢ|^p < η` for all `i`. (No global integrability of `u`
or `G` is needed: the errors are global.) Proof: partition of unity `ψ j` subordinate to a locally
finite cover by relatively compact open sets `V j`, approximation of each `ψ j u` with error
`2^{-j-1} η` and support in `V j` (`exists_smooth_W1p_approx_of_supportedWitness`), and
`v = ∑ᶠ j, φ j`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

open DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)


omit [NeZero d] in
/-- On a neighbourhood of a point of `Ω`, sums over a locally finite family supported in the
`V j` are finite partial sums. -/
lemma exists_nhds_sum_range_eq_finsum {Ω : Set E} {V : ℕ → Set E}
    (hfin : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, {j | (V j ∩ U).Nonempty}.Finite) {x : E} (hx : x ∈ Ω) :
    ∃ U ∈ 𝓝 x, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → E → ℝ, (∀ j, Function.support (f j) ⊆ V j) →
      ∀ y ∈ U, ∑ j ∈ Finset.range N, f j y = ∑ᶠ j, f j y := by
  obtain ⟨U, hU, hF⟩ := hfin x hx
  obtain ⟨M, hM⟩ := hF.bddAbove
  refine ⟨U, hU, M + 1, fun N hN f hf y hy => ?_⟩
  refine (finsum_eq_sum_of_support_subset _ ?_).symm
  intro j hj
  have hjF : j ∈ {j | (V j ∩ U).Nonempty} := ⟨y, hf j hj, hy⟩
  have := hM hjF
  simp only [Finset.coe_range, Set.mem_Iio]
  omega

omit [NeZero d] in
/-- A function with support in a measurable set `V`: a.e.-strong measurability and `eLpNorm`
on `V` transfer to the whole space. -/
lemma aestronglyMeasurable_eLpNorm_of_support_subset {V : Set E} (hV : MeasurableSet V)
    {f : E → ℝ} (hsupp : Function.support f ⊆ V) (hf : AEStronglyMeasurable f (volume.restrict V))
    (q : ℝ≥0∞) :
    AEStronglyMeasurable f volume ∧ eLpNorm f q volume = eLpNorm f q (volume.restrict V) := by
  have hind : V.indicator f = f := Set.indicator_eq_self.2 hsupp
  have hm : AEStronglyMeasurable f volume := by
    rw [← hind]; exact (aestronglyMeasurable_indicator_iff hV).2 hf
  exact ⟨hm, (eLpNorm_restrict_eq_of_support_subset hm hsupp).symm⟩

omit [NeZero d] in
/-- Fatou + Minkowski: if `F` is, at each point of `Ω`, eventually the partial sum of `e j`,
then `∫_Ω |F|^p ≤ (∑ ‖e j‖_p)^p`. -/
lemma setLIntegral_rpow_le_of_eventually_sum {Ω : Set E} (hΩ : MeasurableSet Ω) {p : ℝ}
    (hp : 1 ≤ p) {F : E → ℝ} {e : ℕ → E → ℝ} (he : ∀ j, AEStronglyMeasurable (e j) volume)
    (hF : ∀ x ∈ Ω, ∀ᶠ N in atTop, F x = ∑ j ∈ Finset.range N, e j x) :
    ∫⁻ x in Ω, ‖F x‖ₑ ^ p ≤ (∑' j, eLpNorm (e j) (ENNReal.ofReal p) volume) ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hsm : ∀ N, AEStronglyMeasurable (fun x => ∑ j ∈ Finset.range N, e j x) volume :=
    fun N => Finset.aestronglyMeasurable_fun_sum _ (fun j _ => he j)
  calc ∫⁻ x in Ω, ‖F x‖ₑ ^ p
      = ∫⁻ x in Ω, Filter.liminf (fun N => ‖∑ j ∈ Finset.range N, e j x‖ₑ ^ p) atTop := by
        refine setLIntegral_congr_fun hΩ (fun x hx => ?_)
        rw [Filter.liminf_congr ((hF x hx).mono fun N hN => by rw [← hN]), Filter.liminf_const]
    _ ≤ Filter.liminf (fun N => ∫⁻ x in Ω, ‖∑ j ∈ Finset.range N, e j x‖ₑ ^ p) atTop :=
        lintegral_liminf_le' (fun N => ((hsm N).eNorm.pow_const p).restrict)
    _ ≤ (∑' j, eLpNorm (e j) (ENNReal.ofReal p) volume) ^ p := by
        refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun N => ?_)
        refine (setLIntegral_le_lintegral _ _).trans ?_
        rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp0]
        refine ENNReal.rpow_le_rpow ?_ hp0.le
        have h1 : eLpNorm (fun x => ∑ j ∈ Finset.range N, e j x) (ENNReal.ofReal p) volume
            = eLpNorm' (fun x => ∑ j ∈ Finset.range N, e j x) p volume := by
          rw [eLpNorm_eq_eLpNorm' (by simp; linarith) (by simp) (hsm N),
            ENNReal.toReal_ofReal hp0.le]
        rw [← h1]
        have h2 := eLpNorm_sum_le (f := e) (s := Finset.range N) (μ := volume) hp1
        have h3 : (∑ j ∈ Finset.range N, e j) = fun x => ∑ j ∈ Finset.range N, e j x := by
          funext x; simp [Finset.sum_apply]
        rw [h3] at h2
        exact h2.trans (sum_le_tsum _)

/-- Approximation of one piece `ψ u` of the partition. -/
lemma exists_piece_approx {Ω : Set E} {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} {G : E → E}
    (hu : ∀ K, IsCompact K → K ⊆ Ω → MemLp u (ENNReal.ofReal p) (volume.restrict K))
    (hG : ∀ K, IsCompact K → K ⊆ Ω → ∀ i,
      MemLp (fun x => G x i) (ENNReal.ofReal p) (volume.restrict K))
    (hw : HasWeakGrad G u Ω) {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {V : Set E}
    (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω) (hψV : tsupport ψ ⊆ V)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ tsupport φ ⊆ V ∧
      AEStronglyMeasurable (fun x => φ x - ψ x * u x) volume ∧
      eLpNorm (fun x => φ x - ψ x * u x) (ENNReal.ofReal p) volume < δ ∧
      ∀ i : Fin d,
        AEStronglyMeasurable (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) -
          (ψ x * G x i + fderiv ℝ ψ x (EuclideanSpace.single i 1) * u x)) volume ∧
        eLpNorm (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) -
          (ψ x * G x i + fderiv ℝ ψ x (EuclideanSpace.single i 1) * u x))
          (ENNReal.ofReal p) volume < δ := by
  have hVΩ' : V ⊆ Ω := subset_closure.trans hVΩ
  have hμ : volume.restrict V ≤ volume.restrict (closure V) :=
    Measure.restrict_mono subset_closure le_rfl
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have huV : MemLp u (ENNReal.ofReal p) (volume.restrict V) :=
    (hu _ hVc hVΩ).mono_measure hμ
  have hGV : ∀ i, MemLp (fun x => G x i) (ENNReal.ofReal p) (volume.restrict V) :=
    fun i => (hG _ hVc hVΩ i).mono_measure hμ
  have hK : IsCompact (tsupport ψ) :=
    hVc.of_isClosed_subset (isClosed_tsupport ψ) (hψV.trans subset_closure)
  have hψcs : HasCompactSupport ψ := hK
  have hψtop : MemLp ψ ⊤ (volume.restrict V) :=
    hψ.continuous.memLp_top_of_hasCompactSupport hψcs _
  have hdψc : ∀ i : Fin d, Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
    fun i => (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψtop : ∀ i : Fin d,
      MemLp (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) ⊤ (volume.restrict V) :=
    fun i => (hdψc i).memLp_top_of_hasCompactSupport
      (hψcs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)) _
  have hgrad_mem : ∀ i : Fin d, MemLp (fun x => ψ x * G x i +
      fderiv ℝ ψ x (EuclideanSpace.single i 1) * u x) (ENNReal.ofReal p) (volume.restrict V) :=
    fun i => (hψtop.fun_mul (hGV i)).add ((hdψtop i).fun_mul huV)
  let g : E → E := fun x => WithLp.toLp 2 (fun i => ψ x * G x i +
      fderiv ℝ ψ x (EuclideanSpace.single i 1) * u x)
  let W : MemW1pWitness (ENNReal.ofReal p) (fun x => ψ x * u x) V :=
    { memLp := hψtop.fun_mul huV
      weakGrad := g
      weakGrad_component_memLp := hgrad_mem
      isWeakGrad := fun i =>
        ((hw i).restrict hV hVΩ').mul_smooth hV hψ (huV.locallyIntegrable hp1)
          ((hGV i).locallyIntegrable hp1) }
  have hdψ0 : ∀ x, x ∉ tsupport ψ → fderiv ℝ ψ x = 0 := fun x hx =>
    Function.notMem_support.1 (fun h => hx (support_fderiv_subset ℝ h))
  obtain ⟨φ, hφs, -, hφsub, hφ1, hφ2⟩ :=
    exists_smooth_W1p_approx_of_supportedWitness hV hp W hK hψV tsupport_mul_subset_left
      (fun i => closure_minimal (fun x hx => by
        by_contra hxK
        apply hx
        simp [W, g, image_eq_zero_of_notMem_tsupport hxK, hdψ0 x hxK]) (isClosed_tsupport ψ))
  obtain ⟨n, hn1, hn2⟩ := ((hφ1.eventually (gt_mem_nhds hδ)).and
    (Filter.eventually_all.2 fun i => (hφ2 i).eventually (gt_mem_nhds hδ))).exists
  have hφ0 : ∀ x, x ∉ V → φ n x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hφsub n h))
  have hdφ0 : ∀ x, x ∉ V → fderiv ℝ (φ n) x = 0 := fun x hx =>
    Function.notMem_support.1 (fun h => hx (hφsub n (support_fderiv_subset ℝ h)))
  have hψ0 : ∀ x, x ∉ V → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hψV h))
  have hdψ0' : ∀ x, x ∉ V → fderiv ℝ ψ x = 0 := fun x hx => hdψ0 x (fun h => hx (hψV h))
  have hA := aestronglyMeasurable_eLpNorm_of_support_subset hV.measurableSet
    (f := fun x => φ n x - ψ x * u x)
    (fun x hx => by by_contra h; exact hx (by simp [hφ0 x h, hψ0 x h]))
    ((hφs n).continuous.aestronglyMeasurable.sub W.memLp.aestronglyMeasurable) (ENNReal.ofReal p)
  refine ⟨φ n, hφs n, hφsub n, hA.1, hA.2 ▸ hn1, fun i => ?_⟩
  have hB := aestronglyMeasurable_eLpNorm_of_support_subset hV.measurableSet
    (f := fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1) -
          (ψ x * G x i + fderiv ℝ ψ x (EuclideanSpace.single i 1) * u x))
    (fun x hx => by by_contra h; exact hx (by simp [hdφ0 x h, hψ0 x h, hdψ0' x h]))
    ((((hφs n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.sub
      (hgrad_mem i).aestronglyMeasurable) (ENNReal.ofReal p)
  exact ⟨hB.1, hB.2 ▸ hn2 i⟩

/-- **Meyers–Serrin** approximation for `W^{1,p}_loc(Ω)`, `1 ≤ p < ∞`. -/
theorem exists_contDiffOn_approx {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 ≤ p)
    {u : E → ℝ} {G : E → E}
    (hu : ∀ K, IsCompact K → K ⊆ Ω → MemLp u (ENNReal.ofReal p) (volume.restrict K))
    (hG : ∀ K, IsCompact K → K ⊆ Ω → ∀ i,
      MemLp (fun x => G x i) (ENNReal.ofReal p) (volume.restrict K))
    (hw : HasWeakGrad G u Ω) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ v : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v Ω ∧
      ∫⁻ x in Ω, ‖v x - u x‖ₑ ^ p < η ∧
      ∀ i : Fin d, ∫⁻ x in Ω, ‖fderiv ℝ v x (EuclideanSpace.single i 1) - G x i‖ₑ ^ p < η := by
  obtain ⟨ψ, V, hψ, hV, hVc, hVΩ, hψV, hfin, hsum⟩ := exists_partitionOfUnity_open hΩ
  have hp0 : 0 < p := by linarith
  -- choose the total budget `ε` with `ε^p ≤ η`
  have hev : ∀ᶠ B in 𝓝 (0 : ℝ≥0∞), B ^ p < η := by
    have h := (ENNReal.continuous_rpow_const (y := p)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos hp0] at h
    exact h.eventually (gt_mem_nhds hη)
  obtain ⟨ε, hε0, hε⟩ := ENNReal.nhds_zero_basis.eventually_iff.1 hev
  obtain ⟨δ, hδ0, hδsum⟩ := ENNReal.exists_pos_sum_of_countable hε0.ne' ℕ
  have hpiece := fun j => exists_piece_approx hp hu hG hw (hψ j) (hV j) (hVc j) (hVΩ j) (hψV j)
    (δ := δ j) (by exact_mod_cast hδ0 j)
  choose φ hφs hφsub hm1 hb1 hb2 using hpiece
  -- local structure near a point of `Ω`
  have hloc : ∀ x ∈ Ω, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (fun y => ∑ᶠ j, φ j y) =ᶠ[𝓝 x] (fun y => ∑ j ∈ Finset.range N, φ j y) ∧
      (fun y => ∑ j ∈ Finset.range N, ψ j y) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    intro x hx
    obtain ⟨U, hU, N₀, hN₀⟩ := exists_nhds_sum_range_eq_finsum hfin hx
    refine ⟨N₀, fun N hN => ⟨Filter.eventually_of_mem hU fun y hy =>
      (hN₀ N hN φ (fun j => (subset_tsupport _).trans (hφsub j)) y hy).symm, ?_⟩⟩
    filter_upwards [Filter.inter_mem hU (hΩ.mem_nhds hx)] with y hy
    exact (hN₀ N hN ψ (fun j => (subset_tsupport _).trans (hψV j)) y hy.1).trans (hsum y hy.2)
  have hδle : ∀ {a : ℕ → ℝ≥0∞}, (∀ j, a j < δ j) → (∑' j, a j) ^ p < η := fun ha =>
    hε ((tsum_le_tsum fun j => (ha j).le).trans_lt hδsum)
  refine ⟨fun x => ∑ᶠ j, φ j x, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨N₀, hN₀⟩ := hloc x hx
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ j ∈ Finset.range N₀, φ j y) :=
      ContDiff.sum fun j _ => hφs j
    exact (hcd.contDiffAt.congr_of_eventuallyEq (hN₀ N₀ le_rfl).1).contDiffWithinAt
  · refine lt_of_le_of_lt (setLIntegral_rpow_le_of_eventually_sum hΩ.measurableSet hp hm1
      (fun x hx => ?_)) (hδle hb1)
    obtain ⟨N₀, hN₀⟩ := hloc x hx
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have hv := (hN₀ N hN).1.eq_of_nhds
    have h1 := (hN₀ N hN).2.eq_of_nhds
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, hv, one_mul]
  · intro i
    refine lt_of_le_of_lt (setLIntegral_rpow_le_of_eventually_sum hΩ.measurableSet hp
      (fun j => (hb2 j i).1) (fun x hx => ?_)) (hδle fun j => (hb2 j i).2)
    obtain ⟨N₀, hN₀⟩ := hloc x hx
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have h1 := (hN₀ N hN).2.eq_of_nhds
    have hdv : fderiv ℝ (fun y => ∑ᶠ j, φ j y) x = ∑ j ∈ Finset.range N, fderiv ℝ (φ j) x :=
      ((hN₀ N hN).1.fderiv_eq).trans
        (fderiv_fun_sum fun j _ => ((hφs j).differentiable (by simp)).differentiableAt)
    have hdψ : ∑ j ∈ Finset.range N, fderiv ℝ (ψ j) x = 0 :=
      (fderiv_fun_sum fun j _ => ((hψ j).differentiable (by simp)).differentiableAt).symm.trans
        (((hN₀ N hN).2.fderiv_eq).trans (fderiv_const_apply 1))
    have e1 : ∑ j ∈ Finset.range N, fderiv ℝ (ψ j) x (EuclideanSpace.single i 1) = 0 := by
      rw [← _root_.sum_apply, hdψ]; rfl
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, e1, h1,
      hdv, _root_.sum_apply]
    ring

end Sobolev
