module

public import FccCharts
import FccShellProof
import FccSite
import FccOverlap
import FccTransport
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.MetricSpace.Thickening

/-!
P17. A finite triple of unit lattice labels close enough to the image of a
primitive basis under a proper rotation is itself the image under some proper
rotation. A basis norm estimate then bounds the gap of the corresponding frames.
-/

public section

namespace Fcc

/-- A proper rotation approximately labels the entire contact star at x. -/
@[expose] def describes (α D : ℝ) (X : Finset Point) (x : Point) (R : OrthogonalMap) : Prop :=
  isRotation R ∧ ∃ f : Point → Point,
    Set.BijOn f (star lattice 0) (contacts α X x) ∧
    ∀ v ∈ star lattice 0, dist (f v) (x + R v) ≤ D * α

private theorem rotation_inverse {R : OrthogonalMap} (hr : isRotation R) :
    isRotation R.symm := by
  have he : R.toLinearEquiv.toLinearMap ∘ₗ R.symm.toLinearEquiv.toLinearMap =
      LinearMap.id := by
    ext x : 1
    exact R.apply_symm_apply x
  have h := congrArg (fun f : Point →ₗ[ℝ] Point => LinearMap.det f) he
  unfold isRotation at hr ⊢
  rwa [LinearMap.det_comp, hr, one_mul, LinearMap.det_id] at h

private abbrev FrameOp := Point →L[ℝ] Point

private theorem basis_images :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : OrthogonalMap, isRotation R →
      ∀ v : Fin 3 → Point, (∀ i, v i ∈ star lattice 0) →
      (∀ i, dist (v i) (R (overlapBasis i)) ≤ δ) →
      ∃ g : OrthogonalMap, isRotation g ∧ g '' lattice = lattice ∧
        ∀ i, g (overlapBasis i) = v i := by
  let K := (unitary FrameOp : Set FrameOp) ∩ {U : FrameOp | U.det = 1}
  have hk : IsCompact K :=
    isCompact_unitary.inter_right (isClosed_eq ContinuousLinearMap.continuous_det continuous_const)
  let imageOf := fun U : FrameOp => fun i => U (overlapBasis i)
  let S := imageOf '' K
  have hs : IsCompact S := hk.image (by unfold imageOf; fun_prop)
  let T := {v : Fin 3 → Point | ∀ i, v i ∈ star lattice 0}
  have ht : T.Finite := Set.Finite.pi' fun _ => by
    simpa only [star, dist_zero_right] using shell_finite 1
  have ho : IsOpen (T \ S)ᶜ := ht.sdiff.isClosed.isOpen_compl
  obtain ⟨δ, hd, hδ⟩ := hs.exists_cthickening_subset_open ho (fun _ h h' => h'.2 h)
  refine ⟨δ, hd, ?_⟩
  intro R hr v hv he
  let U := (Unitary.linearIsometryEquiv.symm R).val
  have hu : U ∈ K := ⟨(Unitary.linearIsometryEquiv.symm R).property, hr⟩
  have hvs : v ∈ S := by
    by_contra hn
    exact hδ (Metric.mem_cthickening_of_dist_le v (imageOf U) δ S ⟨U, hu, rfl⟩
      ((dist_pi_le_iff hd.le).mpr he)) ⟨hv, hn⟩
  obtain ⟨M, hm, rfl⟩ := hvs
  let g : OrthogonalMap := Unitary.linearIsometryEquiv ⟨M, hm.1⟩
  exact ⟨g, hm.2, overlapSymmetry g (fun i => (hv i).1), fun _ => rfl⟩

private theorem describes_orbit {α D : ℝ} {X : Finset Point} {x : Point}
    {R S : OrthogonalMap} (hr : describes α D X x R) (hs : S ∈ orbit R) :
    describes α D X x S := by
  refine ⟨orbit_rotation hr.1 hs, ?_⟩
  obtain ⟨g, -, hg, rfl⟩ := hs
  obtain ⟨f, hb, hf⟩ := hr.2
  have hm : Set.MapsTo g (star lattice 0) (star lattice 0) := by
    intro z hz
    refine ⟨hg.subset (Set.mem_image_of_mem g hz.1), ?_⟩
    rw [dist_zero_right, g.norm_map]
    simpa using hz.2
  have hfin : (star lattice 0).Finite := by
    simpa only [star, dist_zero_right] using shell_finite 1
  have hbij := (hfin.injOn_iff_bijOn_of_mapsTo hm).mp g.injective.injOn
  exact ⟨f ∘ g, hb.comp hbij, fun _ hv => hf _ (hm hv)⟩

private theorem match_basis {α D : ℝ} {X : Finset Point} {x : Point} {R S : OrthogonalMap}
    {f g : Point → Point} (hb : Set.MapsTo f (star lattice 0) (contacts α X x))
    (hf : ∀ v ∈ star lattice 0, dist (f v) (x + R v) ≤ D * α)
    (hc : Set.SurjOn g (star lattice 0) (contacts α X x))
    (hg : ∀ v ∈ star lattice 0, dist (g v) (x + S v) ≤ D * α) :
    ∃ v : Fin 3 → Point, (∀ i, v i ∈ star lattice 0) ∧
      ∀ i, dist (S (v i)) (R (overlapBasis i)) ≤ 2 * D * α := by
  have hu (i) : overlapBasis i ∈ star lattice 0 := by
    obtain ⟨hi, hn⟩ := overlapBasis_unit i
    exact ⟨hi, by simpa⟩
  choose v hv he using fun i => hc (hb (hu i))
  refine ⟨v, hv, ?_⟩
  intro i
  have ht := hg _ (hv i)
  rw [he] at ht
  rw [← dist_add_left x]
  linarith [dist_triangle_left (x + S (v i)) (x + R (overlapBasis i)) (f (overlapBasis i)),
    hf _ (hu i)]

private theorem match_frames :
    ∃ δ K : ℝ, 0 < δ ∧ ∀ {α D : ℝ}, 2 * D * α ≤ δ →
      ∀ {X : Finset Point} {x : Point} {R S : OrthogonalMap},
        describes α D X x R → describes α D X x S →
        ∃ T ∈ orbit S, frameGap R T ≤ K * (2 * D * α) := by
  obtain ⟨δ, hd, hδ⟩ := basis_images
  obtain ⟨K, -, hK⟩ := overlapBasis.exists_opNorm_le (F := Point)
  refine ⟨δ, K, hd, ?_⟩
  intro α D hsmall X x R S hr hs
  obtain ⟨f, hb, hf⟩ := hr.2
  obtain ⟨g, hc, hg⟩ := hs.2
  obtain ⟨v, hv, he⟩ := match_basis hb.mapsTo hf hc.surjOn hg
  have h (i) : dist (v i) ((R.trans S.symm) (overlapBasis i)) ≤ δ := by
    rw [← S.isometry.dist_eq]
    simpa using (he i).trans hsmall
  obtain ⟨g, hrot, hg, hm⟩ := hδ _ (rotation_trans hr.1 (rotation_inverse hs.1)) v hv h
  refine ⟨g.trans S, ⟨g, hrot, hg, rfl⟩, hK (dist_nonneg.trans (he 0)) ?_⟩
  intro i
  change ‖R (overlapBasis i) - S (g (overlapBasis i))‖ ≤ _
  rw [hm, ← dist_eq_norm, dist_comm]
  exact he i

private theorem assemble_frames {α C : ℝ} {X G : Finset Point} {A : Point → OrthogonalMap}
    (hlab : ∀ s : FramedSite, s.1 ∈ G → s.2 ∈ orbit (A s.1) →
      describes α C X s.1 s.2)
    (hnear : ∀ s : FramedSite, s.1 ∈ G → s.2 ∈ orbit (A s.1) →
      ∀ y ∈ contacts α X s.1, y ∈ G → ∃ T ∈ orbit (A y), frameGap s.2 T ≤ C * α)
    (hsmall : 2 * (C * α) < 1) :
    ∃ step, frameSystem α C X G A step := by
  choose! f hb hf using fun s hx hr => (hlab s hx hr).2
  choose! next ho hg using hnear
  let step : FramedSite → Point → FramedSite := fun s v => (f s v, next s (f s v))
  refine ⟨step, fun x hx => ⟨(hlab (x, A x) hx (orbit_self _)).1, ?_⟩⟩
  intro R hR
  refine ⟨hb (x, R) hx hR, ?_⟩
  intro v hv
  refine ⟨hf (x, R) hx hR v hv, ?_⟩
  intro hy
  have hmem := (hb (x, R) hx hR).mapsTo hv
  have ht := ho (x, R) hx hR _ hmem hy
  have hgap := hg (x, R) hx hR _ hmem hy
  refine ⟨ht, hgap, fun S hs hdist => orbit_eq_of_gap_lt_one hs ht ?_⟩
  change frameGap S (next (x, R) (f (x, R) v)) < 1
  unfold frameGap at hdist hgap ⊢
  simp only [← dist_eq_norm] at hdist hgap ⊢
  exact (dist_triangle_left _ _ R.toContinuousLinearEquiv.toContinuousLinearMap).trans_lt
    ((add_le_add hdist hgap).trans_lt (by linarith))

/-- P17. If a frame at each site also describes every adjacent site of G,
one can transport all lattice labelings uniquely, with a uniform gap bound. -/
theorem framesOfCommon (D : ℝ) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ α : ℝ, 0 ≤ α → α < a →
      ∀ X G : Finset Point, (∀ x ∈ G, ∃ R, describes α D X x R ∧
        ∀ y ∈ contacts α X x, y ∈ G → describes α D X y R) →
      ∃ A step, frameSystem α C X G A step := by
  obtain ⟨δ, K, hd, hmatch⟩ := match_frames
  let C := max 1 (max D (K * (2 * D)))
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hD : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hK : K * (2 * D) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨min δ 1 / (2 * C), C, by positivity, hc, ?_⟩
  intro α hα ha X G h
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ((lt_div_iff₀ (by positivity : 0 < 2 * C)).mp ha)
  have hsmall : 2 * D * α ≤ δ := by
    linarith [mul_le_mul_of_nonneg_right hD hα]
  choose! A hA hcommon using h
  refine ⟨A, assemble_frames ?_ ?_ (by linarith)⟩
  · intro s hx hr
    obtain ⟨hrot, f, hb, hf⟩ := describes_orbit (hA _ hx) hr
    exact ⟨hrot, f, hb, fun _ hv => (hf _ hv).trans (mul_le_mul_of_nonneg_right hD hα)⟩
  · intro s hx hr y hy hgy
    have hdesc := describes_orbit (hcommon _ hx _ hy hgy) hr
    obtain ⟨T, ht, hgap⟩ := hmatch hsmall hdesc (hA y hgy)
    exact ⟨T, ht, hgap.trans (by linarith [mul_le_mul_of_nonneg_right hK hα])⟩

/-- The simultaneous descriptions in the pure region supply P17's frame system. -/
theorem frameSystemOfDescriptions (h : ∃ L a D : ℝ, 16 < L ∧ 0 < a ∧ 0 < D ∧
    ∀ α : ℝ, 0 < α → α < a → ∀ X : Finset Point, separated α X →
      let G := X \ bad α L X
      ∀ x ∈ G, ∃ R, describes α D X x R ∧
        ∀ y ∈ contacts α X x, y ∈ G → describes α D X y R) :
    ∃ L a C : ℝ, 16 < L ∧ 0 < a ∧ 0 < C ∧
      ∀ α : ℝ, 0 < α → α < a → ∀ X : Finset Point, separated α X →
        ∃ A step, frameSystem α C X (X \ bad α L X) A step := by
  obtain ⟨L, a, D, hl, ha, -, hdesc⟩ := h
  obtain ⟨b, C, hb, hc, hf⟩ := framesOfCommon D
  refine ⟨L, min a b, C, hl, lt_min ha hb, hc, ?_⟩
  intro α hα hsmall X hsep
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hsmall
  exact hf α hα.le h₂ X _ (hdesc α hα h₁ X hsep)

end Fcc

