module

public import FccCharts
import FccGrid
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
P22. Identify a chart transition by distances to a centre and three generators.
The parity computation follows FccBox. The Gram step specializes the conclusion
of Tau Ceti's `exists_linearIsometryEquiv_of_inner_eq` to an explicit basis.
-/

public section

noncomputable section

namespace Fcc

/-- Three unit steps, each omitting one coordinate. -/
private def overlapStep (i : Fin 3) : Point :=
  meshPoint fun j => if j = i then 0 else 1

private theorem overlapStep_span : ⊤ ≤ Submodule.span ℝ (Set.range overlapStep) := by
  intro x _
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
  refine ⟨fun i => Real.sqrt 2 * ((∑ j, x j) / 2 - x i), ?_⟩
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [overlapStep, meshPoint, grid, Fin.sum_univ_three] <;>
    field_simp <;> ring

/-- A primitive FCC basis consisting of contact vectors. -/
def overlapBasis : Module.Basis (Fin 3) ℝ Point :=
  basisOfTopLeSpanOfCardEqFinrank overlapStep overlapStep_span
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

/-- Each primitive generator belongs to the first shell. -/
theorem overlapBasis_unit (i : Fin 3) :
    overlapBasis i ∈ lattice ∧ ‖overlapBasis i‖ = 1 := by
  simp only [overlapBasis, coe_basisOfTopLeSpanOfCardEqFinrank]
  refine ⟨(mesh_lattice_iff _).mpr ?_, ?_⟩
  · fin_cases i <;> decide
  · have h := twice_norm_sq_grid (fun j => if j = i then 0 else 1)
    rw [← meshPoint, ← overlapStep] at h
    have hn : 2 * ‖overlapStep i‖ ^ 2 = 2 := h.trans (by fin_cases i <;> norm_num)
    nlinarith [norm_nonneg (overlapStep i)]

/-- The primitive basis with the origin forms a unit tetrahedron. -/
theorem overlapBasis_dist (i j : Fin 3) (h : i ≠ j) :
    dist (overlapBasis i) (overlapBasis j) = 1 := by
  let a (i : Fin 3) : Fin 3 → ℤ := fun k => if k = i then 0 else 1
  have ht := twice_norm_sq_grid (a i - a j)
  rw [← meshPoint, meshPoint_sub, ← dist_eq_norm] at ht
  have ht' : 2 * dist (meshPoint (a i)) (meshPoint (a j)) ^ 2 = 2 :=
    ht.trans (by fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [a])
  simp only [overlapBasis, coe_basisOfTopLeSpanOfCardEqFinrank]
  change dist (meshPoint (a i)) (meshPoint (a j)) = 1
  nlinarith [dist_nonneg (x := meshPoint (a i)) (y := meshPoint (a j))]

/-- Half the coordinate sum is integral precisely on the even grid. -/
theorem overlapIntegral {x : Point} (hx : x ∈ lattice) :
    ∃ a : Fin 3 → ℤ, ∑ i, a i • overlapBasis i = x := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [Fin.sum_univ_three] at hz
  obtain ⟨k, hk⟩ := hz
  refine ⟨fun i => k - z i, ?_⟩
  have he : (z 0 : ℝ) + z 1 + z 2 = (k : ℝ) + k := by exact_mod_cast hk
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Fin.sum_univ_three, overlapBasis, overlapStep, meshPoint,
    grid, ← Int.cast_smul_eq_zsmul ℝ] <;> linear_combination -(Real.sqrt 2)⁻¹ * he

private theorem overlapZsmul {x : Point} (hx : x ∈ lattice) (n : ℤ) : n • x ∈ lattice := by
  obtain ⟨z, hz, rfl⟩ := hx
  refine ⟨fun i => n * z i, ?_, ?_⟩
  · rw [← Finset.mul_sum]
    exact Even.mul_left hz n
  · apply PiLp.ext
    intro i
    simp [grid, ← Int.cast_smul_eq_zsmul ℝ]
    ring

private theorem overlapMaps (R : OrthogonalMap) (h : ∀ i, R (overlapBasis i) ∈ lattice)
    {x : Point} (hx : x ∈ lattice) : R x ∈ lattice := by
  obtain ⟨a, rfl⟩ := overlapIntegral hx
  simp only [Fin.sum_univ_three, map_add, map_zsmul]
  exact add_mem_lattice (add_mem_lattice (overlapZsmul (h 0) _) (overlapZsmul (h 1) _))
    (overlapZsmul (h 2) _)

/-- Images of the primitive basis in the lattice force a full lattice symmetry. -/
theorem overlapSymmetry (R : OrthogonalMap) (h : ∀ i, R (overlapBasis i) ∈ lattice) :
    R '' lattice = lattice := by
  let S := {x ∈ lattice | ‖x‖ = 1}
  have hm : Set.MapsTo R S S := fun x hx =>
    ⟨overlapMaps R h hx.1, (R.norm_map x).trans hx.2⟩
  have hb := ((shell_finite 1).injOn_iff_bijOn_of_mapsTo hm).mp R.injective.injOn
  have hs (i : Fin 3) : R.symm (overlapBasis i) ∈ lattice := by
    obtain ⟨x, hx, he⟩ := hb.surjOn (overlapBasis_unit i)
    rw [← he, R.symm_apply_apply]
    exact hx.1
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ => overlapMaps R h) ?_
  exact fun x hx => ⟨R.symm x, overlapMaps R.symm hs hx, R.apply_symm_apply x⟩

theorem overlapGram (v : Fin 3 → Point)
    (h : ∀ i j, inner ℝ (v i) (v j) = inner ℝ (overlapBasis i) (overlapBasis j)) :
    ∃ R : OrthogonalMap, ∀ i, R (overlapBasis i) = v i := by
  let A := overlapBasis.constr ℝ v
  have hinner (x y : Point) : inner ℝ (A x) (A y) = inner ℝ x y := by
    rw [← overlapBasis.sum_repr x, ← overlapBasis.sum_repr y]
    simp only [A, map_sum, map_smul, Module.Basis.constr_basis, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, h]
  exact ⟨(A.isometryOfInner hinner).toLinearIsometryEquiv rfl, overlapBasis.constr_basis ℝ v⟩

/-- Two approximations to the same physical distance. Bounding only the first
reference distance suffices since the error also controls the second. -/
private theorem overlapDistance {z y t v : Point} {r δ : ℝ}
    (hzy : z - y ∈ lattice) (htv : t - v ∈ lattice)
    (hd : dist z y ≤ 4) (hδ : δ ≤ 1 / 100)
    (h : |r - dist z y| ≤ δ * dist z y) (g : |r - dist t v| ≤ δ * dist t v) :
    dist z y = dist t v := by
  have h₁ := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right hδ dist_nonneg))
  have h₂ := abs_le.mp (g.trans (mul_le_mul_of_nonneg_right hδ dist_nonneg))
  have hu : dist z y + dist t v ≤ 9 := by linarith
  have hl : 0 ≤ dist z y + dist t v := add_nonneg dist_nonneg dist_nonneg
  have hp : dist z y - dist t v ≤ 9 / 100 := by linarith
  have hq : dist t v - dist z y ≤ 9 / 100 := by linarith
  obtain ⟨n, hn⟩ := norm_sq_nat _ hzy
  obtain ⟨m, hm⟩ := norm_sq_nat _ htv
  rw [← dist_eq_norm] at hn hm
  have hnm : n < m + 1 := by
    have hh := mul_le_mul hp hu hl (by norm_num)
    exact_mod_cast (show (n : ℝ) < m + 1 by linarith)
  have hmn : m < n + 1 := by
    have hh := mul_le_mul hq hu hl (by norm_num)
    exact_mod_cast (show (m : ℝ) < n + 1 by linarith)
  have he : n = m := by omega
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hn.trans (he ▸ hm.symm))

/-- Equal physical labels with nearby sources in the two lattice patches. -/
private def overlapExact (T U : ℝ) (u w : Point → Point) : Prop :=
  ∀ z ∈ latticePatch T, ∀ y ∈ latticePatch T, dist z y ≤ 4 →
    ∀ t ∈ latticePatch U, ∀ v ∈ latticePatch U, u z = w t → u y = w v →
      dist z y = dist t v

/-- The pair of labels represents one site, within distance two of the first centre. -/
private def overlapPair (T U : ℝ) (u w : Point → Point) (p z t : Point) : Prop :=
  z ∈ latticePatch T ∧ t ∈ latticePatch U ∧ dist z p ≤ 2 ∧ u z = w t

private theorem overlapInner {T U : ℝ} {u w : Point → Point} {p q z y t v : Point}
    (he : overlapExact T U u w) (hp : p ∈ latticePatch T) (hq : q ∈ latticePatch U)
    (hc : u p = w q) (hz : overlapPair T U u w p z t) (hy : overlapPair T U u w p y v) :
    inner ℝ (t - q) (v - q) = inner ℝ (z - p) (y - p) := by
  obtain ⟨hz, ht, hzp, hzt⟩ := hz
  obtain ⟨hy, hv, hyp, hyv⟩ := hy
  have hzy : dist z y ≤ 4 := by linarith [dist_triangle_right z y p]
  have h₁ := he _ hz _ hp (by linarith) _ ht _ hq hzt hc
  have h₂ := he _ hy _ hp (by linarith) _ hv _ hq hyv hc
  have h₃ := he _ hz _ hy hzy _ ht _ hv hzt hyv
  simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    sub_sub_sub_cancel_right, ← dist_eq_norm, h₁, h₂, h₃]

private theorem overlapNeighbor {p : Point} (hp : p ∈ lattice) (i : Fin 3) :
    p + overlapBasis i ∈ star lattice p := by
  obtain ⟨hb, hn⟩ := overlapBasis_unit i
  exact ⟨add_mem_lattice hp hb, by rw [dist_eq_norm, add_sub_cancel_left, hn]⟩

/-- The matching of just three neighbours determines every matched label within
distance two. Its inverse preserves the lattice by finiteness of the unit shell. -/
private theorem overlapRigid {T U : ℝ} {u w : Point → Point} {p q : Point}
    (he : overlapExact T U u w) (hp : p ∈ latticePatch T) (hq : q ∈ latticePatch U)
    (hc : u p = w q)
    (h : ∀ i, ∃ t, overlapPair T U u w p (p + overlapBasis i) t) :
    ∃ R : OrthogonalMap, R '' lattice = lattice ∧
      ∀ z t, overlapPair T U u w p z t → t = q + R (z - p) := by
  choose y hy using h
  have hg (i j : Fin 3) :
      inner ℝ (y i - q) (y j - q) = inner ℝ (overlapBasis i) (overlapBasis j) := by
    simpa only [add_sub_cancel_left] using overlapInner he hp hq hc (hy i) (hy j)
  obtain ⟨R, hR⟩ := overlapGram (fun i => y i - q) hg
  refine ⟨R, overlapSymmetry R (fun i => ?_), fun z t hzt => ?_⟩
  · rw [hR]
    exact sub_mem_lattice (hy i).2.1.1 hq.1
  · rw [← sub_eq_iff_eq_add', ← R.symm_apply_eq]
    refine InnerProductSpace.ext_inner_left_basis overlapBasis fun i => ?_
    rw [← R.inner_map_eq_flip, hR]
    simpa only [add_sub_cancel_left] using overlapInner he hp hq hc (hy i) hzt

private theorem overlapUnique {T U : ℝ} {u w : Point → Point} {p q : Point}
    (hp : innerSite T p) (hq : innerSite U q) {R S : OrthogonalMap}
    (h : ∀ z t, overlapPair T U u w p z t → t = q + R (z - p))
    (hS : matchesStars u w p q S) : S = R := by
  have he (i : Fin 3) : S (overlapBasis i) = R (overlapBasis i) := by
    have hz := overlapNeighbor hp.1.1 i
    have ht : q + S (overlapBasis i) ∈ star lattice q := by
      obtain ⟨hb, hn⟩ := overlapBasis_unit i
      have hs : S (overlapBasis i) ∈ lattice := hS.1 ▸ Set.mem_image_of_mem S hb
      exact ⟨add_mem_lattice hq.1.1 hs, by rw [dist_eq_norm, add_sub_cancel_left, S.norm_map, hn]⟩
    have hm := hS.2 _ hz
    rw [add_sub_cancel_left] at hm
    have hd : dist (p + overlapBasis i) p ≤ 2 := hz.2.trans_le (by norm_num)
    simpa only [add_sub_cancel_left, add_right_inj] using h _ _ ⟨hp.2 hz, hq.2 ht, hd, hm⟩
  refine LinearIsometryEquiv.ext fun x => ?_
  rw [← overlapBasis.sum_repr x]
  simp only [map_sum, map_smul, he]

/-- P22. The star transition is unique and persists across a common interior edge. -/
theorem overlapProof : overlapClaim := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro α T U C _ _ hδ X x y u w hu hw p q hp hq hc
  have he : overlapExact T U u w := by
    intro z hz a ha hd t ht b hb hzt hab
    have hh := hu.2.2.2.2.1 _ hz.2 _ ha.2
    rw [hzt, hab] at hh
    exact overlapDistance (sub_mem_lattice hz.1 ha.1) (sub_mem_lattice ht.1 hb.1)
      hd hδ.le hh (hw.2.2.2.2.1 _ ht.2 _ hb.2)
  have lift (a b : Point) (ha : innerSite T a) (hb : innerSite U b) (hab : u a = w b)
      (z : Point) (hz : z ∈ star lattice a) (hd : dist z p ≤ 2) :
      ∃ t, overlapPair T U u w p z t := by
    have hm := (hu.2.2.2.2.2.1 _ ha).mapsTo hz
    rw [hab] at hm
    obtain ⟨t, ht, heq⟩ := (hw.2.2.2.2.2.1 _ hb).surjOn hm
    exact ⟨t, ha.2 hz, hb.2 ht, hd, heq.symm⟩
  have pair (z : Point) (hz : z ∈ star lattice p) :=
    lift p q hp hq hc z hz (hz.2.trans_le (by norm_num))
  obtain ⟨R, hR, hr⟩ := overlapRigid he hp.1 hq.1 hc (fun i => pair _ (overlapNeighbor hp.1.1 i))
  have hmatch : matchesStars u w p q R := by
    refine ⟨hR, fun z hz => ?_⟩
    obtain ⟨t, ht⟩ := pair _ hz
    rw [← hr z t ht]
    exact ht.2.2.2
  refine ⟨⟨R, hmatch, fun _ => overlapUnique hp hq hr⟩, ?_⟩
  intro S hS
  obtain rfl := overlapUnique hp hq hr hS
  intro s hs hsT hsU
  refine ⟨hR, fun z hz => ?_⟩
  have hd : dist z p ≤ 2 := by linarith [dist_triangle z s p, hz.2, hs.2]
  obtain ⟨t, ht⟩ := lift _ _ hsT hsU (hmatch.2 _ hs) _ hz hd
  rw [add_assoc, ← map_add, show s - p + (z - s) = z - p by abel, ← hr z t ht]
  exact ht.2.2.2

end Fcc
