module

public import FccInterfaces
public import FccGrid
public import FccAnalytic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Normed.Group.Tannery

/-!
P41. Translate each target back to the infinite crystal and count which source cells retain it.
The retained fraction tends to one for each fixed target. Absolute summability allows the limit
to pass through the sum without any uniformity in the shape of the period basis.
-/

public section

open Filter
open scoped Topology

namespace Fcc

/-- Addition of integer period coordinates in Euclidean space. -/
theorem grid_add (a b : Fin 3 → ℤ) : grid (a + b) = grid a + grid b :=
  PiLp.ext fun i => by simp [grid]

/-- Subtraction of integer period coordinates in Euclidean space. -/
theorem grid_sub (a b : Fin 3 → ℤ) : grid (a - b) = grid a - grid b :=
  PiLp.ext fun i => by simp [grid]

/-- Integer cell indices in the half-open period box. -/
@[expose]
def periodIndexBox (n : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico 0 (n : ℤ)

/-- The number of integer cell indices, including scale zero. -/
theorem periodIndexBox_card (n : ℕ) : (periodIndexBox n).card = n ^ 3 := by
  rw [periodIndexBox, Fintype.card_piFinset_const, Int.card_Ico]
  simp

/-- Reindex the specified motif fill by pairs of a representative and integer cell. -/
theorem cellCut_image (A : BasisMap) (B : Finset Point) (n : ℕ) :
    cellCut A B n = (B ×ˢ periodIndexBox n).image fun p => p.1 + A (grid p.2) := by
  ext x
  rw [cellCut, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    refine ⟨(y, fun j => ((i j).val : ℤ)), Finset.mem_product.mpr ⟨hy, ?_⟩, rfl⟩
    change (fun j => ((i j).val : ℤ)) ∈ periodIndexBox n
    exact Fintype.mem_piFinset.mpr fun j =>
      Finset.mem_Ico.mpr ⟨by positivity, by exact_mod_cast (i j).isLt⟩
  · rintro ⟨⟨y, a⟩, h, rfl⟩
    obtain ⟨hy, ha⟩ := Finset.mem_product.mp h
    change a ∈ periodIndexBox n at ha
    have ht (k) := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp ha k)
    let i : Fin 3 → Fin n := fun k => ⟨(a k).toNat, by have := ht k; omega⟩
    refine ⟨y, hy, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩⟩
    have he : (fun k => ((i k).val : ℤ)) = a :=
      funext fun k => Int.toNat_of_nonneg (ht k).1
    rw [he]

/-- Distinct motif representatives modulo the lattice give unique cell coordinates. -/
theorem cellCut_injOn {A : BasisMap} {B : Finset Point}
    (hB : ∀ x ∈ B, ∀ y ∈ B, ∀ z : Fin 3 → ℤ, x - y = A (grid z) → x = y) (n : ℕ) :
    Set.InjOn (fun p : Point × (Fin 3 → ℤ) => p.1 + A (grid p.2)) ↑(B ×ˢ periodIndexBox n) := by
  rintro ⟨x, u⟩ hx ⟨y, v⟩ hy h
  change x + A (grid u) = y + A (grid v) at h
  have he := hB x (Finset.mem_product.mp hx).1 y (Finset.mem_product.mp hy).1 (v - u) (by
    rw [grid_sub, map_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _)))
  subst y
  have hu := A.injective (add_left_cancel h)
  exact Prod.ext rfl (meshPoint_injective (by rw [meshPoint, hu, meshPoint]))

/-- Every site in a period box lies in the infinite crystal. -/
theorem cellCut_subset (A : BasisMap) (B : Finset Point) (n : ℕ) :
    (cellCut A B n : Set Point) ⊆ crystal A B := by
  rw [cellCut_image]
  intro y hy
  obtain ⟨⟨x, z⟩, hx, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨x, (Finset.mem_product.mp hx).1, z, rfl⟩

/-- Shifting a site backwards by an integer period preserves the crystal. -/
theorem crystal_sub_period {A : BasisMap} {B : Finset Point} {y : Point}
    (hy : y ∈ crystal A B) (z : Fin 3 → ℤ) : y - A (grid z) ∈ crystal A B := by
  obtain ⟨x, hx, a, rfl⟩ := hy
  exact ⟨x, hx, a - z, by rw [grid_sub, map_sub, add_sub_assoc]⟩

private theorem shiftedSummable (b : Module.Basis (Fin 3) ℝ Point)
    {V : ℝ → ℝ} (hV : ∀ r : ℝ, Real.sqrt (7 / 2) ≤ r → |V r| ≤ (r ^ 8)⁻¹)
    (x y : Point) :
    Summable (fun z : Submodule.span ℤ (Set.range b) => V (dist x (y + z.val))) := by
  let L := Submodule.span ℤ (Set.range b)
  have hr : Module.finrank ℤ L < 8 := by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
    decide
  have hs := ZLattice.summable_norm_sub_inv_pow L 8 hr (x - y)
  apply Summable.of_norm_bounded_eventually hs
  rw [eventually_cofinite]
  have hf := ZSpan.setFinite_inter b
    (Metric.isBounded_closedBall (x := x - y) (r := Real.sqrt (7 / 2)))
  apply (hf.preimage_embedding (Function.Embedding.subtype (fun z => z ∈ L))).subset
  intro z hz
  refine ⟨Metric.mem_closedBall.mpr ?_, z.property⟩
  by_contra! h
  apply hz
  have hd : dist x (y + z.val) = ‖z.val - (x - y)‖ := by
    rw [dist_comm, dist_eq_norm, show y + z.val - x = z.val - (x - y) by abel]
  rw [Real.norm_eq_abs, hd, inv_pow]
  rw [dist_eq_norm] at h
  exact hV _ h.le

/-- Any root has summable outgoing interactions on a finite union of translates. -/
theorem outgoingSummable (A : BasisMap) (B : Finset Point) {V : ℝ → ℝ}
    (hV : ∀ r : ℝ, Real.sqrt (7 / 2) ≤ r → |V r| ≤ (r ^ 8)⁻¹) (x : Point) :
    Summable (outgoing V (crystal A B) x) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map A
  let L := Submodule.span ℤ (Set.range b)
  have hm (z : Fin 3 → ℤ) : A (grid z) ∈ L := by
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    exact ⟨z i, by simp [b, Module.Basis.map_repr, grid]⟩
  have he (y : crystal A B) : ∃ p : B × L, y.val = p.1.val + p.2.val := by
    obtain ⟨a, ha, z, hz⟩ := y.property
    exact ⟨(⟨a, ha⟩, ⟨A (grid z), hm z⟩), hz⟩
  choose e he' using he
  have hi : Function.Injective e := by
    intro y z hy
    exact Subtype.ext ((he' y).trans (hy ▸ (he' z).symm))
  have hs : Summable (fun p : B × L => |V (dist x (p.1.val + p.2.val))|) := by
    apply (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
    exact ⟨fun a => (shiftedSummable b hV x a.val).abs, .of_finite⟩
  refine Summable.of_norm_bounded (hs.comp_injective hi) fun y => ?_
  rw [Function.comp_apply, ← he' y, Real.norm_eq_abs, outgoing]
  split
  · simp
  · exact le_rfl

/-- Cell indices that keep a margin of m from either end in every coordinate. -/
@[expose]
def periodInterior (m n : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (m : ℤ) ((n : ℤ) - m)

/-- The interior count allows even an empty middle box. -/
theorem periodInterior_card (m n : ℕ) :
    (periodInterior m n).card = (n - 2 * m) ^ 3 := by
  rw [periodInterior, Fintype.card_piFinset_const, Int.card_Ico]
  congr 1
  omega

/-- Fixed index shifts at most the margin retain the corresponding site. -/
theorem periodInterior_shift {m n : ℕ} {z u : Fin 3 → ℤ}
    (hz : z ∈ periodInterior m n) (hu : ∀ i, (u i).natAbs ≤ m) :
    u + z ∈ periodIndexBox n := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz i)
  have h := hu i
  rw [Finset.mem_Ico, Pi.add_apply]
  omega

/-- The fraction of interior cells tends to one at fixed margin. -/
theorem tendsto_interior_fraction (m : ℕ) :
    Tendsto (fun n => ((periodInterior m n).card : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 - 2 * (m : ℝ) / n) ^ 3) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (tendsto_const_div_atTop_nhds_zero_nat (2 * (m : ℝ)))).pow 3
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 * m), eventually_gt_atTop 0] with n hn hn'
  rw [periodInterior_card, Nat.cast_pow, Nat.cast_sub hn, Nat.cast_mul, Nat.cast_ofNat]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [← div_pow, sub_div, div_self hn0]

/-- Fraction of root cells retaining a fixed target after the same translation. -/
@[expose]
noncomputable def periodFraction (A : BasisMap) (B : Finset Point) (n : ℕ)
    (y : Point) : ℝ :=
  (((periodIndexBox n).filter fun z => y + A (grid z) ∈ cellCut A B n).card : ℝ) / (n : ℝ) ^ 3

private theorem periodFraction_le_one (A : BasisMap) (B : Finset Point) (n : ℕ) (y : Point) :
    periodFraction A B n y ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  have h := Finset.card_filter_le (periodIndexBox n) (fun z => y + A (grid z) ∈ cellCut A B n)
  rw [periodIndexBox_card] at h
  exact_mod_cast h

/-- Each site of the infinite crystal remains available from a fraction tending to one. -/
theorem tendsto_periodFraction (A : BasisMap) (B : Finset Point) (y : crystal A B) :
    Tendsto (fun n => periodFraction A B n y.val) atTop (𝓝 1) := by
  obtain ⟨x, hx, u, hy⟩ := y.property
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i => (u i).natAbs)
    Finset.univ_nonempty
  let m := (u i).natAbs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_interior_fraction m)
    tendsto_const_nhds ?_ (fun n => periodFraction_le_one A B n _)
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · simpa using periodInterior_shift (u := 0) hz (by simp)
  · rw [hy, add_assoc, ← map_add, ← grid_add, cellCut_image]
    exact Finset.mem_image.mpr ⟨(x, u + z), Finset.mem_product.mpr
      ⟨hx, periodInterior_shift hz (fun j => hi j (Finset.mem_univ _))⟩, rfl⟩

/-- The zero diagonal makes the ordered pair sum compatible with outgoing interactions. -/
private noncomputable def cutPair (V : ℝ → ℝ) (x y : Point) :=
  if y = x then 0 else V (dist x y)

private theorem cutPair_sum (V : ℝ → ℝ) (X : Finset Point) :
    energy V X = (∑ x ∈ X, ∑ y ∈ X, cutPair V x y) / 2 := by
  have he : X.offDiag = (X ×ˢ X).filter (fun e => e.2 ≠ e.1) := by
    ext e
    simp [ne_comm, and_assoc]
  rw [energy, he, Finset.sum_filter, Finset.sum_product]
  simp only [cutPair, ne_eq, ite_not]

private theorem shiftedRow {A : BasisMap} {B X : Finset Point}
    (hX : (X : Set Point) ⊆ crystal A B) (V : ℝ → ℝ) (x : Point) (z : Fin 3 → ℤ) :
    HasSum (fun y : crystal A B =>
      if y.val + A (grid z) ∈ X then outgoing V (crystal A B) x y else 0)
      (∑ t ∈ X, cutPair V (x + A (grid z)) t) := by
  let d := A (grid z)
  let f := fun t : Point => fun y : crystal A B =>
    if y.val + d = t then outgoing V (crystal A B) x y else 0
  have ht (t : Point) (ht : t ∈ X) : HasSum (f t) (cutPair V (x + d) t) := by
    let y : crystal A B := ⟨t - d, crystal_sub_period (hX ht) z⟩
    have he : y.val + d = t := sub_add_cancel _ _
    have hs := hasSum_single (f := f t) y fun w hw =>
      ite_eq_right (fun h => hw (Subtype.ext (add_right_cancel (h.trans he.symm))))
    have he' : f t y = cutPair V (x + d) t := by
      rw [show f t y = cutPair V x y.val from ite_eq_left he]
      conv_rhs => rw [← he]
      simp [cutPair, dist_add_right]
    rwa [he'] at hs
  apply (hasSum_sum ht).congr_fun
  intro y
  exact (Finset.sum_ite_eq X (y.val + d) (fun _ => outgoing V (crystal A B) x y)).symm

private theorem averagedRow (A : BasisMap) (B : Finset Point) (V : ℝ → ℝ)
    (x : Point) (n : ℕ) :
    HasSum (fun y : crystal A B => periodFraction A B n y.val * outgoing V (crystal A B) x y)
      ((∑ z ∈ periodIndexBox n, ∑ t ∈ cellCut A B n, cutPair V (x + A (grid z)) t) /
        (n : ℝ) ^ 3) := by
  have h := hasSum_sum (s := periodIndexBox n)
    (fun z _ => shiftedRow (cellCut_subset A B n) V x z)
  apply (h.div_const ((n : ℝ) ^ 3)).congr_fun
  intro y
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, periodFraction, div_mul_eq_mul_div]

private theorem rowLimit (A : BasisMap) (B : Finset Point) (V : ℝ → ℝ) (x : Point)
    (hs : Summable (outgoing V (crystal A B) x)) :
    Tendsto (fun n => (∑ z ∈ periodIndexBox n,
      ∑ t ∈ cellCut A B n, cutPair V (x + A (grid z)) t) / (n : ℝ) ^ 3)
      atTop (𝓝 (∑' y, outgoing V (crystal A B) x y)) := by
  let f := fun n : ℕ => fun y : crystal A B =>
    periodFraction A B n y.val * outgoing V (crystal A B) x y
  have hlim (y : crystal A B) :
      Tendsto (fun n => f n y) atTop (𝓝 (outgoing V (crystal A B) x y)) := by
    simpa only [f, one_mul] using
      (tendsto_periodFraction A B y).mul_const (outgoing V (crystal A B) x y)
  have hbound (n : ℕ) (y : crystal A B) :
      ‖f n y‖ ≤ ‖outgoing V (crystal A B) x y‖ := by
    have h0 : 0 ≤ periodFraction A B n y.val := by unfold periodFraction; positivity
    unfold f
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) (periodFraction_le_one A B n y.val)
  have h := tendsto_tsum_of_dominated_convergence (f := f) hs.norm hlim
    (Eventually.of_forall hbound)
  exact h.congr fun n => (averagedRow A B V x n).tsum_eq

/-- No two choices of a motif site and a cell give the same site under the basis condition. -/
theorem cellCut_card {A : BasisMap} {B : Finset Point}
    (hB : ∀ x ∈ B, ∀ y ∈ B, ∀ z : Fin 3 → ℤ, x - y = A (grid z) → x = y) (n : ℕ) :
    (cellCut A B n).card = B.card * n ^ 3 := by
  rw [cellCut_image, Finset.card_image_of_injOn (cellCut_injOn hB n), Finset.card_product,
    periodIndexBox_card]

/-- For a fixed motif only summability of the individual outgoing rows is needed. -/
theorem cellCut_limit {A : BasisMap} {B : Finset Point}
    (hB : ∀ x ∈ B, ∀ y ∈ B, ∀ z : Fin 3 → ℤ, x - y = A (grid z) → x = y)
    {V : ℝ → ℝ} (hs : ∀ x ∈ B, Summable (outgoing V (crystal A B) x)) :
    Tendsto (fun n => energy V (cellCut A B n) / (cellCut A B n).card)
      atTop (𝓝 (periodEnergy V A B)) := by
  have h := tendsto_finsetSum B fun x hx => rowLimit A B V x (hs x hx)
  apply (h.div_const (2 * (B.card : ℝ))).congr
  intro n
  have he (f : Point → ℝ) :
      (∑ t ∈ cellCut A B n, f t) = ∑ x ∈ B, ∑ z ∈ periodIndexBox n, f (x + A (grid z)) := by
    rw [cellCut_image, Finset.sum_image (cellCut_injOn hB n), Finset.sum_product]
  rw [cutPair_sum, he, cellCut_card hB, Nat.cast_mul, Nat.cast_pow, ← Finset.sum_div]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- P41. Cardinality, absolute summability and energy limit for periodic cell cuts. -/
theorem cutProof : cutClaim := by
  intro κ α hk ha hten V hV A B hB
  obtain ⟨_, _, h⟩ := tailProof κ hk
  obtain ⟨_, hfar, _⟩ := h α ha hten V hV
  have hb (r : ℝ) (hr : Real.sqrt (7 / 2) ≤ r) : |V r| ≤ (r ^ 8)⁻¹ := by
    have hr0 := (Real.sqrt_nonneg _).trans hr
    have hi : 0 ≤ (r ^ 8)⁻¹ := by positivity
    linarith [(hfar r hr).2, mul_le_of_le_one_left hi (show α ≤ 1 by linarith)]
  have hs (x : Point) (_ : x ∈ B) := outgoingSummable A B hb x
  exact ⟨cellCut_card hB.2, hs, cellCut_limit hB.2 hs⟩

end Fcc
