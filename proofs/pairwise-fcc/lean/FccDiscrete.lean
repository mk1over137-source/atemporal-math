module

public import FccEstimates
import FccAnalytic
import FccExposure
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow

/-!
P38. Dave Goel's v3 files Crystal/Proofs/Exposed.lean and Projection.lean
combine coordinate exits with a three-projection inequality. Here a frontier
argument and a fibre count for arbitrary injective labels give the bound.
-/

public section

namespace Fcc

/-- Ordered pairs sharing their first two coordinates inject into a pair of projections. -/
private theorem fibre_pairs {ι : Type*} (X : Finset ι) (a b c : ι → ℤ)
    (hi : ∀ x ∈ X, ∀ y ∈ X, a x = a y → b x = b y → c x = c y → x = y) :
    (∑ u ∈ X.image (fun x => (a x, b x)), (X.filter fun x => (a x, b x) = u).card ^ 2) ≤
      (X.image fun x => (a x, c x)).card * (X.image fun x => (b x, c x)).card := by
  let S := fun u => X.filter fun x => (a x, b x) = u
  let P := (X.image fun x => (a x, b x)).sigma fun u => S u ×ˢ S u
  have hc : P.card = ∑ u ∈ X.image (fun x => (a x, b x)), (S u).card ^ 2 := by
    simp only [P, Finset.card_sigma, Finset.card_product, sq]
  rw [← hc, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => ((a p.2.1, c p.2.1), (b p.2.2, c p.2.2))) ?_ ?_
  · intro p hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp hp).2
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mp hy).1⟩
  · rintro ⟨u, x, y⟩ hp ⟨v, z, w⟩ hq he
    simp only [P, S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter]
      at hp hq
    obtain ⟨_, ⟨hx, rfl⟩, hy, hxy⟩ := hp
    obtain ⟨_, ⟨hz, rfl⟩, hw, hzw⟩ := hq
    simp only [Prod.mk.injEq] at hxy hzw he
    have hxz := hi x hx z hz he.1.1 (hxy.2.symm.trans (he.2.1.trans hzw.2)) he.1.2
    have hyw := hi y hy w hw (hxy.1.trans (he.1.1.trans hzw.1.symm)) he.2.1 he.2.2
    rw [hxz, hyw]

/-- Three-dimensional Loomis–Whitney for finitely many objects with injective labels.
Compare OAI.CPTSeparation.Projection.card_sq_le_projections for finite product spaces. -/
private theorem three_projections {ι : Type*} (X : Finset ι) (a b c : ι → ℤ)
    (hi : ∀ x ∈ X, ∀ y ∈ X, a x = a y → b x = b y → c x = c y → x = y) :
    X.card ^ 2 ≤ (X.image fun x => (a x, b x)).card *
      ((X.image fun x => (a x, c x)).card * (X.image fun x => (b x, c x)).card) := by
  have h := sq_sum_le_card_mul_sum_sq (s := X.image fun x => (a x, b x))
    (f := fun u => (X.filter fun x => (a x, b x) = u).card)
  rw [← Finset.card_eq_sum_card_image (fun x => (a x, b x)), Nat.cast_id] at h
  exact h.trans (Nat.mul_le_mul_left _ (fibre_pairs X a b c hi))

/-- The line through a site in the kth coordinate direction reaches the frontier. -/
private theorem axis_exit {K : Set Point} (k : Fin 3) (hb : BddAbove ((fun y => y k) '' K))
    {x : Point} (hx : x ∈ K) :
    ∃ y ∈ frontier K, ∀ i, i ≠ k → y i = x i := by
  let f := fun t : ℝ => x + t • EuclideanSpace.single k (1 : ℝ)
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have h₀ : (f ⁻¹' K).Nonempty := ⟨0, by simpa [f] using hx⟩
  obtain ⟨b, hb⟩ := hb
  have hne : f ⁻¹' K ≠ Set.univ := by
    intro he
    have h : f (b + 1 - x k) ∈ K := Set.mem_preimage.mp (he.symm ▸ Set.mem_univ _)
    have hle : f (b + 1 - x k) k ≤ b := hb (Set.mem_image_of_mem _ h)
    simp only [f, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_eq_same,
      smul_eq_mul, mul_one] at hle
    linarith
  obtain ⟨t, ht⟩ := nonempty_frontier_iff.mpr ⟨h₀, hne⟩
  refine ⟨f t, hf.frontier_preimage_subset K ht, ?_⟩
  intro i hi
  simp [f, EuclideanSpace.single, hi]

/-- Index of a half-open interval of width one half along axis i. -/
private noncomputable def bin (i : Fin 3) (x : Point) : ℤ := ⌊2 * x i⌋

/-- The cube diameter is strictly below 9/10. -/
private theorem same_cube {x y : Point} (h : ∀ i, bin i x = bin i y) :
    dist x y < 9 / 10 := by
  have hcoord (i : Fin 3) : dist (x i) (y i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    refine pow_le_pow_left₀ dist_nonneg ?_ _
    rw [Real.dist_eq, abs_le]
    have he : ⌊2 * x i⌋ = ⌊2 * y i⌋ := h i
    have hl := Int.floor_le (2 * x i)
    have hu := Int.lt_floor_add_one (2 * x i)
    rw [he] at hl hu
    constructor <;> linarith [Int.floor_le (2 * y i), Int.lt_floor_add_one (2 * y i)]
  have hsq := Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => hcoord i)
  rw [← EuclideanSpace.dist_sq_eq, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsq
  norm_num at hsq
  nlinarith

/-- Each interval of projected coordinates within distance one spans at most five bins. -/
private theorem near_bin {x y : Point} (i : Fin 3) (h : dist (x i) (y i) ≤ 1) :
    bin i x ∈ Finset.Icc (bin i y - 2) (bin i y + 2) := by
  rw [Real.dist_eq, abs_le] at h
  unfold bin
  rw [Finset.mem_Icc, ← Int.floor_sub_ofNat, ← Int.floor_add_ofNat]
  exact ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩

/-- Project a covering of the frontier onto any two coordinate axes. -/
private theorem projection_count {X D : Finset Point}
    (h : ∀ y ∈ frontier (ballUnion X), ∃ z ∈ D, dist z y ≤ 1) (i j : Fin 3) :
    (X.image fun x => (bin i x, bin j x)).card ≤ 25 * D.card := by
  let I := fun (r : Fin 3) (z : Point) => Finset.Icc (bin r z - 2) (bin r z + 2)
  let B := fun z => I i z ×ˢ I j z
  have hI (r z) : (I r z).card = 5 := by
    unfold I
    rw [Int.card_Icc]
    omega
  have hs : (X.image fun x => (bin i x, bin j x)) ⊆ D.biUnion B := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    have hx' : x ∈ ballUnion X :=
      Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨k, hik, hjk⟩ := (show ∀ a b : Fin 3, ∃ r, a ≠ r ∧ b ≠ r by decide) i j
    have hb := (isCompact_ballUnion X).bddAbove_image
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).continuousOn
    obtain ⟨y, hy, hxy⟩ := axis_exit k hb hx'
    obtain ⟨z, hz, hzy⟩ := h y hy
    have hm (r : Fin 3) (hr : r ≠ k) : bin r x ∈ I r z := by
      apply near_bin
      rw [← hxy r hr, dist_comm]
      exact (PiLp.dist_apply_le z y r).trans hzy
    exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_product.mpr ⟨hm i hik, hm j hjk⟩⟩
  refine ((Finset.card_le_card hs).trans Finset.card_biUnion_le).trans_eq ?_
  simp only [B, Finset.card_product, hI, Finset.sum_const, smul_eq_mul]
  ring

/-- A unit-ball covering of the frontier requires at least N^(2/3)/25 balls. -/
private theorem discrete_surface {X D : Finset Point} (hs : spaced X)
    (h : ∀ y ∈ frontier (ballUnion X), ∃ z ∈ D, dist z y ≤ 1) :
    (X.card : ℝ) ^ ((2 : ℝ) / 3) ≤ 25 * D.card := by
  have hi (x) (hx : x ∈ X) (y) (hy : y ∈ X) (h₀ : bin 0 x = bin 0 y)
      (h₁ : bin 1 x = bin 1 y) (h₂ : bin 2 x = bin 2 y) : x = y := by
    by_contra hne
    refine (hs x hx y hy hne).not_gt (same_cube ?_)
    intro i
    fin_cases i <;> assumption
  have hcard : X.card ^ 2 ≤ (25 * D.card) ^ 3 := by
    refine (three_projections X (bin 0) (bin 1) (bin 2) hi).trans ?_
    rw [pow_succ', sq]
    exact Nat.mul_le_mul (projection_count h 0 1)
      (Nat.mul_le_mul (projection_count h 0 2) (projection_count h 1 2))
  have hreal : (X.card : ℝ) ^ 2 ≤ (25 * (D.card : ℝ)) ^ 3 := by exact_mod_cast hcard
  have hpow := Real.rpow_le_rpow (by positivity) hreal (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast_mul (by positivity)] at hpow
  norm_num at hpow
  exact hpow

/-- Both extra terms on the coercive side are nonnegative for any configuration. -/
private theorem missing_le_cost (α L : ℝ) (X : Finset Point) :
    missing α X ≤ missing α X + Real.sqrt α * hexCount α L X + strain α X := by
  have hhex : 0 ≤ hexCount α L X := by
    refine Finset.sum_nonneg fun x _ => ?_
    simp only [hexType]
    split <;> norm_num
  have hstrain : 0 ≤ strain α X := by unfold strain; positivity
  exact (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg α) hhex)).trans
    (le_add_of_nonneg_right hstrain)

/-- Restoring removed sites increases the target by at most the deletion penalty.
This is the power comparison of FccLower with a variable coefficient. -/
private theorem restore_sites {m n : ℕ} (hm : m ≤ n) {t α : ℝ}
    (ht : 0 ≤ t) (hcost : t ≤ (2 * α)⁻¹) :
    t * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ t * (m : ℝ) ^ ((2 : ℝ) / 3) +
      ((n : ℝ) - m) / (2 * α) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.cast_add, add_sub_cancel_left, div_eq_mul_inv (r : ℝ)]
  have hr : (r : ℝ) ^ ((2 : ℝ) / 3) ≤ r := by
    cases r with
    | zero => simp [Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)]
    | succ k => exact Real.rpow_le_self_of_one_le (by norm_cast; omega) (by norm_num)
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num))
    ht).trans ?_
  rw [mul_add, mul_comm t ((r : ℝ) ^ ((2 : ℝ) / 3))]
  exact add_le_add_right (mul_le_mul hr hcost ht (by positivity)) _

/-- P38. Coercivity and the degree estimate give the N^(2/3) energy bound by projections. -/
theorem lowerOfDegree (hd : degreeClaim) (hc : coerciveClaim) : lowerClaim := by
  intro κ hk
  obtain ⟨a, _, ha, _, hp⟩ := pruningProof κ hk
  obtain ⟨e, he, hexp⟩ := exposureOfDegree hd
  obtain ⟨b, hb, hdeg⟩ := hd
  obtain ⟨L, _, hL⟩ := hc
  obtain ⟨d, c, hd, hpos, hco⟩ := hL κ hk
  let t := min 1 (c / 25)
  have ht : 0 < t := lt_min one_pos (by positivity)
  refine ⟨min a (min (min e b) d), t, lt_min ha (lt_min (lt_min he hb) hd), ht, ?_⟩
  intro α hα hsmall V hV X hne
  obtain ⟨h, hten⟩ := lt_min_iff.mp hsmall
  obtain ⟨haα, hbd⟩ := lt_min_iff.mp h
  obtain ⟨heb, hdα⟩ := lt_min_iff.mp hbd
  obtain ⟨heα, hbα⟩ := lt_min_iff.mp heb
  obtain ⟨Y, hYX, hY, hs, hdel⟩ := ((hp α hα (lt_min haα hten) V hV).2 X hne).2
  have hcost : t ≤ (2 * α)⁻¹ :=
    (min_le_left _ _).trans ((one_le_inv₀ (by positivity)).mpr (by linarith))
  refine (restore_sites (Finset.card_le_card hYX) ht.le hcost).trans
    ((add_le_add_left ?_ _).trans hdel)
  have hspace : spaced Y := fun x hx y hy hxy => by linarith [hs x hx y hy hxy]
  have hcover (y) (hy : y ∈ frontier (ballUnion Y)) :
      ∃ z ∈ deficient α Y, dist z y ≤ 1 := by
    obtain ⟨⟨z, hz, hzy⟩, hf⟩ := (hexp α hα (lt_min heα hten) Y hY hs).1 y hy
    exact ⟨z, (hf z hz).2 hzy, hzy.le⟩
  have hmiss : (Y.card : ℝ) ^ ((2 : ℝ) / 3) / 25 ≤ missing α Y := by
    have hm := (hdeg α hα (lt_min hbα hten) Y hs).2
    exact le_trans (by linarith [discrete_surface hspace hcover]) hm
  refine le_trans ?_ (hco α hα (lt_min hdα hten) V hV Y hY hs)
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hmiss.trans (missing_le_cost α L Y)) hpos.le

end Fcc
