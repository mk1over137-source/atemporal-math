module

public import FccCharts
import FccCellProof

/-! P12. Compactness on anchored, numbered cells after imposing the normal equations. -/

public section

open Metric

namespace Fcc

/-- A condition on the coordinates only, closed even when the opposite labels vary. -/
private def regular {ι : Type*} [Fintype ι] (x : ι → Point) : Prop :=
  (Fintype.card ι = 4 ∧ ∀ i j, i ≠ j → dist (x i) (x j) = 1) ∨
  (Fintype.card ι = 6 ∧ ∀ i, ∃ j, dist (x i) (x j) = Real.sqrt 2 ∧
    ∀ k, k ≠ i → k ≠ j → dist (x i) (x k) = 1)

private theorem regular_closed (ι : Type*) [Fintype ι] :
    IsClosed {x : ι → Point | regular x} := by
  simp only [regular, Set.ofPred_or, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_exists]
  refine IsClosed.union (isClosed_const.inter ?_) (isClosed_const.inter ?_)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  · refine isClosed_iInter fun i => isClosed_iUnion_of_finite fun j =>
      (isClosed_eq (by fun_prop) continuous_const).inter ?_
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const

private theorem regular_label {ι : Type*} [Fintype ι] {P : Finset Point}
    (hP : unitCell P) (e : ι ≃ P) (b : Point) : regular (fun i => (e i).val - b) := by
  have hc : Fintype.card ι = P.card := (Fintype.card_congr e).trans (Fintype.card_coe _)
  have hi {i j} (hne : i ≠ j) : (e i).val ≠ (e j).val :=
    fun h => hne (e.injective (Subtype.ext h))
  rcases hP with ⟨ht, hu⟩ | ⟨ho, hu⟩
  · refine Or.inl ⟨hc.trans ht, fun i j hij => ?_⟩
    rw [dist_sub_right]
    exact hu _ (e i).property _ (e j).property (hi hij)
  refine Or.inr ⟨hc.trans ho, fun i => ?_⟩
  obtain ⟨y, hy, hd, he⟩ := hu _ (e i).property
  obtain ⟨j, hj⟩ := e.surjective ⟨y, hy⟩
  refine ⟨j, by rw [dist_sub_right, hj]; exact hd, fun k hki hkj => ?_⟩
  rw [dist_sub_right]
  exact he _ (e k).property (hi hki) (by simpa only [hj] using hi hkj)

private theorem regular_dist {ι : Type*} [Fintype ι] {x : ι → Point} (hx : regular x)
    {i j : ι} (h : i ≠ j) : dist (x i) (x j) = 1 ∨ dist (x i) (x j) = Real.sqrt 2 := by
  rcases hx with ht | ho
  · exact Or.inl (ht.2 i j h)
  obtain ⟨k, hdist, hrest⟩ := ho.2 i
  by_cases hj : j = k
  · exact Or.inr (hj.symm ▸ hdist)
  exact Or.inl (hrest j h.symm hj)

private theorem regular_edge {ι : Type*} [Fintype ι] {x : ι → Point} (hx : regular x)
    (k : ι) : ∃ i, dist (x k) (x i) = 1 := by
  classical
  rcases hx with ht | ho
  · obtain ⟨i, hi⟩ := Fintype.exists_ne_of_one_lt_card (by rw [ht.1]; decide) k
    exact ⟨i, ht.2 _ _ hi.symm⟩
  obtain ⟨j, _, he⟩ := ho.2 k
  have hs : (Finset.univ.erase k).Nontrivial := by
    rw [← Finset.one_lt_card_iff_nontrivial, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ho.1]
    decide
  obtain ⟨i, hi, hij⟩ := hs.exists_ne j
  exact ⟨i, he i (Finset.mem_erase.mp hi).1 hij⟩

private theorem regular_inj {ι : Type*} [Fintype ι] {x : ι → Point} (hx : regular x) :
    Function.Injective x := by
  intro i j he
  by_contra hne
  have h := regular_dist hx hne
  rw [he, dist_self] at h
  have : 0 < Real.sqrt 2 := by positivity
  rcases h with h | h <;> linarith

private theorem regular_image {ι : Type*} [Fintype ι] {x : ι → Point} (hx : regular x) :
    unitCell (Finset.univ.image x) := by
  have hc := Finset.card_image_of_injective Finset.univ (regular_inj hx)
  rw [Finset.card_univ] at hc
  rcases hx with ht | ho
  · refine Or.inl ⟨hc.trans ht.1, ?_⟩
    intro a ha b hb hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact ht.2 i j (fun h => hne (congrArg x h))
  refine Or.inr ⟨hc.trans ho.1, ?_⟩
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hd, he⟩ := ho.2 i
  refine ⟨x j, Finset.mem_image_of_mem x (Finset.mem_univ _), hd, ?_⟩
  intro c h hc₁ hc₂
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
  exact he k (fun e => hc₁ (congrArg x e)) (fun e => hc₂ (congrArg x e))

/-- The pinned kernel intersects the space of stationary residuals only at zero. -/
private theorem normal_kernel {ι : Type*} [Fintype ι] {x w : ι → Point} {k : ι}
    (hx : regular x) (hw₀ : w k = 0)
    (hn : ∀ A : Point →ₗ[ℝ] Point, (∀ z, inner ℝ z (A z) = 0) →
      ∑ i, inner ℝ (w i) (A (x i - x k)) = 0)
    (he : ∀ i j, dist (x i) (x j) = 1 → inner ℝ (x j - x i) (w j - w i) = 0) :
    w = 0 := by
  let f := Function.extend x w (fun _ => 0)
  have hf (i) : f (x i) = w i := (regular_inj hx).extend_apply _ _ _
  obtain ⟨b, A, hA, hfit⟩ := cellKernel _ (regular_image hx) f (by
    intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    rw [hf, hf]
    exact he i j hab)
  have h (i) : w i = b + A (x i) := (hf i).symm.trans
    (hfit _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have heq (i) : A (x i - x k) = w i := by
    rw [map_sub, ← add_sub_add_left_eq_sub (A (x i)) (A (x k)) b, ← h i, ← h k, hw₀, sub_zero]
  have hz := hn A hA
  simp_rw [heq, real_inner_self_eq_norm_sq] at hz
  funext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (Finset.mem_univ i)))

/-- Include the two nonedge distances as closed alternatives. -/
private def almostFlex {ι : Type*} [Fintype ι] (k : ι) (t : ℝ) (x w : ι → Point) : Prop :=
  regular x ∧ x k = 0 ∧ w k = 0 ∧ ‖w‖ = 1 ∧
  (∀ A : Point →ₗ[ℝ] Point, (∀ z, inner ℝ z (A z) = 0) →
    ∑ i, inner ℝ (w i) (A (x i)) = 0) ∧
  ∀ i j, dist (x i) (x j) = 0 ∨ dist (x i) (x j) = Real.sqrt 2 ∨
    |inner ℝ (x j - x i) (w j - w i)| ≤ t

private abbrev BoundedField (ι : Type*) [Fintype ι] :=
  ↥(closedBall (0 : ι → Point) 2)

private theorem flex_closed {ι : Type*} [Fintype ι] (k : ι) :
    IsClosed {p : ℝ × BoundedField ι × BoundedField ι |
      almostFlex k p.1 p.2.1.val p.2.2.val} := by
  have cx (i : ι) : Continuous fun p : ℝ × BoundedField ι × BoundedField ι =>
      p.2.1.val i := (continuous_apply i).comp (continuous_subtypeVal.comp
        (continuous_fst.comp continuous_snd))
  have cw (i : ι) : Continuous fun p : ℝ × BoundedField ι × BoundedField ι =>
      p.2.2.val i := (continuous_apply i).comp (continuous_subtypeVal.comp
        (continuous_snd.comp continuous_snd))
  simp only [almostFlex, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_or]
  refine ((regular_closed ι).preimage (by fun_prop)).inter ?_
  refine (isClosed_eq (cx k) continuous_const).inter ?_
  refine (isClosed_eq (cw k) continuous_const).inter ?_
  refine (isClosed_eq (by fun_prop) continuous_const).inter ?_
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun A => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
    have hc := A.continuous_of_finiteDimensional
    exact continuous_finsetSum _ fun i _ => (cw i).inner (hc.comp (cx i))
  · refine isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.union ?_
      (IsClosed.union ?_ ?_)
    · exact isClosed_eq ((cx i).dist (cx j)) continuous_const
    · exact isClosed_eq ((cx i).dist (cx j)) continuous_const
    · exact isClosed_le (((cx j).sub (cx i)).inner ((cw j).sub (cw i))).abs continuous_fst

private theorem regular_bound {ι : Type*} [Fintype ι] {x : ι → Point} (hx : regular x)
    {k : ι} (hk : x k = 0) : x ∈ closedBall 0 2 := by
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [← dist_zero_right, ← hk]
  by_cases hi : i = k
  · simp [hi]
  rcases regular_dist hx hi with he | he
  · rw [he]; norm_num
  rw [he]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private theorem normal_gap {ι : Type*} [Fintype ι] (k : ι) :
    ∃ a : ℝ, 0 < a ∧ ∀ (t : ℝ) (x w : ι → Point),
      almostFlex k t x w → a ≤ |t| := by
  let S := {p : ℝ × BoundedField ι × BoundedField ι |
    almostFlex k p.1 p.2.1.val p.2.2.val}
  have hc : IsClosed (Prod.fst '' S) := isClosedMap_fst_of_compactSpace S (flex_closed k)
  have h0 : (0 : ℝ) ∉ Prod.fst '' S := by
    rintro ⟨⟨t, x, w⟩, ⟨hx, hx₀, hw₀, hw, hn, he⟩, ht⟩
    change t = 0 at ht
    subst t
    change x.val k = 0 at hx₀
    have h : w.val = 0 := normal_kernel hx hw₀
        (fun A hA => by simp only [hx₀, sub_zero]; exact hn A hA) (by
      intro i j hij
      have hd := he i j
      rw [hij] at hd
      rcases hd with h | h | h
      · exact (one_ne_zero h).elim
      · have : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
        exact (this.ne h).elim
      · exact abs_nonpos_iff.mp h)
    exact one_ne_zero (hw.symm.trans ((congrArg norm h).trans norm_zero))
  obtain ⟨a, ha, h⟩ := isOpen_iff.mp hc.isOpen_compl 0 h0
  refine ⟨a, ha, ?_⟩
  intro t x w hf
  by_contra! hlt
  have hw : w ∈ closedBall 0 2 := by
    rw [mem_closedBall, dist_zero_right, hf.2.2.2.1]
    norm_num
  have ht' : t ∈ ball (0 : ℝ) a := by
    rwa [mem_ball, Real.dist_eq, sub_zero]
  exact h ht' ⟨(t, ⟨x, regular_bound hf.1 hf.2.1⟩, ⟨w, hw⟩), hf, rfl⟩

/-- A single edge-variation constant for every cell with this label type.
The field is fixed at k and perpendicular to all infinitesimal rotations about k. -/
theorem uniformCellVariation {ι : Type*} [Fintype ι] (k : ι) :
    ∃ a : ℝ, 0 < a ∧ ∀ (P : Finset Point) (e : ι ≃ P), unitCell P →
      let x := fun i => (e i).val - (e k).val
      ∀ w : ι → Point, w k = 0 →
      (∀ A : Point →ₗ[ℝ] Point, (∀ z, inner ℝ z (A z) = 0) →
        ∑ i, inner ℝ (w i) (A (x i)) = 0) →
      ∀ t : ℝ, (∀ i j, dist (x i) (x j) = 1 →
        |inner ℝ (x j - x i) (w j - w i)| ≤ t) → a * ‖w‖ ≤ t := by
  obtain ⟨a, ha, hgap⟩ := normal_gap k
  refine ⟨a, ha, ?_⟩
  intro P e hP x w hw hn t he
  have hx : regular x := regular_label hP e _
  obtain ⟨r, hr⟩ := regular_edge hx k
  have ht := (abs_nonneg _).trans (he k r hr)
  by_cases hz : w = 0
  · simpa only [hz, norm_zero, mul_zero] using ht
  have hp := norm_pos_iff.mpr hz
  rw [← le_div_iff₀ hp, ← abs_of_nonneg (div_nonneg ht hp.le)]
  refine hgap _ x (‖w‖⁻¹ • w) ⟨hx, sub_self _, ?_, ?_, ?_, ?_⟩
  · rw [Pi.smul_apply, hw, smul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne']
  · intro A hA
    simp only [Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum, hn A hA, mul_zero]
  intro i j
  by_cases hij : i = j
  · exact Or.inl (by rw [hij, dist_self])
  refine Or.inr ?_
  rcases regular_dist hx hij with h | h
  · right
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, real_inner_smul_right, abs_mul,
      abs_of_pos (by positivity : 0 < ‖w‖⁻¹), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (he i j h) (by positivity)
  exact Or.inl h

end Fcc
