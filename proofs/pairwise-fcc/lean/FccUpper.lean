module

public import FccBox
public import FccAnalytic

/-!
P39. Collect the ordered bonds of a finite lattice cut by displacement. For any filling
between two consecutive boxes, only the added roots can increase the loss estimate for
the smaller box. The same summable first moment therefore controls every filling.
-/

public section

namespace Fcc

/-- Projecting retained ordered pairs to their first endpoint counts every retained root once. -/
private theorem retained_count (X : Finset Point) {v : Point} (hv : v ≠ 0) :
    (X.offDiag.filter (fun e => e.1 + v = e.2)).card +
      (X.filter (fun x => x + v ∉ X)).card = X.card := by
  have h : (X.offDiag.filter (fun e => e.1 + v = e.2)).card =
      (X.filter (fun x => x + v ∈ X)).card := by
    refine Finset.card_bij' (fun e _ => e.1) (fun x _ => (x, x + v)) ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨he, h⟩ := Finset.mem_filter.mp he
      obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.mp he
      exact Finset.mem_filter.mpr ⟨hx, h.symm ▸ hy⟩
    · intro x hx
      obtain ⟨hx, hy⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
        ⟨hx, hy, fun he => hv (add_eq_left.mp he.symm)⟩, rfl⟩
    · intro e he
      exact Prod.ext rfl (Finset.mem_filter.mp he).2
    · intros
      rfl
  rw [h, Finset.card_filter_add_card_filter_not]

/-- The nonzero displacement of a single ordered bond carries its entire contribution. -/
private theorem hasSum_retained {X : Finset Point}
    (hX : ∀ e ∈ X.offDiag, e.2 - e.1 ∈ lattice) (V : ℝ → ℝ) :
    HasSum (fun v : Vec => ∑ e ∈ X.offDiag, if e.1 + v.val = e.2 then V ‖v.val‖ else 0)
      (∑ e ∈ X.offDiag, V (dist e.1 e.2)) := by
  refine hasSum_sum (f := fun e : Point × Point => fun v : Vec =>
    if e.1 + v.val = e.2 then V ‖v.val‖ else 0) ?_
  intro e he
  have hne := (Finset.mem_offDiag.mp he).2.2
  let d : Vec := ⟨e.2 - e.1, hX e he, sub_ne_zero.mpr hne.symm⟩
  have hd : e.1 + d.val = e.2 := add_sub_cancel _ _
  have hr : dist e.1 e.2 = ‖d.val‖ := by rw [dist_comm, dist_eq_norm]
  have h := hasSum_single (f := fun v : Vec =>
    if e.1 + v.val = e.2 then V ‖v.val‖ else 0) d (by
      intro v hv
      exact ite_eq_right (fun h => hv (Subtype.ext (add_left_cancel (h.trans hd.symm)))))
  rw [ite_eq_left hd] at h
  rwa [hr]

/-- For any finite FCC cut, the omitted outgoing weights sum to twice the bulk deficit. -/
theorem hasSum_missingOutgoing {X : Finset Point} (hX : (X : Set Point) ⊆ lattice)
    {V : ℝ → ℝ} (hs : Summable (fun v : Vec => V ‖v.val‖)) :
    HasSum (fun v : Vec => ((X.filter fun x => x + v.val ∉ X).card : ℝ) * V ‖v.val‖)
      (2 * (X.card * bulk V - energy V X)) := by
  have hd (e : Point × Point) (he : e ∈ X.offDiag) : e.2 - e.1 ∈ lattice := by
    obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.mp he
    exact sub_mem_lattice (hX hy) (hX hx)
  have h := (hs.hasSum.mul_left (X.card : ℝ)).sub (hasSum_retained hd V)
  unfold bulk energy
  convert! h using 1
  · funext v
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← retained_count X v.property.2, Nat.cast_add]
    ring
  · ring

/-- Old roots can lose a partner only if they already lost it in the smaller cut. -/
private theorem loss_extension {A X : Finset Point} (hAX : A ⊆ X) (v : Point) :
    (X.filter fun x => x + v ∉ X).card ≤
      (A.filter fun x => x + v ∉ A).card + (X \ A).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro x hx
  obtain ⟨hx, hl⟩ := Finset.mem_filter.mp hx
  by_cases ha : x ∈ A
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, fun h => hl (hAX h)⟩)
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, ha⟩)

/-- The outer layer has at most 7n² sites for n ≥ 1. -/
private theorem layer_count {n : ℕ} (hn : 1 ≤ n) {X : Finset Point}
    (hu : X ⊆ basisBox (n + 1)) :
    ((X \ basisBox n).card : ℝ) ≤ 7 * (n : ℝ) ^ 2 := by
  have hl := basisBox_mono (Nat.le_succ n)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans (Nat.cast_le.mpr
    (Finset.card_le_card (Finset.sdiff_subset_sdiff hu (Finset.Subset.refl _)))) ?_
  rw [Finset.card_sdiff_of_subset hl, Nat.cast_sub (Finset.card_le_card hl),
    (boxLossProof n hn).1, (boxLossProof (n + 1) (by omega)).1]
  push_cast
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

private theorem filled_loss {n : ℕ} (hn : 1 ≤ n) {X : Finset Point} (hl : basisBox n ⊆ X)
    (hu : X ⊆ basisBox (n + 1)) (v : Vec) :
    ((X.filter fun x => x + v.val ∉ X).card : ℝ) ≤
      (n : ℝ) ^ 2 * (Real.sqrt 6 + 7) * ‖v.val‖ := by
  have h := (Nat.cast_le (α := ℝ)).mpr (loss_extension hl v.val)
  rw [Nat.cast_add] at h
  have hO := (boxLossProof n hn).2.2 v.val v.property.1
  have hL := (layer_count hn hu).trans
    (le_mul_of_one_le_right (by positivity) (norm_vec_ge_one v))
  refine h.trans ((add_le_add hO hL).trans_eq ?_)
  ring

private theorem cube_to_surface {n N : ℕ} (h : n ^ 3 ≤ N) :
    (n : ℝ) ^ 2 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
  have h' : (n : ℝ) ^ 3 ≤ N := by exact_mod_cast h
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) h' (by norm_num))
  rw [← Real.rpow_natCast_mul (by positivity)]
  norm_num

/-- P39. A uniform surface bound holds for each full box and all intermediate fillings. -/
theorem upperProof : upperClaim := by
  intro κ hk
  obtain ⟨_, g, _, hg, h⟩ := latticeSumProof κ hk
  let D := (Real.sqrt 6 + 7) * (∑' v, g v) / 2
  let C := max 1 D
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro α ha ha' V hV n hn
  obtain ⟨hs, hm, _⟩ := h α ha ha' V hV
  have hbox := boxLossProof n hn
  have hnext := boxLossProof (n + 1) (by omega)
  have hbound (X : Finset Point) (hl : basisBox n ⊆ X) (hu : X ⊆ basisBox (n + 1)) :
      |energy V X - X.card * bulk V| ≤ C * (n : ℝ) ^ 2 := by
    have hX : (X : Set Point) ⊆ lattice := fun _ hx => hnext.2.1 (hu hx)
    have ht := (hasSum_missingOutgoing hX hs).norm_le_of_bounded
      (hg.hasSum.mul_left ((n : ℝ) ^ 2 * (Real.sqrt 6 + 7))) (by
        intro v
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤
          ((X.filter fun x => x + v.val ∉ X).card : ℝ))]
        refine le_trans (mul_le_mul_of_nonneg_right (filled_loss hn hl hu v) (abs_nonneg _)) ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hm v) (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show D ≤ C from le_max_right _ _)
      (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2))
    unfold D
    linarith
  have hsub := basisBox_mono (Nat.le_succ n)
  constructor
  · simpa only [hbox.1, Nat.cast_pow] using hbound _ (Finset.Subset.refl _) hsub
  · intro N hN hN'
    obtain ⟨X, hl, hu, hc⟩ := Finset.exists_subsuperset_card_eq hsub
      (hbox.1.le.trans hN) (hN'.le.trans_eq hnext.1.symm)
    refine ⟨X, hl, hu, hc, ?_⟩
    simpa only [hc] using (hbound X hl hu).trans
      (mul_le_mul_of_nonneg_left (cube_to_surface hN) hC.le)

end Fcc
