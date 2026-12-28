module

public import FccCut

/-!
P41. Allocate the finite excess to deleted atoms, deficiencies, good hexagonal sites
and squared contact errors. If the periodic excess vanishes, every prescribed finite
part of the crystal occurs in some cell cut with all these costs arbitrarily small.
-/

public section

open Filter
open scoped Topology

namespace Fcc

/-- A local charge, including the penalty for a deleted atom. -/
@[expose]
noncomputable def periodCost (α L c : ℝ) (Y : Finset Point) (x : Point) : ℝ :=
  if x ∈ Y then
    c * ((if x ∈ deficient α Y then 1 else 0) +
      Real.sqrt α * (if x ∈ good α L Y then hexType α Y x else 0) +
      (∑ y ∈ contacts α Y x, (dist x y - 1) ^ 2) / 2)
  else 1 / (2 * α)

private theorem periodCost_sum {α L c : ℝ} {X Y : Finset Point} (hY : Y ⊆ X) :
    ∑ x ∈ X, periodCost α L c Y x =
      c * (((deficient α Y).card : ℝ) + Real.sqrt α * hexCount α L Y + strain α Y) +
        ((X.card : ℝ) - Y.card) / (2 * α) := by
  have hb : deficient α Y ⊆ Y := Finset.filter_subset _ _
  have hg : good α L Y ⊆ Y := Finset.filter_subset _ _
  rw [← Finset.sum_sdiff hY, add_comm]
  congr 1
  · simp only [periodCost, Finset.sum_congr rfl (fun x hx => ite_eq_left hx :
      ∀ x ∈ Y, (if x ∈ Y then _ else _) = _)]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr hb, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hg, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
    rfl
  · have hs (x) (hx : x ∈ X \ Y) : periodCost α L c Y x = 1 / (2 * α) :=
      ite_eq_right (Finset.mem_sdiff.mp hx).2
    rw [Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hY,
      Nat.cast_sub (Finset.card_le_card hY), ← mul_div_assoc, mul_one]

private theorem siteTerms_nonneg (α L : ℝ) (Y : Finset Point) (x : Point) :
    0 ≤ (if x ∈ deficient α Y then (1 : ℝ) else 0) ∧
    0 ≤ Real.sqrt α * (if x ∈ good α L Y then hexType α Y x else 0) ∧
    0 ≤ (∑ y ∈ contacts α Y x, (dist x y - 1) ^ 2) / 2 := by
  have hh : 0 ≤ hexType α Y x := by unfold hexType; dsimp only; split <;> norm_num
  refine ⟨ite_nonneg zero_le_one le_rfl, ?_, by positivity⟩
  exact mul_nonneg (Real.sqrt_nonneg α) (ite_nonneg hh le_rfl)

/-- All charges are nonnegative at positive parameters. -/
theorem periodCost_nonneg {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) (L : ℝ)
    (Y : Finset Point) (x : Point) : 0 ≤ periodCost α L c Y x := by
  obtain ⟨ha, hb, hd⟩ := siteTerms_nonneg α L Y x
  unfold periodCost
  split
  · exact mul_nonneg hc (add_nonneg (add_nonneg ha hb) hd)
  · positivity

/-- Small charges at a specified set of sites will certify a chart for the smaller cutoff β. -/
@[expose]
def quietSite (α L β : ℝ) (Y : Finset Point) (x : Point) : Prop :=
  x ∈ Y ∧ x ∉ deficient α Y ∧ (x ∈ good α L Y → hexType α Y x ≠ 1) ∧
    ∀ y ∈ contacts α Y x, |dist x y - 1| < β

private theorem quietSite_of_small {α L β c : ℝ} (hc : 0 < c) (hβ : 0 < β)
    {Y : Finset Point} {x : Point}
    (hx : periodCost α L c Y x < min (1 / (2 * α))
      (c * min 1 (min (Real.sqrt α) (β ^ 2 / 2)))) :
    quietSite α L β Y x := by
  rw [lt_min_iff, periodCost] at hx
  split at hx
  · rename_i hmem
    obtain ⟨ha, hb, hd⟩ := siteTerms_nonneg α L Y x
    have ht := (mul_lt_mul_iff_right₀ hc).mp hx.2
    rw [lt_min_iff, lt_min_iff] at ht
    refine ⟨hmem, ?_, ?_, ?_⟩
    · intro h
      have h1 := ht.1
      rw [ite_eq_left h] at h1
      linarith
    · intro hg hh
      have h2 := ht.2.1
      rw [ite_eq_left hg, hh, mul_one] at h2
      linarith
    · intro y hy
      have hs := Finset.single_le_sum (f := fun v => (dist x v - 1) ^ 2)
        (fun _ _ => sq_nonneg _) hy
      rw [← sq_lt_sq₀ (abs_nonneg _) hβ.le, sq_abs]
      linarith [ht.2.2]
  · exact (lt_irrefl _ hx.1).elim

/-- The periodic comparison only needs this finite allocation estimate. -/
@[expose]
def periodControl (V : ℝ → ℝ) (α L c : ℝ) : Prop :=
  ∀ X : Finset Point, ∃ Y ⊆ X,
    ∑ x ∈ X, periodCost α L c Y x ≤ energy V X - X.card * bulk V

/-- Match the smallness thresholds for P07, P08 and P37. -/
theorem periodControlOfCoercive (hd : degreeClaim) (hco : coerciveClaim) (κ : ℝ)
    (hk : 0 < κ) : ∃ a L c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ α : ℝ, 0 < α → α < min a (1 / 10) → ∀ V : ℝ → ℝ, admissible κ α V →
      periodControl V α L c := by
  obtain ⟨b, hb, hD⟩ := hd
  obtain ⟨p, _, hp, _, hP⟩ := pruningProof κ hk
  obtain ⟨L, _, h⟩ := hco
  obtain ⟨a, c, ha, hc, hC⟩ := h κ hk
  refine ⟨min b (min p a), L, c, by positivity, hc, ?_⟩
  intro α hα hsmall V hV X
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact ⟨∅, by simp [energy]⟩
  simp only [lt_min_iff] at hsmall
  obtain ⟨⟨hb', hp', ha'⟩, ht⟩ := hsmall
  obtain ⟨Y, hY, hy, hs, hl⟩ :=
    ((hP α hα (lt_min hp' ht) V hV).2 X hX).2
  refine ⟨Y, hY, ?_⟩
  rw [periodCost_sum hY]
  refine le_trans (add_le_add_left ?_ _) hl
  refine le_trans ?_ (hC α hα (lt_min ha' ht) V hV Y hy hs)
  exact mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left
    (hD α hα (lt_min hb' ht) Y hs).2 _) _) hc.le

/-- Nonnegative charges on each cut give comparison after taking its limit. -/
theorem bulk_le_period {α L c : ℝ} {V : ℝ → ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c)
    (hcost : periodControl V α L c) {A : BasisMap} {B : Finset Point}
    (hB : ∀ x ∈ B, ∀ y ∈ B, ∀ z : Fin 3 → ℤ, x - y = A (grid z) → x = y)
    (hs : ∀ x ∈ B, Summable (outgoing V (crystal A B) x)) :
    bulk V ≤ periodEnergy V A B := by
  have hl (X : Finset Point) : (X.card : ℝ) * bulk V ≤ energy V X := by
    obtain ⟨Y, _, hY⟩ := hcost X
    exact sub_nonneg.mp ((Finset.sum_nonneg fun x _ => periodCost_nonneg hα hc L Y x).trans hY)
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simpa [energy, periodEnergy] using hl {0}
  apply ge_of_tendsto (cellCut_limit hB hs)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (cellCut A B n).card := by
    rw [cellCut_card hB]
    exact Nat.mul_pos (Finset.card_pos.mpr hne) (pow_pos hn _)
  rw [le_div_iff₀ (by exact_mod_cast hn'), mul_comm]
  exact hl _

private theorem margin_covers {A : BasisMap} {B S : Finset Point}
    (hS : (S : Set Point) ⊆ crystal A B) :
    ∃ m : ℕ, ∀ x ∈ S, ∀ n, ∀ z ∈ periodInterior m n, x + A (grid z) ∈ cellCut A B n := by
  suffices ∀ᶠ m in atTop, ∀ x ∈ S, ∀ n, ∀ z ∈ periodInterior m n,
      x + A (grid z) ∈ cellCut A B n from this.exists
  apply (eventually_all_finite S.finite_toSet).mpr
  intro x hx
  obtain ⟨y, hy, u, rfl⟩ := hS hx
  have hbound : ∀ᶠ m in atTop, ∀ i, (u i).natAbs ≤ m :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  filter_upwards [hbound] with m hm
  intro n z hz
  rw [add_assoc, ← map_add, ← grid_add, cellCut_image]
  exact Finset.mem_image.mpr ⟨(y, u + z),
    Finset.mem_product.mpr ⟨hy, periodInterior_shift hz hm⟩, rfl⟩

private theorem period_average {A : BasisMap} {S X : Finset Point}
    {I : Finset (Fin 3 → ℤ)} {f : Point → ℝ} {d : ℝ} (hf : ∀ x ∈ X, 0 ≤ f x)
    (hS : ∀ x ∈ S, ∀ z ∈ I, x + A (grid z) ∈ X)
    (hsmall : (S.card : ℝ) * (∑ y ∈ X, f y) < (I.card : ℝ) * d) :
    ∃ z ∈ I, ∀ x ∈ S, f (x + A (grid z)) < d := by
  have hs (x) (hx : x ∈ S) : ∑ z ∈ I, f (x + A (grid z)) ≤ ∑ y ∈ X, f y := by
    have hinj : Function.Injective (fun z => x + A (grid z)) := by
      intro z w h
      have he := A.injective (add_left_cancel h)
      exact meshPoint_injective (by rw [meshPoint, he, meshPoint])
    rw [← Finset.sum_image hinj.injOn]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y hy _ => hf y hy)
    exact Finset.image_subset_iff.mpr (hS x hx)
  have hlt : ∑ z ∈ I, ∑ x ∈ S, f (x + A (grid z)) < ∑ _z ∈ I, d := by
    rw [Finset.sum_comm]
    refine lt_of_le_of_lt (Finset.sum_le_sum hs) ?_
    simpa only [Finset.sum_const, nsmul_eq_mul] using hsmall
  obtain ⟨z, hz, h⟩ := Finset.exists_lt_of_sum_lt hlt
  exact ⟨z, hz, fun x hx => lt_of_le_of_lt
    (Finset.single_le_sum (fun _ hu => hf _ (hS _ hu z hz)) hx) h⟩

private theorem small_excess_cut {A : BasisMap} {B : Finset Point} {V : ℝ → ℝ}
    (hB : ∀ x ∈ B, ∀ y ∈ B, ∀ z : Fin 3 → ℤ, x - y = A (grid z) → x = y)
    (hs : ∀ x ∈ B, Summable (outgoing V (crystal A B) x))
    (he : periodEnergy V A B = bulk V) (m : ℕ) (K : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ n : ℕ, K * (energy V (cellCut A B n) - (cellCut A B n).card * bulk V) <
      ((periodInterior m n).card : ℝ) * d := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · refine ⟨2 * m + 1, ?_⟩
    simpa [cellCut, energy, periodInterior_card] using hd
  have hl := cellCut_limit hB hs
  rw [he] at hl
  have h := ((hl.sub_const (bulk V)).const_mul (K * (B.card : ℝ))).eventually_lt
    ((tendsto_interior_fraction m).mul_const d) (by simpa)
  obtain ⟨n, hn, ht⟩ := ((eventually_gt_atTop 0).and h).exists
  refine ⟨n, ?_⟩
  have hB' : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [cellCut_card hB, Nat.cast_mul, Nat.cast_pow] at ht ⊢
  field_simp at ht
  linarith

/-- Each finite piece can be translated into a finite set of sites, with all translated
sites quiet and the whole finite set still in the crystal after reversing the translation. -/
@[expose]
def quietCopies (P : Set Point) (α L : ℝ) : Prop :=
  ∀ S : Finset Point, (S : Set Point) ⊆ P → ∀ β : ℝ, 0 < β →
    ∃ (Y : Finset Point) (d : Point), (∀ y ∈ Y, y - d ∈ P) ∧
      ∀ x ∈ S, quietSite α L β Y (x + d)

/-- Under equality, a common period shift places a clean copy of any finite part of
the crystal in a finite subset of the crystal, at arbitrary accuracy. -/
theorem quiet_translate {α L c : ℝ} {V : ℝ → ℝ} (hα : 0 < α) (hc : 0 < c)
    (hcost : periodControl V α L c) {A : BasisMap} {B : Finset Point}
    (hB : ∀ x ∈ B, ∀ y ∈ B, ∀ z : Fin 3 → ℤ, x - y = A (grid z) → x = y)
    (hs : ∀ x ∈ B, Summable (outgoing V (crystal A B) x)) (he : periodEnergy V A B = bulk V) :
    quietCopies (crystal A B) α L := by
  intro S hS β hβ
  let d := min (1 / (2 * α)) (c * min 1 (min (Real.sqrt α) (β ^ 2 / 2)))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨m, hm⟩ := margin_covers hS
  obtain ⟨n, hsmall⟩ := small_excess_cut hB hs he m S.card hd
  obtain ⟨Y, hy, hY⟩ := hcost (cellCut A B n)
  have hf (x) (_ : x ∈ cellCut A B n) := periodCost_nonneg hα.le hc.le L Y x
  obtain ⟨z, _, hz⟩ := period_average hf (fun x hx => hm x hx n)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _)) hsmall)
  exact ⟨Y, A (grid z), fun _ hu => crystal_sub_period (cellCut_subset A B n (hy hu)) z,
    fun x hx => quietSite_of_small hc hβ (hz x hx)⟩

end Fcc
