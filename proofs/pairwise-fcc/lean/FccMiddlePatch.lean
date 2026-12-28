module

public import FccCharts
public import FccStack
import FccLayerProof

/-!
P35. Geometry inside one rooted patch. We identify the counted shell
excess with the stacking flux of P15, using the convention H = 1 for a return
in the two adjacent layers. The contact computation follows Goel §4.1.
-/

public section

open Finset

noncomputable section

namespace Fcc

/-- Three times squared norm in the triangular coordinates of a shifted layer. -/
private def middleForm (t : Fin 3) (k i j : ℤ) : ℤ :=
  3 * (i ^ 2 + i * j + j ^ 2 + t.val * (i + j)) + (t.val : ℤ) ^ 2 + 2 * k ^ 2

private theorem middleNorm (σ : ℤ → Fin 3) (k i j : ℤ) :
    3 * ‖layerPoint σ k i j‖ ^ 2 = (middleForm (σ k) k i j : ℝ) := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, layerPoint, middleForm, Real.norm_eq_abs,
    sq_abs, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- The twelve neighbours lie in a box of side three. -/
private def middleStar (b c : Fin 3) : Finset (ℤ × ℤ × ℤ) :=
  let I := Icc (-1 : ℤ) 1
  (I ×ˢ (I ×ˢ I)).filter fun p =>
    middleForm (if p.1 = -1 then b else if p.1 = 0 then 0 else c) p.1 p.2.1 p.2.2 = 3

private theorem middleStar_counts : ∀ b c : Fin 3, b ≠ 0 → c ≠ 0 →
    let D := middleStar b c
    #D = 12 ∧ #{p ∈ D | p.1 = 0} = 6 ∧
      #{p ∈ D | p.1 = -1} = 3 ∧ #{p ∈ D | p.1 = 1} = 3 := by
  decide

private def middlePos (σ : ℤ → Fin 3) (p : ℤ × ℤ × ℤ) := layerPoint σ p.1 p.2.1 p.2.2

private theorem middlePos_injective (σ : ℤ → Fin 3) : Function.Injective (middlePos σ) := by
  rintro ⟨k, i, j⟩ ⟨l, x, y⟩ h
  have e (a : Fin 3) := congrArg (fun z : Point => z a) h
  have hk : k = l := by simpa [middlePos, layerPoint] using e 2
  subst l
  have hj : j = y := by simpa [middlePos, layerPoint] using e 1
  subst y
  have hi : i = x := by simpa [middlePos, layerPoint] using e 0
  simp [hi]

private theorem middleStar_mem {σ : ℤ → Fin 3} (h₀ : σ 0 = 0)
    (p : ℤ × ℤ × ℤ) (hp : p ∈ middleStar (σ (-1)) (σ 1)) :
    middlePos σ p ∈ star (barlow σ) 0 := by
  rcases p with ⟨k, i, j⟩
  refine ⟨⟨k, i, j, rfl⟩, ?_⟩
  simp only [middleStar, mem_filter, mem_product, mem_Icc] at hp
  obtain ⟨⟨⟨hk, hl⟩, _⟩, h⟩ := hp
  have ht : σ k = (if k = -1 then σ (-1) else if k = 0 then 0 else σ 1) := by
    interval_cases k <;> simp [h₀]
  have hn := middleNorm σ k i j
  rw [ht, h] at hn
  rw [dist_zero_right]
  change ‖layerPoint σ k i j‖ = 1
  push_cast at hn
  nlinarith [norm_nonneg (layerPoint σ k i j)]
private theorem middleVertical (t : Fin 3) (k i j : ℤ) :
    2 * k ^ 2 ≤ middleForm t k i j := by
  unfold middleForm
  linarith [sq_nonneg (3 * i + (t.val : ℤ)), sq_nonneg (3 * j + (t.val : ℤ)),
    sq_nonneg (3 * i + 3 * j + 2 * (t.val : ℤ))]

private theorem middleStar_full {σ : ℤ → Fin 3}
    (z : Point) (hz : z ∈ star (barlow σ) 0) :
    ∃ p ∈ middleStar (σ (-1)) (σ 1), middlePos σ p = z := by
  obtain ⟨⟨k, i, j, rfl⟩, hz⟩ := hz
  rw [dist_zero_right] at hz
  have hn := middleNorm σ k i j
  rw [hz, one_pow, mul_one] at hn
  have h : middleForm (σ k) k i j = 3 := by exact_mod_cast hn.symm
  have hk : k ^ 2 < 2 ^ 2 := by linarith [middleVertical (σ k) k i j]
  have hi : (3 * i + ((σ k).val : ℤ)) ^ 2 < 4 ^ 2 := by
    unfold middleForm at h
    linarith [sq_nonneg (i + 2 * j + ((σ k).val : ℤ)), sq_nonneg k]
  have hj : (3 * j + ((σ k).val : ℤ)) ^ 2 < 4 ^ 2 := by
    unfold middleForm at h
    linarith [sq_nonneg (2 * i + j + ((σ k).val : ℤ)), sq_nonneg k]
  obtain ⟨hl, hu⟩ := abs_lt.mp (abs_lt_of_sq_lt_sq hk (by norm_num))
  have := abs_lt.mp (abs_lt_of_sq_lt_sq hi (by norm_num))
  have := abs_lt.mp (abs_lt_of_sq_lt_sq hj (by norm_num))
  refine ⟨(k, i, j), mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · simp only [mem_product, mem_Icc]
    omega
  · interval_cases k
    · simpa using h
    · have h₀ : σ 0 = 0 := by
        unfold middleForm at h
        generalize σ 0 = t at h ⊢
        fin_cases t <;> norm_num at h ⊢ <;> omega
      simpa [h₀] using h
    · simpa using h

private theorem middleStar_sum {b c : Fin 3} (hb : b ≠ 0) (hc : c ≠ 0) (f : ℤ → ℝ) :
    (∑ p ∈ middleStar b c, f p.1) = 6 * f 0 + 3 * f (-1) + 3 * f 1 := by
  obtain ⟨_, h₀, h₁, h₂⟩ := middleStar_counts b c hb hc
  calc
    _ = ∑ p ∈ middleStar b c, ((if p.1 = 0 then f 0 else 0) +
        (if p.1 = -1 then f (-1) else 0) + (if p.1 = 1 then f 1 else 0)) := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hk, hl⟩ := mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1
      rcases (show p.1 = 0 ∨ p.1 = -1 ∨ p.1 = 1 by omega) with h | h | h <;> simp [h]
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter]
      simp [sum_const, nsmul_eq_mul, h₀, h₁, h₂]

private theorem middleRoot {σ : ℤ → Fin 3} (h₀ : σ 0 = 0) : layerPoint σ 0 0 0 = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [layerPoint, h₀]

/-- The contact sum has six terms from the central layer and three from each side. -/
private theorem middleNeighbors {σ : ℤ → Fin 3} {u : Point → Point} {N : Finset Point}
    {H : Point → ℝ} {F : ℤ → ℝ} (h₀ : σ 0 = 0) (h₁ : σ (-1) ≠ 0) (h₂ : σ 1 ≠ 0)
    (hb : Set.BijOn u (star (barlow σ) 0) N)
    (hh : ∀ k i j, ‖layerPoint σ k i j‖ ≤ 1 → H (u (layerPoint σ k i j)) = F k) :
    N.card = 12 ∧ (∑ y ∈ N, H y) = 6 * H (u 0) + 3 * F (-1) + 3 * F 1 := by
  let D := middleStar (σ (-1)) (σ 1)
  let f := u ∘ middlePos σ
  have hmem := middleStar_mem h₀
  have hin : Set.InjOn f D := fun p hp q hq he =>
    middlePos_injective σ (hb.injOn (hmem _ hp) (hmem _ hq) he)
  have hsub : D.image f ⊆ N := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    exact hb.mapsTo (hmem _ hp)
  have hcard : #(D.image f) = 12 := (card_image_iff.mpr hin).trans
    (middleStar_counts _ _ h₁ h₂).1
  have he : D.image f = N := by
    refine Finset.Subset.antisymm hsub (fun y hy => ?_)
    obtain ⟨z, hz, rfl⟩ := hb.surjOn hy
    obtain ⟨p, hp, rfl⟩ := middleStar_full z hz
    exact mem_image.mpr ⟨p, hp, rfl⟩
  refine ⟨he ▸ hcard, ?_⟩
  have hzero := hh 0 0 0 (by simp [middleRoot h₀])
  rw [middleRoot h₀] at hzero
  rw [← he, sum_image hin, hzero, ← middleStar_sum h₁ h₂ F]
  refine sum_congr rfl fun p hp => hh _ _ _ ?_
  exact le_of_eq ((dist_zero_right _).symm.trans (hmem p hp).2)

/-- Ideal points of squared length s in the two layers at offset a. -/
private def middleSlice (σ : ℤ → Fin 3) (s : ℝ) (a : ℕ) : Set Point :=
  {z | (∃ k i j : ℤ, k.natAbs = a ∧ z = layerPoint σ k i j) ∧ ‖z‖ ^ 2 = s}

private theorem middleSlice_disjoint (σ : ℤ → Fin 3) (s : ℝ) {a b : ℕ} (h : a ≠ b) :
    Disjoint (middleSlice σ s a) (middleSlice σ s b) := by
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨⟨k, i, j, rfl, rfl⟩, _⟩ ⟨⟨l, x, y, rfl, he⟩, _⟩
  have hv : (k, i, j) = (l, x, y) := middlePos_injective σ he
  exact h (congrArg (fun p : ℤ × ℤ × ℤ => p.1.natAbs) hv)

private def middleSet (σ : ℤ → Fin 3) : Set Point :=
  {z ∈ barlow σ | 1 < ‖z‖ ∧ ‖z‖ ≤ Real.sqrt (7 / 2)}

private theorem middleSlice_card (σ : ℤ → Fin 3) {S : Finset Point}
    (hS : (S : Set Point) = middleSet σ) (s : ℝ) (hs : s ∈ Set.Ioc (1 : ℝ) (7 / 2)) :
    #{z ∈ S | ‖z‖ ^ 2 = s} = layerCount σ 0 s + layerCount σ 1 s + layerCount σ 2 s := by
  let P := middleSlice σ s
  have he : (↑{z ∈ S | ‖z‖ ^ 2 = s} : Set Point) = (P 0 ∪ P 1) ∪ P 2 := by
    ext z
    rw [mem_coe, mem_filter, ← mem_coe, hS]
    constructor
    · rintro ⟨⟨⟨k, i, j, rfl⟩, _⟩, hz⟩
      have hn := middleNorm σ k i j
      rw [hz] at hn
      have hv : middleForm (σ k) k i j < 11 := by
        exact_mod_cast (show (middleForm (σ k) k i j : ℝ) < 11 by linarith [hs.2])
      have hk : k ^ 2 < 3 ^ 2 := by linarith [middleVertical (σ k) k i j]
      have := abs_lt.mp (abs_lt_of_sq_lt_sq hk (by norm_num))
      rcases (show k.natAbs = 0 ∨ k.natAbs = 1 ∨ k.natAbs = 2 by omega) with h | h | h
      · exact .inl (.inl ⟨⟨k, i, j, h, rfl⟩, hz⟩)
      · exact .inl (.inr ⟨⟨k, i, j, h, rfl⟩, hz⟩)
      · exact .inr ⟨⟨k, i, j, h, rfl⟩, hz⟩
    · have h (a : ℕ) (ha : z ∈ P a) : z ∈ middleSet σ ∧ ‖z‖ ^ 2 = s := by
        obtain ⟨⟨k, i, j, _, he⟩, hz⟩ := ha
        refine ⟨⟨⟨k, i, j, he⟩, ?_, ?_⟩, hz⟩
        · rw [← one_lt_sq_iff₀ (norm_nonneg _), hz]
          exact hs.1
        · exact (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr (hz.trans_le hs.2)
      rintro ((h₀ | h₁) | h₂)
      · exact h 0 h₀
      · exact h 1 h₁
      · exact h 2 h₂
  have hf := he ▸ finite_toSet {z ∈ S | ‖z‖ ^ 2 = s}
  obtain ⟨hf₀₁, hf₂⟩ := Set.finite_union.mp hf
  obtain ⟨hf₀, hf₁⟩ := Set.finite_union.mp hf₀₁
  rw [← Set.ncard_coe_finset, he, Set.ncard_union_eq _ hf₀₁ hf₂,
    Set.ncard_union_eq (middleSlice_disjoint σ s (by decide)) hf₀ hf₁]
  · rfl
  · exact Disjoint.union_left (middleSlice_disjoint σ s (by decide))
      (middleSlice_disjoint σ s (by decide))

private theorem middleCases {σ : ℤ → Fin 3} (hs : shellTable σ) {z : Point}
    (hz : z ∈ middleSet σ) : ‖z‖ ^ 2 = 2 ∨ ‖z‖ ^ 2 = 8 / 3 ∨ ‖z‖ ^ 2 = 3 := by
  have hn := hs.2.2.2 z hz.1 hz.2.1
  have h := (Real.le_sqrt (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 7 / 2)).mp hz.2.2
  rcases hn with h₂ | h₈ | h₃ | h₁₁
  · exact .inl h₂
  · exact .inr (.inl h₈)
  · exact .inr (.inr h₃)
  · linarith

private theorem middleCounts {σ : ℤ → Fin 3} (hs : shellTable σ) {S : Finset Point}
    (hS : (S : Set Point) = middleSet σ) :
    let m := layerH σ (-1) + layerH σ 1
    #{z ∈ S | ‖z‖ ^ 2 = 2} = 6 ∧ #{z ∈ S | ‖z‖ ^ 2 = 8 / 3} = m ∧
      #{z ∈ S | ‖z‖ ^ 2 = 3} + 3 * m = 24 := by
  have hu (k : ℤ) : layerH σ k ≤ 1 := by unfold layerH; split <;> decide
  obtain ⟨h₀, h₁, h₂, _⟩ := hs
  simp only [Prod.mk.injEq] at h₀ h₁ h₂
  rw [middleSlice_card σ hS 2 (by norm_num), middleSlice_card σ hS (8 / 3) (by norm_num),
    middleSlice_card σ hS 3 (by norm_num)]
  have := hu (-1)
  have := hu 1
  omega

private theorem middleIdeal {σ : ℤ → Fin 3} (hs : shellTable σ) {S : Finset Point}
    (hS : (S : Set Point) = middleSet σ) (V : ℝ → ℝ) :
    (∑ z ∈ S, V ‖z‖) = 6 * V (Real.sqrt 2) + 24 * V (Real.sqrt 3) +
      ((layerH σ (-1) + layerH σ 1 : ℕ) : ℝ) *
        (V (Real.sqrt (8 / 3)) - 3 * V (Real.sqrt 3)) := by
  have hi (z : Point) (hz : z ∈ S) :
      V ‖z‖ = (if ‖z‖ ^ 2 = 2 then V (Real.sqrt 2) else 0) +
        (if ‖z‖ ^ 2 = 8 / 3 then V (Real.sqrt (8 / 3)) else 0) +
        (if ‖z‖ ^ 2 = 3 then V (Real.sqrt 3) else 0) := by
    have hn := Real.sqrt_sq (norm_nonneg z)
    rcases middleCases hs (hS ▸ (mem_coe.mpr hz)) with h | h | h <;>
      rw [h] at hn ⊢ <;> norm_num [hn]
  obtain ⟨h₂, h₈, h₃⟩ := middleCounts hs hS
  have ha : (#{z ∈ S | ‖z‖ ^ 2 = 3} : ℝ) +
      3 * ((layerH σ (-1) + layerH σ 1 : ℕ) : ℝ) = 24 := by exact_mod_cast h₃
  rw [sum_congr rfl hi, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    ← sum_filter]
  simp only [sum_const, nsmul_eq_mul, h₂, h₈, Nat.cast_ofNat]
  linear_combination V (Real.sqrt 3) * ha

/-- P14 and P15 in a fixed patch. The actual middle neighbours have displacements
of at most Cα from a shell sum whose excess is measured by the contact flux. -/
theorem middlePatch {α ε C : ℝ} {X : Finset Point} {x : Point}
    (hp : fixedPatch α ε C X x) (V : ℝ → ℝ) :
    ∃ (S : Finset Point) (u : Point → Point),
      Set.BijOn u S ↑{y ∈ X | 1 + α < dist x y ∧ dist x y ≤ Real.sqrt (7 / 2)} ∧
      (∀ z ∈ S, Real.sqrt 2 ≤ ‖z‖ ∧ ‖z‖ ≤ Real.sqrt (7 / 2) ∧
        |dist x (u z) - ‖z‖| ≤ C * α) ∧
      (∑ z ∈ S, V ‖z‖) = 6 * V (Real.sqrt 2) + 24 * V (Real.sqrt 3) +
        (2 * hexType α X x + flux (contacts α X) (hexType α X) x / 3) *
          (V (Real.sqrt (8 / 3)) - 3 * V (Real.sqrt 3)) := by
  obtain ⟨σ, P, u, _, R, hs, ht, hu, _, hP, _, _, _, _, hb, he, hh, hm⟩ := hp
  have hq : Real.sqrt (7 / 2) ≤ 5 := (Real.sqrt_le_iff).mpr (by norm_num)
  have hf : (middleSet σ).Finite :=
    hm.finite_iff_finite.mpr ((finite_toSet X).subset fun _ hy => hy.1)
  have hS : (↑hf.toFinset : Set Point) = middleSet σ := hf.coe_toFinset
  refine ⟨hf.toFinset, u, ?_, ?_, ?_⟩
  · rw [hS]
    simpa only [middleSet, coe_filter, mem_coe, dist_comm x] using hm
  · intro z hz
    have h := hf.mem_toFinset.mp hz
    have h₁ := h.2.2.trans hq
    have hpz : z ∈ P := hP ⟨h.1, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith)⟩
    refine ⟨(Real.sqrt_le_iff).mpr ⟨norm_nonneg _, ?_⟩, h.2.2, ?_⟩
    · rcases middleCases ht h with hs | hs | hs <;> linarith
    · have hd := abs_dist_sub_le (u z) (x + R z) x
      rw [dist_comm (u z), dist_eq_norm (x + R z), add_sub_cancel_left, R.norm_map] at hd
      exact hd.trans (he _ hpz h₁)
  · have h₀ : (0 : Point) ∈ P := hP ⟨⟨0, 0, 0, (middleRoot hs.1).symm⟩, by simp⟩
    have h₁ : σ (-1) ≠ 0 := by simpa [hs.1] using hs.2 (-1)
    have h₂ : σ 1 ≠ 0 := by simpa [hs.1] using (hs.2 0).symm
    obtain ⟨hc, hn⟩ := middleNeighbors (H := hexType α X) (F := fun k => layerH σ k)
      hs.1 h₁ h₂ (hb 0 h₀ (by simp)) hh
    have hf := layer (contacts α X) (hexType α X) (u 0) _ _ hc hn
    rw [middleIdeal ht hS, Nat.cast_add, hf, hu]

end Fcc
