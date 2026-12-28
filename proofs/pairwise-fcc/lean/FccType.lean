module

public import FccCharts

/-!
P10 and P13. The unit neighbours at a site in any layer are indexed by
integer displacements. Counting ordered pairs in these coordinates follows
the shell method of Goel and the contact enumeration in FccMiddlePatch.
-/

public section

open Finset

namespace Fcc

/-- Three times squared distance for signed letter and layer differences t and k,
and changes i,j of the two triangular indices. -/
@[expose] def typeForm (t k i j : ℤ) : ℤ :=
  3 * (i ^ 2 + i * j + j ^ 2 + t * (i + j)) + t ^ 2 + 2 * k ^ 2

private def typeLetter (a b c : Fin 3) (n : ℤ) : ℤ :=
  if n = -1 then a.val else if n = 0 then b.val else c.val

private def typeStar (a b c : Fin 3) : Finset (ℤ × ℤ × ℤ) :=
  let I := Icc (-1 : ℤ) 1
  (I ×ˢ I ×ˢ I).filter fun p =>
    typeForm (typeLetter a b c p.1 - b.val) p.1 p.2.1 p.2.2 = 3

private def typeChord (a b c : Fin 3) (p q : ℤ × ℤ × ℤ) : ℤ :=
  typeForm (typeLetter a b c p.1 - typeLetter a b c q.1)
    (p.1 - q.1) (p.2.1 - q.2.1) (p.2.2 - q.2.2)

private theorem typeCount : ∀ a b c : Fin 3,
    let D := typeStar a b c
    (#D = 12 ↔ a ≠ b ∧ b ≠ c) ∧
      (#D = 12 → #((D ×ˢ D).filter fun e => typeChord a b c e.1 e.2 = 12) =
        if a = c then 6 else 12) := by
  decide

/-- Scaled squared distance in two arbitrary layers. -/
theorem typeDist (σ : ℤ → Fin 3) (k i j l x y : ℤ) :
    3 * dist (layerPoint σ k i j) (layerPoint σ l x y) ^ 2 =
      (typeForm ((σ k).val - (σ l).val) (k - l) (i - x) (j - y) : ℝ) := by
  simp [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_three, layerPoint, typeForm, Real.dist_eq,
    sq_abs, ← sub_div, ← sub_mul, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- The vertical part alone bounds the scaled square from below. -/
theorem typeVertical (t k i j : ℤ) : 2 * k ^ 2 ≤ typeForm t k i j := by
  unfold typeForm
  linarith [sq_nonneg (3 * i + t), sq_nonneg (3 * j + t), sq_nonneg (3 * i + 3 * j + 2 * t)]

private theorem typeShort (σ : ℤ → Fin 3) (hs : ∀ k, σ k ≠ σ (k + 1)) (k l i j : ℤ)
    (h : typeForm ((σ k).val - (σ l).val) (k - l) i j < 6) :
    3 ∣ typeForm ((σ k).val - (σ l).val) (k - l) i j := by
  have hsq : (k - l) ^ 2 < 2 ^ 2 := by linarith [typeVertical ((σ k).val - (σ l).val) (k - l) i j]
  have := abs_lt.mp (abs_lt_of_sq_lt_sq hsq (by norm_num))
  unfold typeForm
  rw [add_assoc]
  apply dvd_add (dvd_mul_right _ _)
  by_cases he : k = l
  · simp [he]
  have ht : σ k ≠ σ l := by
    rcases (show k = l + 1 ∨ l = k + 1 by omega) with h | h
    · rw [h]
      exact (hs l).symm
    · rw [h]
      exact hs k
  have h1 : (k - l) ^ 2 = 1 := by
    rcases (show k - l = 1 ∨ k - l = -1 by omega) with h | h <;> norm_num [h]
  rw [h1, mul_one]
  exact (show ∀ a b : Fin 3, a ≠ b → 3 ∣ ((a.val : ℤ) - b.val) ^ 2 + 2 by decide) _ _ ht

/-- In any stack of unequal adjacent letters, distinct sites are at distance
one or at least the second shell radius. -/
theorem barlowGap {σ : ℤ → Fin 3} (hs : ∀ k, σ k ≠ σ (k + 1))
    {v w : Point} (hv : v ∈ barlow σ) (hw : w ∈ barlow σ) (hne : v ≠ w) :
    dist v w = 1 ∨ Real.sqrt 2 ≤ dist v w := by
  refine or_iff_not_imp_right.mpr fun h => ?_
  have hpos := dist_pos.mpr hne
  have hlt := not_le.mp h
  have hsq : dist v w ^ 2 < 2 := (Real.lt_sqrt hpos.le).mp hlt
  obtain ⟨k, i, j, rfl⟩ := hv
  obtain ⟨l, x, y, rfl⟩ := hw
  have hd := typeDist σ k i j l x y
  let n := typeForm ((σ k).val - (σ l).val) (k - l) (i - x) (j - y)
  change 3 * _ = (n : ℝ) at hd
  have h₁ : (0 : ℝ) < n := by nlinarith
  have h₂ : (n : ℝ) < 6 := by linarith
  have hlo : 0 < n := by exact_mod_cast h₁
  have hhi : n < 6 := by exact_mod_cast h₂
  have hdiv : 3 ∣ n := typeShort σ hs k l _ _ hhi
  have heq : n = 3 := by omega
  rw [heq] at hd
  push_cast at hd
  nlinarith

/-- Every unit displacement between layers has its three indices in the small box. -/
theorem typeBox {t k i j : ℤ} (ht : -2 ≤ t ∧ t ≤ 2) (h : typeForm t k i j = 3) :
    -1 ≤ k ∧ k ≤ 1 ∧ -1 ≤ i ∧ i ≤ 1 ∧ -1 ≤ j ∧ j ≤ 1 := by
  have hk : k ^ 2 < 2 ^ 2 := by linarith [typeVertical t k i j]
  have hi : (3 * i + t) ^ 2 < 4 ^ 2 := by
    unfold typeForm at h
    linarith [sq_nonneg (i + 2 * j + t), sq_nonneg k]
  have hj : (3 * j + t) ^ 2 < 4 ^ 2 := by
    unfold typeForm at h
    linarith [sq_nonneg (2 * i + j + t), sq_nonneg k]
  have := abs_lt.mp (abs_lt_of_sq_lt_sq hk (by norm_num))
  have := abs_lt.mp (abs_lt_of_sq_lt_sq hi (by norm_num))
  have := abs_lt.mp (abs_lt_of_sq_lt_sq hj (by norm_num))
  omega

/-- A site indexed by displacements from the three coordinates of a root. -/
@[expose] noncomputable def typePos (σ : ℤ → Fin 3) (k i j : ℤ) (p : ℤ × ℤ × ℤ) :=
  layerPoint σ (k + p.1) (i + p.2.1) (j + p.2.2)

/-- Recover all displacement indices from the point. -/
theorem typeInj (σ : ℤ → Fin 3) (k i j : ℤ) :
    Function.Injective (typePos σ k i j) := by
  rintro ⟨l, x, y⟩ ⟨m, u, v⟩ h
  have e (a : Fin 3) := congrArg (fun z : Point => z a) h
  have hl : l = m := by simpa [typePos, layerPoint] using e 2
  subst m
  have hy : y = v := by simpa [typePos, layerPoint] using e 1
  subst v
  have hx : x = u := by simpa [typePos, layerPoint] using e 0
  simp [hx]

private theorem typeLookup (σ : ℤ → Fin 3) (k n : ℤ) (hn : -1 ≤ n) (hn' : n ≤ 1) :
    typeLetter (σ (k - 1)) (σ k) (σ (k + 1)) n = (σ (k + n)).val := by
  interval_cases n <;> simp [typeLetter, sub_eq_add_neg]

private theorem typeMem (σ : ℤ → Fin 3) (k i j : ℤ) (p : ℤ × ℤ × ℤ) :
    p ∈ typeStar (σ (k - 1)) (σ k) (σ (k + 1)) ↔
      dist (typePos σ k i j p) (layerPoint σ k i j) = 1 := by
  rcases p with ⟨l, x, y⟩
  simp only [typeStar, mem_filter, mem_product, mem_Icc, typePos]
  have hd := typeDist σ (k + l) (i + x) (j + y) k i j
  simp only [add_sub_cancel_left] at hd
  constructor
  · rintro ⟨⟨⟨hl, hl'⟩, _⟩, he⟩
    rw [typeLookup σ k l hl hl'] at he
    rw [he] at hd
    push_cast at hd
    nlinarith [dist_nonneg (x := layerPoint σ (k + l) (i + x) (j + y)) (y := layerPoint σ k i j)]
  · intro he
    rw [he, one_pow, mul_one] at hd
    have h : typeForm ((σ (k + l)).val - (σ k).val) l x y = 3 := by exact_mod_cast hd.symm
    obtain ⟨hl, hl', hx, hx', hy, hy'⟩ := typeBox (by omega) h
    rw [typeLookup σ k l hl hl']
    exact ⟨⟨⟨hl, hl'⟩, ⟨hx, hx'⟩, hy, hy'⟩, h⟩

private theorem typeBij (σ : ℤ → Fin 3) (k i j : ℤ) :
    Set.BijOn (typePos σ k i j) (typeStar (σ (k - 1)) (σ k) (σ (k + 1)))
      (star (barlow σ) (layerPoint σ k i j)) := by
  refine ⟨?_, (typeInj σ k i j).injOn, ?_⟩
  · exact fun p hp => ⟨⟨_, _, _, rfl⟩, (typeMem σ k i j p).mp hp⟩
  · rintro _ ⟨⟨l, x, y, rfl⟩, hd⟩
    refine ⟨(l - k, x - i, y - j), (typeMem σ k i j _).mpr ?_, ?_⟩
    · simpa [typePos] using hd
    · simp [typePos]

/-- The unit star has twelve sites, irrespective of the global pattern of layers. -/
theorem barlowStarCard {σ : ℤ → Fin 3} (hs : ∀ k, σ k ≠ σ (k + 1)) {z : Point}
    (hz : z ∈ barlow σ) : (star (barlow σ) z).ncard = 12 := by
  obtain ⟨k, i, j, rfl⟩ := hz
  rw [← (typeBij σ k i j).ncard_eq, Set.ncard_coe_finset]
  exact (typeCount _ _ _).1.mpr ⟨by simpa using hs (k - 1), hs k⟩

private theorem typeChordDist (σ : ℤ → Fin 3) (k i j : ℤ) {p q : ℤ × ℤ × ℤ}
    (hp : p.1 ∈ Icc (-1 : ℤ) 1) (hq : q.1 ∈ Icc (-1 : ℤ) 1) :
    3 * dist (typePos σ k i j p) (typePos σ k i j q) ^ 2 =
      (typeChord (σ (k - 1)) (σ k) (σ (k + 1)) p q : ℝ) := by
  obtain ⟨hl, hl'⟩ := mem_Icc.mp hp
  obtain ⟨hm, hm'⟩ := mem_Icc.mp hq
  unfold typePos typeChord
  rw [typeLookup σ k p.1 hl hl', typeLookup σ k q.1 hm hm', typeDist]
  simp

private theorem typeFar {d r : ℝ} {n : ℤ} (hd : 0 ≤ d) (hu : d ≤ 2)
    (he : 3 * d ^ 2 = n) (hr : |r - d| ≤ 1 / 100) :
    1.96 < r ↔ n = 12 := by
  obtain ⟨hl, hh⟩ := abs_le.mp hr
  constructor
  · intro h
    have ht : 1.95 < d := by linarith
    have hp : (11 : ℝ) < n := by nlinarith
    have hq : (n : ℝ) ≤ 12 := by nlinarith
    have : 11 < n := by exact_mod_cast hp
    have : n ≤ 12 := by exact_mod_cast hq
    omega
  · intro h
    rw [h] at he
    push_cast at he
    have hh : d = 2 := by nlinarith
    linarith

private theorem typePairs {ι : Type} {D : Finset ι} {S : Finset Point} {f : ι → Point}
    (hf : Set.BijOn f D S) (w : ι → ι → ℤ)
    (he : ∀ p ∈ D, ∀ q ∈ D, 1.96 < dist (f p) (f q) ↔ w p q = 12) :
    #((D ×ˢ D).filter fun e => w e.1 e.2 = 12) =
      #(S.offDiag.filter fun e => 1.96 < dist e.1 e.2) := by
  refine card_nbij (fun e => (f e.1, f e.2)) ?_ ?_ ?_
  · intro e h
    obtain ⟨hD, h⟩ := mem_filter.mp h
    obtain ⟨hp, hq⟩ := mem_product.mp hD
    have hfar := (he _ hp _ hq).mpr h
    have hne : f e.1 ≠ f e.2 := by
      intro h'
      rw [h', dist_self] at hfar
      norm_num at hfar
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hf.mapsTo hp, hf.mapsTo hq, hne⟩, hfar⟩
  · exact (hf.prodMap hf).injOn.mono fun _ h => mem_product.mp (mem_filter.mp h).1
  · rintro ⟨v, w⟩ h
    obtain ⟨hS, hfar⟩ := mem_filter.mp h
    obtain ⟨hv, hw, _⟩ := mem_offDiag.mp hS
    obtain ⟨p, hp, rfl⟩ := hf.surjOn (show v ∈ S from hv)
    obtain ⟨q, hq, rfl⟩ := hf.surjOn (show w ∈ S from hw)
    exact ⟨(p, q), mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, (he _ hp _ hq).mp hfar⟩, rfl⟩

/-- P13. A matching of the star that preserves all pair distances within 0.01
recovers the hexagonal indicator at this layer. -/
theorem hexTypeLayer {σ : ℤ → Fin 3} {k i j : ℤ} {α : ℝ} {X : Finset Point}
    {u : Point → Point} (hs : σ k ≠ σ (k + 1))
    (hb : Set.BijOn u (star (barlow σ) (layerPoint σ k i j))
      (contacts α X (u (layerPoint σ k i j))))
    (he : ∀ v ∈ star (barlow σ) (layerPoint σ k i j),
      ∀ w ∈ star (barlow σ) (layerPoint σ k i j),
        |dist (u v) (u w) - dist v w| ≤ 1 / 100) :
    hexType α X (u (layerPoint σ k i j)) = layerH σ k := by
  let f := typePos σ k i j
  let z := layerPoint σ k i j
  let D := typeStar (σ (k - 1)) (σ k) (σ (k + 1))
  let W := typeChord (σ (k - 1)) (σ k) (σ (k + 1))
  have hpos := typeBij σ k i j
  have hbij := hb.comp hpos
  have hfar (p) (hp : p ∈ D) (q) (hq : q ∈ D) :
      1.96 < dist ((u ∘ f) p) ((u ∘ f) q) ↔ W p q = 12 := by
    have hv := hpos.mapsTo hp
    have hw := hpos.mapsTo hq
    have hr (r) (h : r ∈ D) := (mem_product.mp (mem_filter.mp h).1).1
    apply typeFar dist_nonneg _ (typeChordDist σ k i j (hr p hp) (hr q hq)) (he _ hv _ hw)
    simpa only [show dist (f p) z = 1 from hv.2, show dist (f q) z = 1 from hw.2,
      one_add_one_eq_two] using dist_triangle_right (f p) (f q) z
  obtain ⟨hc, hf⟩ := typeCount (σ (k - 1)) (σ k) (σ (k + 1))
  rw [hexType, layerH]
  dsimp only
  rw [← typePairs hbij W hfar, ← hbij.finsetCard_eq]
  by_cases hfull : #D = 12
  · rw [hf hfull, hfull]
    by_cases hr : σ (k - 1) = σ (k + 1) <;> simp [hr]
  · have hn : σ (k - 1) ≠ σ (k + 1) := by
      intro h
      exact hfull (hc.mpr ⟨by rw [h]; exact hs.symm, hs⟩)
    rw [ite_eq_right (fun h => hfull h.1), ite_eq_right hn]
    exact Nat.cast_zero.symm

end Fcc
