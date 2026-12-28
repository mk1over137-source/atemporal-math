module

public import FccGrowInput
import FccType

/-!
P11. Propagation through a rooted star. Work in either adjacent slab,
labelled by the signed change of letter. The three octahedra around the
central site share faces with the tetrahedron on the adjacent layer triple.
Compare Goel, Crystal.Geo.CellList, for the two kinds of rooted cells.
-/

public section

open Finset

namespace Fcc

private abbrev SlabIndex := ℤ × ℤ × ℤ

/-- Three times squared length, with the second layer at index one
in either direction and the two planar indices relative to the root. -/
private def slabNorm (t : ℤ) (p q : SlabIndex) : ℤ :=
  typeForm (t * (p.1 - q.1)) (p.1 - q.1) (p.2.1 - q.2.1) (p.2.2 - q.2.2)

/-- The neighbours of the root in this slab. -/
private def slabStar (t : ℤ) : Finset SlabIndex :=
  let I := Icc (-1 : ℤ) 1
  (({0, 1} : Finset ℤ) ×ˢ I ×ˢ I).filter fun p => slabNorm t p 0 = 3

/-- The possible vertices opposite the root in an incident octahedron. -/
private def slabOpp (t : ℤ) : Finset SlabIndex :=
  let I := Icc (-2 : ℤ) 2
  (({1} : Finset ℤ) ×ˢ I ×ˢ I).filter fun p => slabNorm t p 0 = 6

private def slabUpper (t : ℤ) : Finset SlabIndex := (slabStar t).filter (fun p => p.1 = 1)

private def slabCap (t : ℤ) : Finset SlabIndex := insert 0 (slabUpper t)

private def slabTet (t : ℤ) (p : SlabIndex) : Finset SlabIndex :=
  insert 0 (insert p ((slabStar t).filter fun q => q.1 = 0 ∧ slabNorm t q p = 3))

private def slabOct (t : ℤ) (p : SlabIndex) : Finset SlabIndex :=
  insert 0 (insert p ((slabStar t).filter fun q => slabNorm t q p = 3))

private def validSlabCell (t : ℤ) (F : Finset SlabIndex) : Prop :=
  (0 : SlabIndex) ∈ F ∧ (∀ p ∈ F, (p.1 = 0 ∨ p.1 = 1) ∧ slabNorm t p 0 ≤ 6) ∧
  ((#F = 4 ∧ ∀ p ∈ F, ∀ q ∈ F, p ≠ q → slabNorm t p q = 3) ∨
    (#F = 6 ∧ ∀ p ∈ F, ∃ q ∈ F, slabNorm t p q = 6 ∧
      ∀ r ∈ F, r ≠ p → r ≠ q → slabNorm t p r = 3))

private instance slabDecCell (t : ℤ) (F : Finset SlabIndex) :
    Decidable (validSlabCell t F) := by
  unfold validSlabCell
  infer_instance

private def slabFace (t : ℤ) (F G : Finset SlabIndex) : Prop :=
  ∃ p ∈ F, ∃ q ∈ F, p ∈ G ∧ q ∈ G ∧ slabNorm t p 0 = 3 ∧ slabNorm t q 0 = 3 ∧
    slabNorm t p q = 3

private instance slabDecFace (t : ℤ) (F G : Finset SlabIndex) :
    Decidable (slabFace t F G) := by
  unfold slabFace
  infer_instance

private def slabShifts : Finset ℤ := {-2, -1, 1, 2}

private theorem slabCells : ∀ t ∈ slabShifts,
    validSlabCell t (slabCap t) ∧
    (∀ p ∈ slabUpper t, validSlabCell t (slabTet t p)) ∧
    (∀ p ∈ slabOpp t, validSlabCell t (slabOct t p)) := by
  decide

private theorem slabFaces : ∀ t ∈ slabShifts,
    (∀ p ∈ slabUpper t, ∃ q ∈ slabOpp t, slabFace t (slabTet t p) (slabOct t q)) ∧
    (∀ p ∈ slabOpp t, slabFace t (slabOct t p) (slabCap t)) ∧
    slabFace t (slabCap t) (slabCap t) := by
  decide

private theorem slabEdges : ∀ t ∈ slabShifts,
    ∀ p ∈ slabStar t, ∀ q ∈ slabStar t, slabNorm t p q = 3 →
      (∃ r ∈ slabOpp t, p ∈ slabOct t r ∧ q ∈ slabOct t r) ∨
      (∃ r ∈ slabUpper t, p ∈ slabTet t r ∧ q ∈ slabTet t r) := by
  decide

private theorem slabCover : ∀ t ∈ slabShifts, ∀ p ∈ slabStar t,
    (∃ r ∈ slabOpp t, p ∈ slabOct t r) ∧ ∃ q ∈ slabStar t, slabNorm t p q = 3 := by
  decide

private def slabEntry (t : ℤ) (J : Set SlabIndex) (F : Finset SlabIndex) : Prop :=
  ∃ p ∈ F, ∃ q ∈ F, p ∈ J ∧ q ∈ J ∧ slabNorm t p 0 = 3 ∧ slabNorm t q 0 = 3 ∧
    slabNorm t p q = 3

/-- A face in one cell determines each cell sharing it. -/
private theorem slabPass {t : ℤ} {J : Set SlabIndex} {F G : Finset SlabIndex}
    (h : slabFace t F G) (hf : (F : Set SlabIndex) ⊆ J) : slabEntry t J G := by
  obtain ⟨p, hp, q, hq, hp', hq', hd⟩ := h
  exact ⟨p, hp', q, hq', hf hp, hf hq, hd⟩

/-- Each edge reaches a side octahedron, then the upper tetrahedron.
That tetrahedron reaches every side octahedron and hence every neighbour. -/
private theorem slabFill {t : ℤ} (ht : t ∈ slabShifts) {J : Set SlabIndex}
    (hc : ∀ F, validSlabCell t F → slabEntry t J F → (F : Set SlabIndex) ⊆ J)
    (hs : slabEntry t J (slabStar t)) : (slabStar t : Set SlabIndex) ⊆ J := by
  obtain ⟨hcap, htet, hoct⟩ := slabCells t ht
  obtain ⟨hsides, hrim, _⟩ := slabFaces t ht
  have hstart : ∃ r ∈ slabOpp t, (slabOct t r : Set SlabIndex) ⊆ J := by
    obtain ⟨p, hp, q, hq, hpJ, hqJ, hd⟩ := hs
    rcases slabEdges t ht p hp q hq hd.2.2 with ⟨r, hr, hv, hw⟩ | ⟨r, hr, hv, hw⟩
    · exact ⟨r, hr, hc _ (hoct r hr) ⟨p, hv, q, hw, hpJ, hqJ, hd⟩⟩
    · have hh := hc _ (htet r hr) ⟨p, hv, q, hw, hpJ, hqJ, hd⟩
      obtain ⟨s, hs, hface⟩ := hsides r hr
      exact ⟨s, hs, hc _ (hoct s hs) (slabPass hface hh)⟩
  obtain ⟨r, hr, hrJ⟩ := hstart
  have htop := hc _ hcap (slabPass (hrim r hr) hrJ)
  intro v hv
  obtain ⟨s, hs, hv'⟩ := (slabCover t ht v hv).1
  obtain ⟨p, hp, q, hq, hp', hq', hd⟩ := hrim s hs
  exact hc _ (hoct s hs) ⟨p, hp, q, hq, htop hp', htop hq', hd⟩ hv'

private def slabShift (σ : ℤ → Fin 3) (k s : ℤ) : ℤ :=
  ((σ (k + s)).val : ℤ) - (σ k).val

private theorem slabShift_mem {σ : ℤ → Fin 3} (hs : ∀ k, σ k ≠ σ (k + 1))
    (k : ℤ) {s : ℤ} (h : s = 1 ∨ s = -1) : slabShift σ k s ∈ slabShifts := by
  have hne : σ k ≠ σ (k + s) := by
    rcases h with rfl | rfl
    · exact hs k
    · simpa using (hs (k + -1)).symm
  simp only [slabShift, slabShifts, mem_insert, mem_singleton]
  omega

private noncomputable def slabPoint (σ : ℤ → Fin 3) (k i j s : ℤ) (p : SlabIndex) : Point :=
  layerPoint σ (k + s * p.1) (i + p.2.1) (j + p.2.2)

private theorem slabPoint_zero (σ : ℤ → Fin 3) (k i j s : ℤ) :
    slabPoint σ k i j s 0 = layerPoint σ k i j := by
  simp [slabPoint]

private theorem slabPoint_inj (σ : ℤ → Fin 3) (k i j : ℤ) {s : ℤ} (hs : s ≠ 0) :
    Function.Injective (slabPoint σ k i j s) := by
  rintro ⟨l, a, b⟩ ⟨m, c, d⟩ h
  have he : (s * l, a, b) = (s * m, c, d) := typeInj σ k i j h
  simpa [hs] using he

private theorem slabDist (σ : ℤ → Fin 3) (k i j : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {p q : SlabIndex} (hp : p.1 = 0 ∨ p.1 = 1) (hq : q.1 = 0 ∨ q.1 = 1) :
    3 * dist (slabPoint σ k i j s p) (slabPoint σ k i j s q) ^ 2 =
      (slabNorm (slabShift σ k s) p q : ℝ) := by
  unfold slabPoint
  rw [typeDist, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  have he : ((σ (k + s * p.1)).val : ℤ) - (σ (k + s * q.1)).val =
      slabShift σ k s * (p.1 - q.1) := by
    rcases hp with hp | hp <;> rcases hq with hq | hq <;>
      simp [hp, hq, slabShift]
  rw [he, ← mul_sub]
  have hsq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  simp only [slabNorm, typeForm, mul_pow, hsq, one_mul]

private theorem slabUnit {d : ℝ} {n : ℤ} (hd : 0 ≤ d) (h : 3 * d ^ 2 = n) :
    d = 1 ↔ n = 3 := by
  constructor
  · intro he
    rw [he, one_pow, mul_one] at h
    exact_mod_cast h.symm
  · intro he
    rw [he] at h
    push_cast at h
    nlinarith

private theorem slabEdge (σ : ℤ → Fin 3) (k i j : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {F : Finset SlabIndex} (hF : validSlabCell (slabShift σ k s) F)
    (p : SlabIndex) (hp : p ∈ F) (q : SlabIndex) (hq : q ∈ F)
    (h : slabNorm (slabShift σ k s) p q = 3) :
    dist (slabPoint σ k i j s p) (slabPoint σ k i j s q) = 1 :=
  (slabUnit dist_nonneg (slabDist σ k i j hs (p := p) (q := q)
    (hF.2.1 p hp).1 (hF.2.1 q hq).1)).mpr h

private theorem slabCell (σ : ℤ → Fin 3) (k i j : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {F : Finset SlabIndex} (hF : validSlabCell (slabShift σ k s) F) :
    unitCell (F.image (slabPoint σ k i j s)) := by
  let f := slabPoint σ k i j s
  have hin : Function.Injective f := slabPoint_inj σ k i j (by omega)
  have he (p) (hp : p ∈ F) (q) (hq : q ∈ F) :=
    slabDist σ k i j hs (p := p) (q := q) (hF.2.1 p hp).1 (hF.2.1 q hq).1
  rw [unitCell, card_image_of_injective F hin]
  rcases hF.2.2 with ⟨hcard, ht⟩ | ⟨hcard, ho⟩
  · refine Or.inl ⟨hcard, ?_⟩
    intro x hx y hy hne
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
    exact (slabUnit dist_nonneg (he p hp q hq)).mpr
      (ht _ hp _ hq (fun h => hne (congrArg f h)))
  · refine Or.inr ⟨hcard, ?_⟩
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨q, hq, hq', hh⟩ := ho p hp
    refine ⟨f q, mem_image_of_mem _ hq, ?_, ?_⟩
    · have hd := he p hp q hq
      rw [hq'] at hd
      push_cast at hd
      apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by norm_num)]
      linarith
    · intro y hy hne hne'
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
      exact (slabUnit dist_nonneg (he p hp r hr)).mpr
        (hh _ hr (fun h => hne (congrArg f h)) (fun h => hne' (congrArg f h)))

private theorem slabLocation (σ : ℤ → Fin 3) (k i j : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {F : Finset SlabIndex} (hF : validSlabCell (slabShift σ k s) F)
    (hn : ‖layerPoint σ k i j‖ ≤ 5) :
    (F.image (slabPoint σ k i j s) : Set Point) ⊆ barlow σ ∩ Metric.closedBall 0 9 := by
  intro y hy
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
  refine ⟨⟨_, _, _, rfl⟩, Metric.mem_closedBall.mpr ?_⟩
  obtain ⟨h₁, h₂⟩ := hF.2.1 p hp
  have hd := slabDist σ k i j hs (p := p) (q := 0) h₁ (Or.inl rfl)
  rw [slabPoint_zero] at hd
  have hle : (slabNorm (slabShift σ k s) p 0 : ℝ) ≤ 6 := by exact_mod_cast h₂
  have htri := dist_triangle (slabPoint σ k i j s p) (layerPoint σ k i j) 0
  rw [dist_zero_right (layerPoint σ k i j)] at htri
  nlinarith

private theorem slabRooted {σ : ℤ → Fin 3} {J : Set Point} {k i j s : ℤ}
    (hs : s = 1 ∨ s = -1) (hj : growClosed σ J) (hn : ‖layerPoint σ k i j‖ ≤ 5)
    (hz : layerPoint σ k i j ∈ J) {F : Finset SlabIndex}
    (hF : validSlabCell (slabShift σ k s) F)
    (he : slabEntry (slabShift σ k s) (slabPoint σ k i j s ⁻¹' J) F) :
    (F : Set SlabIndex) ⊆ slabPoint σ k i j s ⁻¹' J := by
  let f := slabPoint σ k i j s
  obtain ⟨p, hp, q, hq, hpJ, hqJ, hd, hd', hd''⟩ := he
  have unit := slabEdge σ k i j hs hF
  have h0 : f 0 ∈ J := by simpa only [f, slabPoint_zero] using hz
  have hf := hj _ (slabCell σ k i j hs hF) (slabLocation σ k i j hs hF hn)
    ⟨f 0, mem_image_of_mem _ hF.1, f p, mem_image_of_mem _ hp, f q, mem_image_of_mem _ hq,
      h0, hpJ, hqJ, unit p hp _ hF.1 hd, unit q hq _ hF.1 hd', unit p hp q hq hd''⟩
  exact fun _ hv => hf (mem_image_of_mem _ hv)

private theorem slabIndex_mem (σ : ℤ → Fin 3) (k i j : ℤ) {s : ℤ} {p : SlabIndex}
    (hs : (s = 1 ∨ s = -1) ∨ p.1 = 0) (hp : p.1 = 0 ∨ p.1 = 1) :
    p ∈ slabStar (slabShift σ k s) ↔
      dist (slabPoint σ k i j s p) (layerPoint σ k i j) = 1 := by
  have hd : 3 * dist (slabPoint σ k i j s p) (layerPoint σ k i j) ^ 2 =
      (slabNorm (slabShift σ k s) p 0 : ℝ) := by
    rcases hs with hs | hzero
    · simpa only [slabPoint_zero] using slabDist σ k i j hs (p := p) (q := 0) hp (Or.inl rfl)
    · simp [slabPoint, typeDist, slabNorm, hzero]
  rw [slabUnit dist_nonneg hd]
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  simp only [slabNorm, Prod.fst_zero, Prod.snd_zero, sub_zero] at h
  have ht : -2 ≤ slabShift σ k s * p.1 ∧ slabShift σ k s * p.1 ≤ 2 := by
    rcases hp with h' | h' <;> simp [h', slabShift]
    omega
  have hb := typeBox ht h
  simp only [mem_product, mem_insert, mem_singleton, mem_Icc]
  omega

private theorem slabDir {t : ℤ} {p : SlabIndex} (hp : p ∈ slabStar t) :
    p.1 = 0 ∨ p.1 = 1 := by
  simpa using (mem_product.mp (mem_filter.mp hp).1).1

private theorem slabSeeded {σ : ℤ → Fin 3} {J : Set Point} {k i j s : ℤ}
    (ht : slabShift σ k s ∈ slabShifts) (hs : s = 1 ∨ s = -1) (hj : growClosed σ J)
    (hn : ‖layerPoint σ k i j‖ ≤ 5) (hz : layerPoint σ k i j ∈ J)
    (he : slabEntry (slabShift σ k s) (slabPoint σ k i j s ⁻¹' J) (slabStar (slabShift σ k s))) :
    ∀ p ∈ slabStar (slabShift σ k s), seeded σ J (slabPoint σ k i j s p) := by
  have hall := slabFill ht (fun _ => slabRooted hs hj hn hz) he
  intro p hp
  obtain ⟨q, hq, heq⟩ := (slabCover _ ht p hp).2
  have hp' := (slabIndex_mem σ k i j (.inl hs) (slabDir hp)).mp hp
  have hq' := (slabIndex_mem σ k i j (.inl hs) (slabDir hq)).mp hq
  have h := (slabUnit dist_nonneg (slabDist σ k i j hs (slabDir hp) (slabDir hq))).mpr heq
  exact ⟨hall hp, layerPoint σ k i j, ⟨⟨_, _, _, rfl⟩, (dist_comm _ _).trans hp'⟩,
    hz, slabPoint σ k i j s q, ⟨⟨_, _, _, rfl⟩, (dist_comm _ _).trans h⟩, hall hq,
    (dist_comm _ _).trans hq'⟩

private theorem slabStep (σ : ℤ → Fin 3) {k i j l x y : ℤ}
    (h : dist (layerPoint σ l x y) (layerPoint σ k i j) = 1) : -1 ≤ l - k ∧ l - k ≤ 1 := by
  have hd := (slabUnit dist_nonneg (typeDist σ l x y k i j)).mp h
  have hv := typeVertical ((σ l).val - (σ k).val) (l - k) (x - i) (y - j)
  have he : (l - k) ^ 2 < 2 ^ 2 := by linarith
  have := abs_lt.mp (abs_lt_of_sq_lt_sq he (by norm_num))
  omega

private theorem slabLift (σ : ℤ → Fin 3) {k i j l x y s : ℤ}
    (hl : l = k ∨ l = k + s)
    (h : dist (layerPoint σ l x y) (layerPoint σ k i j) = 1) :
    ∃ p ∈ slabStar (slabShift σ k s), slabPoint σ k i j s p = layerPoint σ l x y := by
  obtain ⟨a, ha, hs, rfl⟩ : ∃ a : ℤ, (a = 0 ∨ a = 1) ∧
      ((s = 1 ∨ s = -1) ∨ a = 0) ∧ l = k + s * a := by
    by_cases he : l = k
    · exact ⟨0, Or.inl rfl, Or.inr rfl, by simpa⟩
    · have := slabStep σ h
      exact ⟨1, Or.inr rfl, Or.inl (by omega), by rw [mul_one]; omega⟩
  let p : SlabIndex := (a, x - i, y - j)
  have he : slabPoint σ k i j s p = layerPoint σ (k + s * a) x y := by simp [p, slabPoint]
  exact ⟨p, (slabIndex_mem σ k i j hs (p := p) ha).mpr (he.symm ▸ h), he⟩

private theorem slabStart (σ : ℤ → Fin 3) {k i j : ℤ} {J : Set Point}
    (ht : ∃ y ∈ star (barlow σ) (layerPoint σ k i j), y ∈ J ∧
      ∃ w ∈ star (barlow σ) (layerPoint σ k i j), w ∈ J ∧ dist y w = 1) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      slabEntry (slabShift σ k s) (slabPoint σ k i j s ⁻¹' J) (slabStar (slabShift σ k s)) := by
  obtain ⟨_, ⟨⟨l, a, b, rfl⟩, h₁⟩, hy, _, ⟨⟨m, c, d, rfl⟩, h₂⟩, hw, h₃⟩ := ht
  have := slabStep σ h₁
  have := slabStep σ h₂
  have := slabStep σ h₃
  obtain ⟨s, hs, hl, hm⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (l = k ∨ l = k + s) ∧ (m = k ∨ m = k + s) := by
    by_cases h : k ≤ l ∧ k ≤ m
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  obtain ⟨p, hp, he⟩ := slabLift σ hl h₁
  obtain ⟨q, hq, he'⟩ := slabLift σ hm h₂
  rw [← he, ← he'] at h₃
  exact ⟨s, hs, p, hp, q, hq, show slabPoint σ k i j s p ∈ J by rw [he]; exact hy,
    show slabPoint σ k i j s q ∈ J by rw [he']; exact hw,
    (mem_filter.mp hp).2, (mem_filter.mp hq).2,
    (slabUnit dist_nonneg (slabDist σ k i j hs (slabDir hp) (slabDir hq))).mp h₃⟩

private theorem slabSwitch (σ : ℤ → Fin 3) {k i j s : ℤ} {J : Set Point}
    (h : ∀ p ∈ slabStar (slabShift σ k s), slabPoint σ k i j s p ∈ J)
    (r : ℤ) :
    slabEntry (slabShift σ k r) (slabPoint σ k i j r ⁻¹' J) (slabStar (slabShift σ k r)) := by
  let p : SlabIndex := (0, 1, 0)
  let q : SlabIndex := (0, 0, 1)
  have hp (t : ℤ) : p ∈ slabStar t := by norm_num [p, slabStar, slabNorm, typeForm]
  have hq (t : ℤ) : q ∈ slabStar t := by norm_num [q, slabStar, slabNorm, typeForm]
  refine ⟨p, hp _, q, hq _, ?_, ?_, (mem_filter.mp (hp _)).2, (mem_filter.mp (hq _)).2, ?_⟩
  · simpa [slabPoint, p] using h p (hp _)
  · simpa [slabPoint, q] using h q (hq _)
  · norm_num [slabNorm, typeForm, p, q]

/-- P11. A known triangle at an inner site generates triangles at every
neighbour, using only unit cells within the prescribed radius. -/
theorem starGrow {σ : ℤ → Fin 3} (hs : stacking σ) {J : Set Point} (hj : growClosed σ J)
    {z : Point} (hz : z ∈ barlow σ) (hn : ‖z‖ ≤ 5) (ht : seeded σ J z) :
    ∀ w ∈ star (barlow σ) z, seeded σ J w := by
  obtain ⟨k, i, j, rfl⟩ := hz
  obtain ⟨s, hs', he⟩ := slabStart σ ht.2
  have hh := slabSeeded (slabShift_mem hs.2 k hs') hs' hj hn ht.1 he
  rintro _ ⟨⟨l, x, y, rfl⟩, hd⟩
  have := slabStep σ hd
  obtain ⟨r, hr, hl⟩ : ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ (l = k ∨ l = k + r) := by
    by_cases h : k ≤ l
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  obtain ⟨p, hp, he'⟩ := slabLift σ hl hd
  rw [← he']
  exact slabSeeded (slabShift_mem hs.2 k hr) hr hj hn ht.1 (slabSwitch σ
    (s := s) (fun p hp => (hh p hp).1) r) p hp

/-- P11. A first cell and a triangular seed through the origin are available
in every rooted stacking. -/
theorem seedCell {σ : ℤ → Fin 3} (hs : stacking σ) :
    ∃ F : Finset Point, unitCell F ∧ (F : Set Point) ⊆ barlow σ ∩ Metric.closedBall 0 9 ∧
      seeded σ (F : Set Point) 0 := by
  have hdir : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have ht := slabShift_mem hs.2 0 hdir
  have hF := (slabCells _ ht).1
  let f := slabPoint σ 0 0 0 1
  have hzero : layerPoint σ 0 0 0 = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [layerPoint, hs.1]
  have hz : f 0 = 0 := (slabPoint_zero σ 0 0 0 1).trans hzero
  refine ⟨_, slabCell σ 0 0 0 hdir hF, slabLocation σ 0 0 0 hdir hF (by simp [hzero]), ?_⟩
  obtain ⟨p, hp, q, hq, _, _, hd, hd', hd''⟩ := (slabFaces _ ht).2.2
  have unit := slabEdge σ 0 0 0 hdir hF
  exact ⟨mem_image.mpr ⟨0, hF.1, hz⟩, f p,
    ⟨⟨_, _, _, rfl⟩, by rw [← hz]; exact unit p hp _ hF.1 hd⟩,
    mem_image_of_mem _ hp, f q, ⟨⟨_, _, _, rfl⟩, by rw [← hz]; exact unit q hq _ hF.1 hd'⟩,
    mem_image_of_mem _ hq, unit p hp q hq hd''⟩

end Fcc
