/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackPool

/-! # Counting points by parallel lines in an integer box

The direction used here minimizes the distance between distinct points
of the finite set. No existence theorem for shortest vectors is needed.
-/

namespace DyadicPack

open Finset

/-- Supremum norm of an integer point. -/
def height (x : ℤ × ℤ) : ℕ := max x.1.natAbs x.2.natAbs

/-- Two-dimensional determinant. -/
def area (v x : ℤ × ℤ) : ℤ := v.1 * x.2 - v.2 * x.1

/-- Projection onto a coordinate on which v has maximal absolute value. -/
def along (v x : ℤ × ℤ) : ℤ := if |v.2| ≤ |v.1| then x.1 else x.2

variable {T b q : ℕ} {v x y : ℤ × ℤ}

theorem height_le : height x ≤ T ↔ |x.1| ≤ T ∧ |x.2| ≤ T := by
  rw [height,max_le_iff,← Int.natCast_natAbs,← Int.natCast_natAbs,
    Int.ofNat_le,Int.ofNat_le]

theorem height_sub (hx : height x ≤ T) (hy : height y ≤ T) : height (x-y) ≤ 2*T := by
  rw [height_le] at hx hy ⊢
  simp only [Prod.fst_sub,Prod.snd_sub,abs_le] at hx hy ⊢
  omega

theorem area_le (hx : height x ≤ T) : |area v x| ≤ ((2*height v*T : ℕ):ℤ) := by
  obtain ⟨hv₁,hv₂⟩ := height_le.mp (le_refl (height v))
  obtain ⟨hx₁,hx₂⟩ := height_le.mp hx
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul hv₁ hx₂ (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul hv₂ hx₁ (abs_nonneg _) (by positivity)
  push_cast
  linarith

theorem along_le (v : ℤ × ℤ) (hx : height x ≤ T) : |along v x| ≤ T := by
  unfold along
  split
  · exact (height_le.mp hx).1
  · exact (height_le.mp hx).2

private theorem collinear {a b c d : ℤ} (h : |b| ≤ |a|) (ha : 0 < |a|)
    (he : a*d = b*c) : |d| ≤ |c| := by
  apply le_of_mul_le_mul_left _ ha
  rw [← abs_mul,he,abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg c)

theorem project (hv : 0 < height v) (he : area v x = area v y) :
    ((height (x-y)):ℤ) = |along v x - along v y| := by
  have hz : v.1 * (x.2-y.2) = v.2 * (x.1-y.1) := by
    unfold area at he
    linarith
  rw [height,Nat.cast_max,Int.natCast_natAbs,Int.natCast_natAbs,
    Prod.fst_sub,Prod.snd_sub]
  have hp : 0 < max |v.1| |v.2| := by
    simpa [height] using (Nat.cast_pos.mpr hv : 0 < (height v : ℤ))
  unfold along
  split
  next h => exact max_eq_left (collinear h (by omega) hz)
  next h => exact max_eq_right (collinear (le_of_not_ge h) (by omega) hz.symm)

theorem bin_close {a c : ℤ} (hb : 0 < b) (h : bin b 0 T a = bin b 0 T c) :
    |a-c| < (b : ℤ) := by
  simp only [bin,pow_zero,one_mul] at h
  have hp : 0 < (b:ℤ) := by omega
  have ha := Int.ediv_mul_le (a+T) hp.ne'
  have hc := Int.ediv_mul_le (c+T) hp.ne'
  have h₁ := Int.lt_ediv_add_one_mul_self (a+T) hp
  have h₂ := Int.lt_ediv_add_one_mul_self (c+T) hp
  rw [h] at ha h₁
  rw [abs_lt]
  constructor <;> linarith

variable {ι : Type*} {S : Finset ι} {w : ι → ℤ × ℤ}

/-- Distinct points on one line have separated projected coordinates. -/
theorem line_count (hq : 0 < q) (hv : 0 < height v)
    (hb : ∀ i ∈ S, height (w i) ≤ T)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → height v ≤ height (w i - w j))
    (hd : ∀ i ∈ S, (q : ℤ) ∣ area v (w i)) :
    #S ≤ (4*height v*T/q + 1) * (2*T/height v + 1) := by
  let m := height v
  let t := 2*m*T
  let I := Icc (0:ℤ) ((2*t/q : ℕ) : ℤ)
  let J := Icc (0:ℤ) ((2*T/m : ℕ) : ℤ)
  let f (i : ι) := (bin q 0 t (area v (w i)), bin m 0 T (along v (w i)))
  have hm : Set.MapsTo f S ↑(I ×ˢ J : Finset (ℤ × ℤ)) := by
    intro i hi
    apply mem_product.mpr
    exact ⟨by simpa [I,f,t,m] using bin_bounds (area_le (v := v) (hb i hi)) hq 0,
           by simpa [J,f,m] using bin_bounds (along_le v (hb i hi)) hv 0⟩
  have hj : Set.InjOn f S := by
    intro i hi j hj he
    obtain ⟨ha,hc⟩ := Prod.mk.inj he
    have heq : area v (w i) = area v (w j) :=
      bin_injective (by simpa using dvd_sub (hd i hi) (hd j hj)) ha
    by_contra hne
    have hl := hs i hi j hj hne
    have hu := bin_close hv hc
    rw [← project hv heq] at hu
    omega
  have hc (n : ℕ) : #(Icc (0:ℤ) (n:ℤ)) = n+1 := by rw [Int.card_Icc]; omega
  have hi : #I = 4*height v*T/q+1 := by
    simp only [I,t,m,show 2*(2*height v*T) = 4*height v*T by ring,hc]
  have hJ : #J = 2*T/height v+1 := hc _
  simpa only [card_product,hi,hJ] using card_le_card_of_injOn f hm hj

private theorem close_pair (h : 1 < #S) (w : ι → ℤ × ℤ) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → height (w i - w j) ≤ height (w a - w b) := by
  classical
  let F := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp h
  have hf : F.Nonempty := ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hij⟩⟩
  obtain ⟨⟨a,b⟩,hab,he⟩ := F.exists_min_image (fun p => height (w p.1 - w p.2)) hf
  obtain ⟨hx,hd⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  exact ⟨a,ha,b,hb,hd,fun x ex y ey hxy =>
    he (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨ex,ey⟩,hxy⟩)⟩

/-- A direction of minimal positive length gives a bound on the count. -/
theorem parallel_count (hq : 0 < q) (h : 1 < #S) (hi : Set.InjOn w S)
    (hb : ∀ i ∈ S, height (w i) ≤ T)
    (hd : ∀ i ∈ S, ∀ j ∈ S, (q:ℤ) ∣ area (w i) (w j)) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
      let d := height (w i - w j)
      0 < d ∧ d ≤ 2*T ∧ #S ≤ (4*d*T/q + 1) * (2*T/d + 1) := by
  obtain ⟨i,ei,j,ej,hn,hs⟩ := close_pair h w
  have hu : 0 < height (w i - w j) := by
    by_contra! hl
    have hz := height_le.mp hl
    simp only [Nat.cast_zero,abs_nonpos_iff] at hz
    exact hn (hi ei ej (sub_eq_zero.mp (Prod.ext hz.1 hz.2)))
  refine ⟨i,ei,j,ej,hn,hu,height_sub (hb i ei) (hb j ej),line_count hq hu hb hs ?_⟩
  intro a ha
  have e : area (w i - w j) (w a) = area (w i) (w a) - area (w j) (w a) := by
    simp only [area,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [e]
  exact dvd_sub (hd i ei a ha) (hd j ej a ha)

end DyadicPack
