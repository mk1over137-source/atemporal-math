/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two-page polygon is ambient isotopic to the reference circle

In each factor first center the slopes by a shear. A second shear involving
absolute value sends the two resulting rays to opposite halves of the axis.
Taking the product moves the whole square to the coordinate two-plane.
-/

namespace PetalAmbient

noncomputable section
/-- The composition of the two shears in one real plane. -/
private def flatten (m d : ℝ) (t : unitInterval) : Plane ≃ₜ Plane where
  toFun z := (z.1 - t * (|z.2 - t * m * z.1| / d), z.2 - t * m * z.1)
  invFun z := (z.1 + t * (|z.2| / d), z.2 + t * m * (z.1 + t * (|z.2| / d)))
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem flatten_apply (m d : ℝ) (t : unitInterval) (z : Plane) :
    flatten m d t z = (z.1 - t * (|z.2 - t * m * z.1| / d), z.2 - t * m * z.1) := rfl

private theorem flatten_inv (m d : ℝ) (t : unitInterval) (z : Plane) :
    (flatten m d t).symm z =
      (z.1 + t * (|z.2| / d), z.2 + t * m * (z.1 + t * (|z.2| / d))) := rfl

private theorem flatten_smul (m d : ℝ) (t : unitInterval) (r : ℝ) (hr : 0 ≤ r) (z : Plane) :
    flatten m d t (r • z) = r • flatten m d t z := by
  change (r * z.1 - t * (|r * z.2 - t * m * (r * z.1)| / d),
    r * z.2 - t * m * (r * z.1)) =
    (r * (z.1 - t * (|z.2 - t * m * z.1| / d)), r * (z.2 - t * m * z.1))
  rw [show r * z.2 - t * m * (r * z.1) = r * (z.2 - t * m * z.1) by ring,
    abs_mul, abs_of_nonneg hr]
  congr 1
  ring

/-- Apply independent plane motions in the two factors. -/
private def squareMotion (m d n e : ℝ) : Motion where
  map t := (flatten m d t).prodCongr (flatten n e t)
  cont := by
    change Continuous (fun z : unitInterval × Space =>
      (flatten m d z.1 z.2.1, flatten n e z.1 z.2.2))
    simp only [flatten_apply]
    fun_prop
  invCont := by
    change Continuous (fun z : unitInterval × Space =>
      ((flatten m d z.1).symm z.2.1, (flatten n e z.1).symm z.2.2))
    simp only [flatten_inv]
    fun_prop
  start z := by
    change (flatten m d 0 z.1, flatten n e 0 z.2) = z
    simp [flatten]
  hom t r hr z := Prod.ext (flatten_smul m d t r hr z.1) (flatten_smul n e t r hr z.2)

private theorem flatten_axis {a b : ℕ} (hab : a ≠ b) (x y : ℝ) :
    (flatten ((a+b)/2) (|(a:ℝ)-b|/2) 1 (x,y)).1 = 0 ↔
      0 ≤ x ∧ (y = x * a ∨ y = x * b) := by
  have h : 0 < |(a:ℝ)-b|/2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hab)))
  change x - 1 * (|y - 1 * (((a : ℝ) + b)/2) * x| / (|(a:ℝ)-b|/2)) = 0 ↔ _
  rw [one_mul, one_mul, sub_eq_zero, eq_div_iff h.ne']
  have aux (hx : 0 ≤ x) : x * (|(a:ℝ)-b|/2) = |x * (((a:ℝ)-b)/2)| := by
    rw [abs_mul, abs_of_nonneg hx, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor
  · intro e
    have hx : 0 ≤ x := nonneg_of_mul_nonneg_left (e.ge.trans' (abs_nonneg _)) h
    refine ⟨hx, ?_⟩
    rw [aux hx, abs_eq_abs] at e
    rcases e with e₁ | e₁
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  · rintro ⟨hx,e⟩
    rw [aux hx, abs_eq_abs]
    rcases e with rfl | rfl
    · exact .inl (by ring)
    · exact .inr (by ring)

private theorem axis_ray {a b : ℕ} (hab : a ≠ b) (z : Plane) :
    (flatten ((a+b)/2) (|(a:ℝ)-b|/2) 1 z).1 = 0 ↔
      ∃ i : ℕ, (i = a ∨ i = b) ∧ ∃ r : ℝ, 0 ≤ r ∧ z = r • dir i := by
  obtain ⟨x,y⟩ := z
  rw [flatten_axis hab]
  constructor
  · rintro ⟨hx,eq|eq⟩
    · exact ⟨a,.inl rfl,x,hx,by simp [dir,eq]⟩
    · exact ⟨b,.inr rfl,x,hx,by simp [dir,eq]⟩
  · rintro ⟨i,hi,r,hr,h⟩
    simp [dir] at h
    rcases hi with rfl | rfl <;> simp [h.1,h.2,hr]

private theorem square_iff {a b p q : ℕ} (hab : a ≠ b) (hpq : p ≠ q) (z : Space) :
    (squareMotion ((a+b)/2) (|(a:ℝ)-b|/2) ((p+q)/2) (|(p:ℝ)-q|/2)).map 1 z ∈ standard ↔
      z ∈ carrier {(a,p),(a,q),(b,q),(b,p)} := by
  change ((flatten ((a+b)/2) (|(a:ℝ)-b|/2) 1 z.1).1 = 0 ∧
    (flatten ((p+q)/2) (|(p:ℝ)-q|/2) 1 z.2).1 = 0) ↔ _
  rw [axis_ray hab, axis_ray hpq]
  constructor
  · rintro ⟨⟨i,hi,r,hr,h₁⟩,⟨j,hj,s,hs,h₂⟩⟩
    refine ⟨i,j,?_,r,s,hr,hs,Prod.ext h₁ h₂⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp
  · rintro ⟨i,j,h,r,s,hr,hs,rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    exact ⟨⟨i,by tauto,r,hr,rfl⟩, ⟨j,by tauto,s,hs,rfl⟩⟩

/-- The four incidences of any two distinct binding and page directions
give a polygon ambient isotopic to the standard circle after normalization. -/
theorem square (a b p q : ℕ) (hab : a ≠ b) (hpq : p ≠ q) :
    Moves (carrier {(a,p),(a,q),(b,q),(b,p)}) standard := by
  let H := squareMotion ((a+b)/2) (|(a:ℝ)-b|/2) ((p+q)/2) (|(p:ℝ)-q|/2)
  refine ⟨H, Set.ext fun z => ?_⟩
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (square_iff hab hpq w).mpr hw
  · intro hz
    obtain ⟨w,rfl⟩ := (H.map 1).surjective z
    exact ⟨w,(square_iff hab hpq w).mp hz,rfl⟩

end
end PetalAmbient
