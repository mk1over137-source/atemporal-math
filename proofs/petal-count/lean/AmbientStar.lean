/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientUnion
import AmbientSlide

/-! # A straight star diagram in the affine chart u = 1

The last two coordinates are planar, the second coordinate is height.
Use rational points on a circle in strictly increasing circular order.
All sets include their nonnegative scalar multiples.
-/
namespace PetalAmbient
noncomputable section

/-- The scaling of the page's generator. -/
def weight (i : ℕ) : ℝ := 1 + (i : ℝ)^2

theorem weight_pos (i : ℕ) : 0 < weight i := by unfold weight; positivity

/-- Inscribed tips in rational coordinates. -/
def tip (i : ℕ) : Plane := (weight i)⁻¹ • dir i

theorem circle (i : ℕ) : ((tip i).1 - 1/2)^2 + (tip i).2 ^ 2 = (1/2 : ℝ)^2 := by
  have h := (weight_pos i).ne'
  change ((weight i)⁻¹ * 1 - 1/2)^2 + ((weight i)⁻¹ * i)^2 = (1/2 : ℝ)^2
  field_simp
  unfold weight
  ring

/-- A horizontal radius at height h. -/
def spoke (h i : ℕ) : Set Space :=
  {v | ∃ u s : ℝ, 0 ≤ s ∧ s ≤ u ∧ v = ((u,u*h),s • tip i)}

/-- Midpoint height of the connector between heights h and k. -/
def mid (h k : ℕ) : ℝ := ((h:ℝ)+k)/2

/-- The part of the vertical connector from its midpoint to height h. -/
def halfLink (h k i : ℕ) : Set Space :=
  {v | ∃ u s : ℝ, 0 ≤ s ∧ s ≤ u ∧
    v = ((u,s*h + (u-s)*mid h k),u • tip i)}

/-- The two halves of a vertical connector. -/
def link (h k i : ℕ) : Set Space := halfLink h k i ∪ halfLink k h i

/-- A straight horizontal chord between the tips. -/
def chord (h i j : ℕ) : Set Space :=
  {v | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ v = ((a+b,(a+b)*h), a • tip i + b • tip j)}

/-- A page coordinate vanishing on all other marked rays. -/
def gate (i : ℕ) (y : Plane) : ℝ :=
  weight i * max 0 (y.1 - |y.2 - i*y.1|)

theorem gate_cont (i : ℕ) : Continuous (gate i) := by unfold gate; fun_prop

theorem gate_hom (i : ℕ) (r : ℝ) (hr : 0 ≤ r) (y : Plane) :
    gate i (r • y) = r * gate i y := by
  have e : r*y.2 - i*(r*y.1) = r * (y.2 - i*y.1) := by ring
  simp only [gate, Prod.smul_fst,Prod.smul_snd,smul_eq_mul,e,abs_mul,abs_of_nonneg hr]
  rw [← mul_sub, mul_left_comm r, mul_max_of_nonneg _ _ hr, mul_zero]

theorem separated {i j : ℕ} (h : j ≠ i) : 1 ≤ |(j:ℝ)-i| := by
  rcases h.lt_or_gt with l|l
  · exact le_abs.mpr (.inr (by have : (j:ℝ)+1 ≤ i := by exact_mod_cast l
                               linarith))
  · exact le_abs.mpr (.inl (by have : (i:ℝ)+1 ≤ j := by exact_mod_cast l
                               linarith))

theorem gate_tip (i : ℕ) : gate i (tip i) = 1 := by
  rw [tip,gate_hom i _ (inv_nonneg.mpr (weight_pos i).le)]
  simp [gate,dir,(weight_pos i).ne']

theorem gate_off {i j : ℕ} (h : j ≠ i) : gate i (tip j) = 0 := by
  rw [tip,gate_hom i _ (inv_nonneg.mpr (weight_pos j).le)]
  have l := sub_nonpos.mpr (separated h)
  simp [gate,dir,max_eq_left l]

theorem edge_tip (i h : ℕ) : edge h i =
    {v | ∃ u s : ℝ, 0 ≤ u ∧ 0 ≤ s ∧ v = ((u,u*h),s • tip i)} := by
  ext v
  have hp := weight_pos i
  constructor
  · rintro ⟨u,s,hu,hs,rfl⟩
    refine ⟨u,s*weight i,hu,mul_nonneg hs hp.le,?_⟩
    rw [tip,smul_smul,mul_inv_cancel_right₀ hp.ne']
    simp [dir]
  · rintro ⟨u,s,hu,hs,rfl⟩
    refine ⟨u,s*(weight i)⁻¹,hu,mul_nonneg hs (inv_nonneg.mpr hp.le),?_⟩
    rw [tip,smul_smul]
    simp [dir]

end
end PetalAmbient
