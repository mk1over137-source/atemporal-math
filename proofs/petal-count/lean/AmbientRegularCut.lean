/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientEmbed

/-! # Linear cuts at two marked points of a circle

A point of the circle is labelled by the tangent of its half angle. The line
through two points has a signed height whose numerator factors over their
labels. Repeating a label gives the tangent line. -/

namespace PetalAmbient.CyclicTips
noncomputable section

/-- Stereographic parametrization with the leftmost point omitted. -/
def point (x : ℝ) : Plane := ((1 + x^2)⁻¹, (1 + x^2)⁻¹*x)

theorem point_circle (x : ℝ) : ((point x).1 - 1/2)^2 + (point x).2^2 = (1/2 : ℝ)^2 := by
  have hp : 0 < 1 + x^2 := by positivity
  simp only [point]
  field_simp
  ring

/-- Vertex at the given planar point and integer height. -/
def node (x : ℝ) (h : ℕ) : Space := ((1,h),point x)

/-- The displacement moves the entire vertical line over a point. -/
def shift (a b : ℝ) : Space := (0, point b - point a)

theorem node_shift (a b : ℝ) (h : ℕ) : node a h + shift a b = node b h := by
  simp [node, shift]

private def cut (a b : ℝ) : Space →ₗ[ℝ] ℝ where
  toFun z := z.1.1 - (1-a*b)*z.2.1 - (a+b)*z.2.2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

private def value (a b x : ℝ) : ℝ := (x-a)*(x-b)/(1+x^2)

private theorem cut_node (a b x : ℝ) (h : ℕ) : cut a b (node x h) = value a b x := by
  have hp : 0 < 1 + x^2 := by positivity
  simp [cut, value, node, point]
  field_simp
  ring

private theorem cut_shift (a b x y : ℝ) :
    cut x y (shift a b) = value x y b - value x y a := by
  rw [show shift a b = node b 0 - node a 0 by simp [node,shift], map_sub, cut_node, cut_node]

private theorem cut_slide (a b x y : ℝ) (k : ℝ)
    (h : -1 < k*(value x y b - value x y a)) :
    Slide (shift a b) (fun z => k * cut x y z) := by
  refine Slide.of_slope (continuous_const.mul (cut x y).continuous_of_finiteDimensional) ?_
    (show -(k*(value x y b - value x y a)) < 1 by linarith) ?_
  · intro r _ z
    simp [mul_left_comm k r]
  · intro z r
    simp [cut_shift]
    ring

private theorem tangent_nonneg (x y : ℝ) : 0 ≤ value x x y := by
  unfold value
  rw [← sq]
  positivity

private theorem tangent_pos {x y : ℝ} (hne : y ≠ x) : 0 < value x x y := by
  unfold value
  rw [← sq]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)

private theorem tangent_slide (a b x : ℝ) (ha : a ≠ x) (hb : b ≠ x) :
    Slide (shift a b) (fun z => (value x x a)⁻¹ * cut x x z) := by
  have hp := tangent_pos ha
  apply cut_slide
  rw [mul_sub,inv_mul_cancel₀ hp.ne']
  linarith [mul_pos (inv_pos.mpr hp) (tangent_pos hb)]

/-- Minimum of the normalized tangent distances. Its value on a segment
from the moving vertex to any fixed vertex is the moving vertex's weight. -/
theorem tangent_min (a b : ℝ) (S : Finset ℝ)
    (h : ∀ x ∈ S, a ≠ x ∧ b ≠ x) :
    ∃ f, Slide (shift a b) f ∧
      (∀ x ∈ S, ∀ h k : ℕ, ∀ s t : ℝ, 0 ≤ t →
        f (s • node a h + t • node x k) = s) ∧
      (∀ x ∈ S, ∀ i j : ℕ, ∀ s t : ℝ, f (s • node x i + t • node x j) ≤ 0) ∧
      ∀ x : ℝ, ∀ h k : ℕ, ∀ s t : ℝ, 0 ≤ t →
        s ≤ f (s • node a h + t • node x k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun z => z.1.1, Slide.of_slope (by fun_prop) ?_ zero_lt_one ?_, by simp, by simp, ?_⟩
    · intro r _ z
      rfl
    · intro z t
      simp [shift]
    · intro x h k s t ht
      simpa [node] using ht
  | @insert x S _ ih =>
    obtain ⟨ha,hb⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨f,hf,h₁,h₀,h₂⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    let g := fun z => (value x x a)⁻¹ * cut x x z
    have eq (y : ℝ) (i j : ℕ) (s t : ℝ) :
        g (s • node a i + t • node y j) = s + (value x x a)⁻¹ * (t * value x x y) := by
      simp only [g,map_add,map_smul,cut_node,smul_eq_mul]
      rw [mul_add,mul_left_comm _ s,inv_mul_cancel₀ (tangent_pos ha).ne',mul_one]
    have hl (y : ℝ) (i j : ℕ) (s t : ℝ) (ht : 0 ≤ t) :
        s ≤ g (s • node a i + t • node y j) := by
      rw [eq]
      exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (tangent_pos ha).le)
        (mul_nonneg ht (tangent_nonneg x y)))
    refine ⟨_,hf.minimum (tangent_slide a b x ha hb),?_,?_,fun y i j s t ht =>
      le_min (h₂ y i j s t ht) (hl y i j s t ht)⟩
    case refine_2 =>
      intro y hy i j s t
      rcases Finset.mem_insert.mp hy with rfl|hy
      · apply (min_le_right _ _).trans
        rw [map_add,map_smul,map_smul,cut_node,cut_node]
        simp [value]
      · exact (min_le_left _ _).trans (h₀ _ hy i j s t)
    intro y hy i j s t ht
    change min _ (g _) = _
    rcases Finset.mem_insert.mp hy with rfl|hy
    · rw [eq]
      simp [value, min_eq_right (h₂ y i j s t ht)]
    · rw [h₁ y hy i j s t ht, min_eq_left (hl y i j s t ht)]

private theorem bounded_below (a b : ℝ) (S : Finset ℝ)
    (h : ∀ x ∈ S, 0 < (x-a)*(x-b)) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, δ ≤ value a b x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert x S _ ih =>
    obtain ⟨δ,hδ,hp⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    have hx := div_pos (h x (Finset.mem_insert_self _ _)) (show 0 < 1+x^2 by positivity)
    refine ⟨min δ (value a b x), lt_min hδ hx, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hp y hy)

/-- A single cut isolates both moving tips from the fixed vertices.
The threshold is nonpositive on their entire positive hull. -/
theorem separating_cut (a b : ℝ) (S : Finset ℝ)
    (h : ∀ x ∈ S, 0 < (x-a)*(x-b)) :
    ∃ g, Slide (shift a b) g ∧
      (∀ i j : ℕ, ∀ s t : ℝ, g (s • node a i + t • node a j) = s+t) ∧
      (∀ x ∈ S, ∀ i j : ℕ, ∀ s t : ℝ, 0 ≤ t →
        g (s • node a i + t • node x j) ≤ s) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ i j : ℕ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        g (s • node x i + t • node y j) ≤ 0 := by
  obtain ⟨δ,hδ,hp⟩ := bounded_below a b S h
  let g := fun z : Space => z.1.1 - δ⁻¹ * cut a b z
  have hg : Slide (shift a b) g := by
    refine Slide.of_slope ((continuous_fst.comp continuous_fst).sub
      (continuous_const.mul (cut a b).continuous_of_finiteDimensional)) ?_ zero_lt_one ?_
    · intro r _ z
      simp [g,mul_sub, mul_left_comm δ⁻¹ r]
    · intro z r
      simp only [g, map_add, map_smul, cut_shift]
      simp [value,shift]
  have eq (x y : ℝ) (i j : ℕ) (s t : ℝ) :
      g (s • node x i + t • node y j) =
        s * (1 - δ⁻¹ * value a b x) + t * (1 - δ⁻¹ * value a b y) := by
    simp only [g,map_add,map_smul,cut_node,smul_eq_mul]
    simp [node]
    ring
  have h₀ (x : ℝ) (hx : x ∈ S) : 1 - δ⁻¹ * value a b x ≤ 0 := by
    have hl := mul_le_mul_of_nonneg_left (hp x hx) (inv_nonneg.mpr hδ.le)
    rw [inv_mul_cancel₀ hδ.ne'] at hl
    exact sub_nonpos.mpr hl
  have ha : value a b a = 0 := by simp [value]
  refine ⟨g,hg,?_,?_,?_⟩
  · intro i j s t
    simp [eq,ha]
  · intro x hx i j s t ht
    rw [eq,ha,mul_zero,sub_zero,mul_one]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (h₀ x hx))
  · intro x hx y hy i j s t hs ht
    rw [eq]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (h₀ x hx))
      (mul_nonpos_of_nonneg_of_nonpos ht (h₀ y hy))

end
end PetalAmbient.CyclicTips
