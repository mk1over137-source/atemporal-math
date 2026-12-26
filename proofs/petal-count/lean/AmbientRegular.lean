/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientRegularStar

/-! # Equally spaced tips of the regular star

Choose angles symmetric about the positive horizontal axis. Since the number
of vertices is odd, the omitted point of the stereographic chart never occurs.
The stars use the circle of radius one half and centre (one half, zero). -/

namespace PetalAmbient.CyclicTips
open PetalArc PetalCyclic Real Topology
noncomputable section

variable {n : ℕ}

/-- Convert any half angle in the open tangent chart to planar coordinates. -/
theorem angular_point {θ : ℝ} (h : θ ∈ Set.Ioo (-(π/2)) (π/2)) :
    point (tan θ) = ((1 + cos (2*θ))/2, sin (2*θ)/2) := by
  have hc := (cos_pos_of_mem_Ioo h).ne'
  have he : (1 + tan θ ^ 2)⁻¹ = cos θ ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [tan_eq_sin_div_cos]
    field_simp
    linarith [sin_sq_add_cos_sq θ]
  rw [point,he,tan_eq_sin_div_cos,cos_two_mul,sin_two_mul]
  apply Prod.ext <;> dsimp
  · ring
  · field_simp

/-- The half angles are centred at zero. -/
def halfAngle (i : Fin (2*n+1)) : ℝ := ((i.val:ℝ)-n)*π/(2*n+1)

/-- Stereographic coordinates of the regular polygon. -/
def regularLabels (i : Fin (2*n+1)) : ℝ := tan (halfAngle i)

theorem half_angle_range (i : Fin (2*n+1)) :
    halfAngle i ∈ Set.Ioo (-(π/2)) (π/2) := by
  have hd : 0 < 2*(n:ℝ)+1 := by positivity
  have hi : (i.val:ℝ) ≤ 2*n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold halfAngle
  constructor
  · rw [lt_div_iff₀ hd]
    linarith [pi_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) pi_pos.le]
  · rw [div_lt_iff₀ hd]
    linarith [pi_pos,mul_le_mul_of_nonneg_right hi pi_pos.le]

theorem regular_strict (n : ℕ) : StrictMono (regularLabels (n := n)) := by
  intro i j hij
  apply strictMonoOn_tan (half_angle_range i) (half_angle_range j)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (sub_lt_sub_right (Nat.cast_lt.mpr hij) _) pi_pos) (by positivity)

/-- Exact Euclidean coordinates of the tip with label i. -/
theorem regular_point (i : Fin (2*n+1)) :
    point (regularLabels i) = ((1 + cos (2*halfAngle i))/2, sin (2*halfAngle i)/2) :=
  angular_point (half_angle_range i)

/-- Constant angular spacing, including the wrap from the last tip to the first. -/
theorem regular_spacing (i : Fin (2*n+1)) :
    2*halfAngle (i+1) + (if i = Fin.last (2*n) then 2*π else 0) =
      2*halfAngle i + 2*π/(2*n+1) := by
  have hd : 0 < 2*(n:ℝ)+1 := by positivity
  unfold halfAngle
  rw [Fin.val_add_one]
  split
  · subst i
    rw [Fin.val_last]
    push_cast
    field_simp
    ring
  · push_cast
    field_simp
    ring

/-- Straight star with equally spaced tips and vertical connectors in the
Euclidean unit three-sphere. At size one use the reference great circle. -/
def regularStar (w : Equiv.Perm (Fin (2*n+1))) : Set Sphere :=
  orderedStar w regularLabels

theorem regular_isotopy (w : Equiv.Perm (Fin (2*n+1))) :
    AmbientIsotopic (star w) (regularStar w) :=
  ordered_isotopy w (regular_strict n)

theorem regular_embedding (w : Equiv.Perm (Fin (2*n+1))) :
    ∃ f : Circle → Sphere, IsEmbedding f ∧ Set.range f = regularStar w :=
  ordered_embedding w (regular_strict n)

/-- The cancellation implication with genuinely equally spaced tips. -/
theorem regular_unknot {w : Equiv.Perm (Fin (2*n+1))} (hw : Cancellable w) :
    AmbientIsotopic (regularStar w) greatCircle :=
  ordered_unknot w (regular_strict n) hw

theorem regular_probability (n : ℕ) :
    (F (2*n+1) : ℝ) / (2*n+1).factorial ≤
      probability (2*n+1) (fun w => AmbientIsotopic (regularStar w) greatCircle) :=
  ordered_probability (regular_strict n)

end
end PetalAmbient.CyclicTips
