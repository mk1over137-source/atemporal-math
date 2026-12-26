/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientStar

/-! # Circular order of the tips and the affine vertical segments -/
namespace PetalAmbient

/-- The inscribed tips are strictly counterclockwise in increasing label order. -/
theorem tip_order {i j k : ℕ} (h : i < j) (g : j < k) :
    0 < ((tip j).1 - (tip i).1) * ((tip k).2 - (tip i).2) -
      ((tip k).1 - (tip i).1) * ((tip j).2 - (tip i).2) := by
  have hi := weight_pos i
  have hj := weight_pos j
  have hk := weight_pos k
  have h₁ : (0:ℝ) < j - (i:ℝ) := sub_pos.mpr (by exact_mod_cast h)
  have h₂ : (0:ℝ) < k - (j:ℝ) := sub_pos.mpr (by exact_mod_cast g)
  have h₃ : (0:ℝ) < k - (i:ℝ) := by linarith
  convert div_pos (mul_pos (mul_pos h₁ h₃) h₂) (mul_pos (mul_pos hi hj) hk) using 1
  simp [tip,dir]
  field_simp
  unfold weight
  ring

/-- The two half segments form exactly the straight vertical connector. -/
theorem full_link (h k i : ℕ) :
    link h k i = {v | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      v = ((a+b,a*h+b*k),(a+b) • tip i)} := by
  ext v
  constructor
  · rintro (⟨u,s,hs,l,rfl⟩|⟨u,s,hs,l,rfl⟩)
    · refine ⟨(u+s)/2,(u-s)/2,by linarith,by linarith,?_⟩
      rw [show (u+s)/2 + (u-s)/2 = u by ring]
      exact Prod.ext (Prod.ext rfl (by dsimp [mid]; ring)) rfl
    · refine ⟨(u-s)/2,(u+s)/2,by linarith,by linarith,?_⟩
      rw [show (u-s)/2 + (u+s)/2 = u by ring]
      exact Prod.ext (Prod.ext rfl (by dsimp [mid]; ring)) rfl
  · rintro ⟨a,b,ha,hb,rfl⟩
    rcases le_total a b with l|l
    · refine .inr ⟨a+b,b-a,by linarith,by linarith,?_⟩
      exact Prod.ext (Prod.ext rfl (by dsimp [mid]; ring)) rfl
    · refine .inl ⟨a+b,a-b,by linarith,by linarith,?_⟩
      exact Prod.ext (Prod.ext rfl (by dsimp [mid]; ring)) rfl

end PetalAmbient
