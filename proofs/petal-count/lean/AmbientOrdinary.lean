/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientDiagram

/-! # The unknot event for the ordinary straight star in the unit three-sphere

Use the open hemisphere with homogeneous coordinate u positive. Divide
by u to obtain a point of the affine three-space u = 1. The remaining
coordinates are height and the two planar coordinates. The origin of
the cone never belongs to the spherical diagram.
-/
namespace PetalAmbient
open PetalGrid PetalArc PetalCyclic Finset
noncomputable section

variable {n : ℕ} (w : Equiv.Perm (Fin (2*n+1)))

private theorem link_scale {a b i : ℕ} (r : ℝ) (hr : 0 < r) :
    ∀ x ∈ halfLink a b i, r • x ∈ halfLink a b i := by
  rintro _ ⟨u,s,hs,l,rfl⟩
  refine ⟨r*u,r*s,mul_nonneg hr.le hs,mul_le_mul_of_nonneg_left l hr.le,?_⟩
  rw [Prod.smul_mk,smul_smul,Prod.smul_mk,smul_eq_mul,smul_eq_mul]
  simp only [mul_add,← mul_assoc,mul_sub,sub_mul]

private theorem cone (r : ℝ) (hr : 0 < r) : ∀ x ∈ diagram w, r • x ∈ diagram w := by
  intro x hx
  rcases hx with h|h
  · obtain ⟨i,a,b,ha,hb,rfl⟩ := Set.mem_iUnion.mp h
    left
    apply Set.mem_iUnion.mpr
    refine ⟨i,r*a,r*b,mul_nonneg hr.le ha,mul_nonneg hr.le hb,?_⟩
    rw [Prod.smul_mk,smul_add,smul_smul,smul_smul,Prod.smul_mk,smul_eq_mul,
      smul_eq_mul,← mul_assoc,mul_add]
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact .inr (Set.mem_iUnion.mpr ⟨i,hi.imp (link_scale r hr x) (link_scale r hr x)⟩)

private theorem link_pos {a b i : ℕ} {v : Space} (h : v ∈ halfLink a b i)
    (hn : v ≠ 0) : 0 < v.1.1 := by
  obtain ⟨u,s,hs,l,rfl⟩ := h
  change 0 < u
  by_contra! hh
  have hu : u = 0 := by linarith
  have h' : s = 0 := by linarith
  exact hn (by simp [hu,h'])

private theorem chart_pos {v : Space} (h : v ∈ diagram w) (hn : v ≠ 0) :
    0 < v.1.1 := by
  rcases h with h|h
  · obtain ⟨i,a,b,ha,hb,rfl⟩ := Set.mem_iUnion.mp h
    change 0 < a+b
    by_contra! hh
    have h₁ : a = 0 := by linarith
    have h₂ : b = 0 := by linarith
    exact hn (by simp [h₁,h₂])
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact hi.elim (fun k => link_pos k hn) (fun k => link_pos k hn)

/-- Straight chords at the assigned heights and full vertical connectors
at their endpoints, in the chart obtained by dividing by coordinate zero. -/
def star : Set Sphere := if n = 0 then greatCircle else
  {x | 0 < x.val 0 ∧ (x.val 0)⁻¹ • axes x.val ∈ diagram w}

theorem spherical_diagram (hn : n ≠ 0) : star w = onSphere (diagram w) := by
  rw [star,ite_eq_right hn]
  ext x
  change (0 < x.val 0 ∧ _ ∈ _) ↔ axes x.val ∈ diagram w
  constructor
  · rintro ⟨h,hx⟩
    have hm := cone w _ h _ hx
    rwa [smul_inv_smul₀ h.ne'] at hm
  · intro h
    have hne : axes x.val ≠ 0 := by
      apply (map_ne_zero_iff axes axes.injective).mpr
      have hx := x.property
      rw [Metric.mem_sphere,dist_zero_right] at hx
      exact norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
    have hp : 0 < x.val 0 := chart_pos w h hne
    exact ⟨hp,cone w _ (inv_pos.mpr hp) _ h⟩

/-- No invariance or topological identification hypothesis is required. -/
theorem star_certified (hw : Certified w) : AmbientIsotopic (star w) greatCircle := by
  by_cases hn : n = 0
  · simpa only [star,knot,ite_eq_left hn] using certified_unknot hw
  have h := reduce (ranks_injective w true) (page_injective n) (page_valid n) hw
    (by rw [card_univ,Fintype.card_fin]; omega)
  rw [spherical_diagram w hn,← onSphere_standard]
  exact ((to_diagram w hn).symm.trans h).onSphere (cone w)

theorem star_unknot (h : Cancellable w) : AmbientIsotopic (star w) greatCircle :=
  star_certified w (certificate h)

theorem star_probability (n : ℕ) :
    (F (2*n+1) : ℝ) / (2*n+1).factorial ≤
      probability (2*n+1) (fun w => AmbientIsotopic (star w) greatCircle) :=
  probability_lower _ _ star_certified

end
end PetalAmbient
