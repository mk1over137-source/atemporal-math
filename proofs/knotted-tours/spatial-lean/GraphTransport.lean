/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import CameraMotion
import PolygonMotion

/-! # Simultaneous ambient transport of every edge of a complete graph -/
open PlaneNull PolygonMotion TourObservable
namespace StraightTour
noncomputable section
variable {n : ℕ} {x y z : Fin n → Point}

/-- The same isotopy transports all vertices and edges, so the choice of
the Hamiltonian cycle can be made after the motion. -/
def Transport (x y : Fin n → Point) : Prop :=
  ∃ M : unitInterval → Point ≃ₜ Point,
    Continuous (fun p : unitInterval × Point => M p.1 p.2) ∧
    Continuous (fun p : unitInterval × Point => (M p.1).symm p.2) ∧
    (∀ p, M 0 p = p) ∧ (∀ i, M 1 (x i) = y i) ∧
    ∀ i j, M 1 '' segment ℝ (x i) (x j) = segment ℝ (y i) (y j)

theorem Transport.trans (h : Transport x y) (k : Transport y z) :
    Transport x z := by
  obtain ⟨f,hf,hb,h₀,h₁,he⟩ := h
  obtain ⟨g,kg,kb,k₀,k₁,ke⟩ := k
  refine ⟨fun t => (f t).trans (g t),kg.comp (continuous_fst.prodMk hf),
    hb.comp (continuous_fst.prodMk kb),?_,?_,?_⟩
  · intro p
    exact (congrArg (g 0) (h₀ p)).trans (k₀ p)
  · intro i
    exact (congrArg (g 1) (h₁ i)).trans (k₁ i)
  intro i j
  change (fun p => g 1 (f 1 p)) '' _ = _
  rw [← Set.image_image (f := ⇑(f 1)) (g := ⇑(g 1)),he,ke]

theorem regular_transport (hg : GeneralPosition x) : ∃ z, Transport x z ∧ Regular z := by
  obtain ⟨M,hf,hb,h₀,hr,hs⟩ := regular_isotopy hg
  exact ⟨M 1 ∘ x,⟨M,hf,hb,h₀,fun _ => rfl,fun i j => hs 1 (x i) (x j)⟩,hr⟩

/-- A family of scalar functions that recover each barycentric coordinate
on the union of the straight edges. -/
def Hats (x : Fin n → Point) (g : Fin n → Point → ℝ) : Prop :=
  ∀ i j k : Fin n, j ≠ k → ∀ s ∈ Set.Icc (0:ℝ) 1,
    g i (seg (x j) (x k) s) = (if i = j then 1-s else 0) + (if i = k then s else 0)

variable {g : Fin n → Point → ℝ} {F : Point → Point}

theorem Hats.line (h : Hats x g)
    (hf : ∀ p, F p = p + ∑ i, g i p • (y i - x i))
    (j k : Fin n) (hne : j ≠ k) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    F (seg (x j) (x k) s) = seg (y j) (y k) s := by
  rw [hf]
  simp only [fun i => h i j k hne s hs,add_smul,ite_smul,zero_smul,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [seg,sub_smul,smul_sub,one_smul]
  abel

theorem Hats.vertices (h : Hats x g) (hn : 2 ≤ n)
    (hf : ∀ p, F p = p + ∑ i, g i p • (y i - x i)) (i : Fin n) : F (x i) = y i := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hj⟩ := exists_ne i
  simpa [seg] using h.line hf i j hj.symm 0 ⟨le_rfl,zero_le_one⟩

theorem Hats.edges (h : Hats x g) (hn : 2 ≤ n)
    (hf : ∀ p, F p = p + ∑ i, g i p • (y i - x i)) (i j : Fin n) :
    F '' segment ℝ (x i) (x j) = segment ℝ (y i) (y j) := by
  by_cases hij : i = j
  · subst j
    simp [h.vertices hn hf]
  rw [segment_eq_image',segment_eq_image',Set.image_image]
  exact Set.image_congr (h.line hf i j hij)

end
end StraightTour
