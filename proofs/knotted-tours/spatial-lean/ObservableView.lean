/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import ObservableRegular

/-! # Open conditions for the projected drawing

The slice of a projection family selected for the whole complete graph
must be stable under changes of the labelling. Distinct abscissas,
avoidance of vertex-line coincidences and separation of triple crossings
have this property and persist on an open neighbourhood.
-/

open PlaneNull Filter Topology

namespace TourObservable

noncomputable section

variable {n : ℕ} {x : Fin n → Point}

/-- The conditions tested in the projection plane. -/
def Clear (x : Fin n → Point) : Prop := Projected x ∧ Separate x

theorem Clear.relabel (hc : Clear x) (ω : Equiv.Perm (Fin n)) : Clear (x ∘ ω) := by
  refine ⟨⟨hc.1.distinct.comp ω.injective,?_⟩,?_⟩
  · intro i j k l hi hj hk
    exact hc.1.off (ω i) (ω j) (ω k) (ω l) (ω.injective.ne hi) (ω.injective.ne hj)
      (ω.injective.ne hk)
  intro i j k l p q hn
  exact hc.2 _ _ _ _ _ _ (hn.map ω.injective)

theorem relabel_iff (x : Fin n → Point) (ω : Equiv.Perm (Fin n)) :
    Clear (x ∘ ω) ↔ Clear x := by
  refine ⟨fun h => ?_, fun h => h.relabel ω⟩
  have he : (x ∘ ω) ∘ ω.symm = x := by ext i; simp
  exact he ▸ h.relabel ω.symm

private theorem coord_at (x : Fin n → Point) (i : Fin n) (j : Fin 3) :
    ContinuousAt (fun y : Fin n → Point => y i j) x :=
  ((EuclideanSpace.proj j).continuous.comp (continuous_apply i)).continuousAt

private theorem slope_at (hp : Projected x) (i j : Fin n) :
    ContinuousAt (fun y => slope (y i,y j)) x := by
  by_cases he : i = j
  · subst j
    simp [PlaneNull.slope,continuousAt_const]
  exact ((coord_at x j 1).sub (coord_at x i 1)).div₀
    ((coord_at x j 0).sub (coord_at x i 0)) (sub_ne_zero.mpr (hp.distinct.ne (Ne.symm he)))

private theorem cut_at (hp : Projected x) {i j k l : Fin n} (hn : [i,j,k,l].Nodup) :
    ContinuousAt (fun y => cut (y i,y j) (y k,y l)) x := by
  have hb (u v : Fin n) : ContinuousAt (fun y => intercept (y u,y v)) x :=
    (coord_at x u 1).sub ((slope_at hp u v).mul (coord_at x u 0))
  exact ((hb k l).sub (hb i j)).div₀ ((slope_at hp i j).sub (slope_at hp k l))
    (sub_ne_zero.mpr (hp.nonparallel i j k l hn))

private theorem distinct_near {f g : (Fin n → Point) → ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : f x ≠ g x) :
    ∀ᶠ y in 𝓝 x, f y ≠ g y := by
  filter_upwards [(hf.sub hg).eventually_ne (sub_ne_zero.mpr h)] with y hy
  exact sub_ne_zero.mp hy

private theorem projected_near (hp : Projected x) : ∀ᶠ y in 𝓝 x, Projected y := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → y i 0 ≠ y j 0 := by
    simp only [eventually_all]
    intro i j h
    exact distinct_near (coord_at x i 0) (coord_at x j 0) (hp.distinct.ne h)
  have hf : ∀ᶠ y in 𝓝 x, ∀ i j k l, l ≠ i → l ≠ j → l ≠ k →
      y l 1 ≠ slope (y i,y j) * (y l 0 - y k 0) + y k 1 := by
    simp only [eventually_all]
    intro i j k l hi hj hk
    apply distinct_near (coord_at x l 1) _ (hp.off i j k l hi hj hk)
    exact ((slope_at hp i j).mul ((coord_at x l 0).sub (coord_at x k 0))).add (coord_at x k 1)
  filter_upwards [he,hf] with y h₁ h₂
  exact ⟨fun i j h => by_contra fun hn => h₁ i j hn h,h₂⟩

theorem clear_open : IsOpen {x : Fin n → Point | Clear x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have he : ∀ᶠ y in 𝓝 x, Separate y := by
    simp only [Separate,eventually_all]
    intro i j k l p q hn
    have hl : [i,j,k,l].Nodup := by simp at hn ⊢; grind
    have hr : [i,j,p,q].Nodup := by simp at hn ⊢; grind
    exact distinct_near (cut_at hx.1 hl) (cut_at hx.1 hr) (hx.2 i j k l p q hn)
  exact (projected_near hx.1).and he

end
end TourObservable
