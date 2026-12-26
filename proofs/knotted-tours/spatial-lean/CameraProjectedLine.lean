/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import ObservableCamera

/-! # Avoiding projected parallel lines by an arbitrarily small shear

After fixing the abscissas, a depth shear in the second coordinate
separates all lines required by the projected-position test. -/

namespace TourObservable

open PlaneNull Filter Topology
noncomputable section

variable {n : ℕ} {x : Fin n → Point}

/-- The three labels used to describe the forbidden affine combination
may repeat. Only the last vertex has to be new. -/
theorem directions_ne (hg : GeneralPosition x) {i j k l : Fin n}
    (hi : l ≠ i) (hj : l ≠ j) (hk : l ≠ k) (u : ℝ) :
    x l ≠ u • (x j - x i) + x k := by
  let s : Finset (Fin n) := {i,j,k,l}
  have hs : AffineIndepOn ℝ x (s : Set (Fin n)) := by
    let e := (Fintype.equivFin ↥s).symm
    apply (affineIndependent_subtypeVal_iff ℝ).mp
    apply (affineIndependent_equiv e).mp
    have hc : Fintype.card ↥s ≤ 4 := by
      rw [Fintype.card_coe]
      exact Finset.card_le_four
    exact hg _ hc (Subtype.val ∘ e) (Subtype.val_injective.comp e.injective)
  let A := affineSpan ℝ (x '' ((s : Set _) \ {l}))
  have hm (a : Fin n) (ha : a ∈ s) (hne : l ≠ a) : x a ∈ A :=
    subset_affineSpan _ _ ⟨a,⟨ha,hne.symm⟩,rfl⟩
  intro e
  apply hs.notMem_affineSpan_sdiff (i := l) (by simp [s])
  rw [e]
  have hv := AffineSubspace.vsub_mem_direction (hm j (by simp [s]) hj) (hm i (by simp [s]) hi)
  exact AffineSubspace.vadd_mem_of_mem_direction (A.direction.smul_mem u hv)
    (hm k (by simp [s]) hk)

/-- A single forbidden value can be avoided in any punctured neighborhood. -/
private theorem avoid_single (a b : ℝ) : ∀ᶠ c in 𝓝[≠] a, c ≠ b := by
  by_cases h : a = b
  · subst b
    exact self_mem_nhdsWithin
  exact eventually_ne_nhdsWithin h

private theorem shear_near (t a b c d : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, a + s*b = c + s*d → a = c ∧ b = d := by
  filter_upwards [avoid_single t ((c-a)/(b-d))] with s hs
  intro he
  by_cases h : b = d
  · rw [h] at he
    exact ⟨add_right_cancel he,h⟩
  exact (hs ((eq_div_iff (sub_ne_zero.mpr h)).mpr (by linarith))).elim

/-- The first coordinates after the first two shears. -/
def abscissas (x : Fin n → Point) (a b : ℝ) (i : Fin n) : ℝ :=
  x i 0 + a * x i 1 + b * x i 2

theorem abscissas_near (hz : Function.Injective (fun i => x i 2)) (a b₀ : ℝ) :
    ∀ᶠ b in 𝓝[≠] b₀, Function.Injective (abscissas x a b) := by
  unfold Function.Injective
  simp only [eventually_all]
  intro i j
  filter_upwards [shear_near b₀ (x i 0 + a * x i 1) (x i 2)
    (x j 0 + a * x j 1) (x j 2)] with b hb
  exact fun he => hz (hb he).2

private theorem avoid_one (hg : GeneralPosition x)
    (hz : Function.Injective (fun i => x i 2)) {a b : ℝ}
    (hx : Function.Injective (abscissas x a b)) (c₀ : ℝ) (i j k l : Fin n)
    (hi : l ≠ i) (hj : l ≠ j) (hk : l ≠ k) :
    ∀ᶠ c in 𝓝[≠] c₀, let y := view ![a,b,c] x
      y l 1 ≠ slope (y i,y j) * (y l 0 - y k 0) + y k 1 := by
  let X := abscissas x a b
  let u := (X l - X k)/(X j - X i)
  filter_upwards [shear_near c₀ (x l 1) (x l 2)
    (u * (x j 1 - x i 1) + x k 1) (u * (x j 2 - x i 2) + x k 2)] with c hc
  dsimp only
  intro e
  change x l 1 + c * x l 2 =
    ((x j 1 + c*x j 2) - (x i 1 + c*x i 2))/(X j - X i) * (X l - X k) +
      (x k 1 + c*x k 2) at e
  obtain ⟨hy,hd⟩ := hc (e.trans (by unfold u; ring))
  by_cases h : i = j
  · subst j
    simp only [sub_self,mul_zero,zero_add] at hd
    exact hk (hz hd)
  have he : X l = u * (X j - X i) + X k := by
    rw [show u * (X j - X i) = X l - X k from div_mul_cancel₀ _
      (sub_ne_zero.mpr (hx.ne (Ne.symm h)))]
    ring
  apply directions_ne (view_generalPosition hg ![a,b,0]) hi hj hk u
  ext m
  fin_cases m
  · exact he
  · simpa [view,LinkParity.Frame.apply] using hy
  · exact hd

/-- Once the abscissas are distinct, all remaining tests hold throughout
a punctured neighborhood of any prescribed last shear. -/
theorem projected_near_last (hg : GeneralPosition x)
    (hz : Function.Injective (fun i => x i 2)) {a b : ℝ}
    (hx : Function.Injective (abscissas x a b)) (c₀ : ℝ) :
    ∀ᶠ c in 𝓝[≠] c₀, PlaneNull.Projected (view ![a,b,c] x) := by
  have h : ∀ᶠ c in 𝓝[≠] c₀, ∀ i j k l, l ≠ i → l ≠ j → l ≠ k →
      let y := view ![a,b,c] x
      y l 1 ≠ slope (y i,y j) * (y l 0 - y k 0) + y k 1 := by
    simp only [eventually_all]
    exact avoid_one hg hz hx c₀
  exact h.mono fun _ hc => ⟨hx,hc⟩

end
end TourObservable
