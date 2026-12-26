/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import CameraProjectedLine

/-! # The open dense family of camera parameters with projected general position -/

namespace TourObservable

open PlaneNull Filter Topology
noncomputable section

variable {n : ℕ} {x : Fin n → Point}

/-- The second coordinate of this camera is independent of the initial
first coordinate. Pairs with the same last two coordinates therefore
obstruct every camera, as witnessed by the repeated-index test. -/
theorem projected_obstruction (i j : Fin n) (h : i ≠ j)
    (hy : x i 1 = x j 1) (hz : x i 2 = x j 2) (t : Parameters) :
    ¬ PlaneNull.Projected (view t x) := by
  intro hp
  apply hp.off j j j i h h h
  simp [view,LinkParity.Frame.apply,PlaneNull.slope,hy,hz]

/-- After separating the depths one can obtain all projected-position
conditions by arbitrarily small changes in the last two parameters. -/
theorem projected_dense (hg : GeneralPosition x) (hz : Function.Injective (fun i => x i 2)) :
    Dense {t : Parameters | PlaneNull.Projected (view t x)} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨t,ht⟩
  have hb : Continuous (fun b : ℝ => (![t 0,b,t 2] : Parameters)) := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop
  have ht' : ![t 0,t 1,t 2] ∈ U := by
    rwa [show ![t 0,t 1,t 2] = t by funext j; fin_cases j <;> rfl]
  have hu : ∀ᶠ b in 𝓝[≠] (t 1), ![t 0,b,t 2] ∈ U :=
    (hb.continuousAt.tendsto.eventually (hU.eventually_mem ht')).filter_mono nhdsWithin_le_nhds
  obtain ⟨b,hb',hb₀⟩ := (hu.and (abscissas_near hz (t 0) (t 1))).exists
  have hc : Continuous (fun c : ℝ => (![t 0,b,c] : Parameters)) := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop
  have hv : ∀ᶠ c in 𝓝[≠] (t 2), ![t 0,b,c] ∈ U :=
    (hc.continuousAt.tendsto.eventually (hU.eventually_mem hb')).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,hc',hc₀⟩ := (hv.and (projected_near_last hg hz hb₀ (t 2))).exists
  exact ⟨![t 0,b,c],hc',hc₀⟩

private theorem coord_cont (x : Fin n → Point) (i : Fin n) (j : Fin 3) :
    Continuous (fun t : Parameters => view t x i j) := by
  fin_cases j <;> simp [view,LinkParity.Frame.apply] <;> fun_prop

private theorem slope_cont {t : Parameters} (h : Projected (view t x)) (i j : Fin n) :
    ContinuousAt (fun s => slope (view s x i,view s x j)) t := by
  by_cases he : i = j
  · subst j
    simp [PlaneNull.slope,continuousAt_const]
  exact ((coord_cont x j 1).sub (coord_cont x i 1)).continuousAt.div₀
    ((coord_cont x j 0).sub (coord_cont x i 0)).continuousAt
    (sub_ne_zero.mpr (h.distinct.ne (Ne.symm he)))

theorem projected_open (x : Fin n → Point) :
    IsOpen {t : Parameters | PlaneNull.Projected (view t x)} := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  have hx : ∀ᶠ s in 𝓝 t, ∀ i j, i ≠ j → view s x i 0 ≠ view s x j 0 := by
    simp only [eventually_all]
    intro i j hij
    exact (((coord_cont x i 0).sub (coord_cont x j 0)).continuousAt.eventually_ne
      (sub_ne_zero.mpr (ht.distinct.ne hij))).mono fun _ he => sub_ne_zero.mp he
  have hy : ∀ᶠ s in 𝓝 t, ∀ i j k l, l ≠ i → l ≠ j → l ≠ k →
      view s x l 1 ≠ slope (view s x i,view s x j) *
        (view s x l 0 - view s x k 0) + view s x k 1 := by
    simp only [eventually_all]
    intro i j k l hi hj hk
    have hc := ((slope_cont ht i j).mul ((coord_cont x l 0).sub
      (coord_cont x k 0)).continuousAt).add (coord_cont x k 1).continuousAt
    exact (((coord_cont x l 1).continuousAt.sub hc).eventually_ne
      (sub_ne_zero.mpr (ht.off i j k l hi hj hk))).mono fun _ he => sub_ne_zero.mp he
  filter_upwards [hx,hy] with s h₁ h₂
  exact ⟨fun i j he => by_contra fun hn => h₁ i j hn he,h₂⟩

end
end TourObservable
