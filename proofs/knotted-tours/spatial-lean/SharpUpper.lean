/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import SharpGrid
import SharpSpatial

/-! # A uniform inverse-square bound for projected Hamiltonian tours -/

namespace SharpTour
open Equiv Finset EightTrials CassonGauss ExchangeMinor GaussFormula LinkParity PlaneNull
open scoped BigOperators
noncomputable section

/-- Conditional estimates for tours whose block sample passes the minor test. -/
def Filtered (r : ℕ) (α E : ℝ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {C : Cross (Fin n)}, Reciprocal C →
    ∀ (tie : Tie n), (∀ v, ∃ z : ℤ, tourSum C tie v = z) → ∀ u ω,
      α ≤ frequency C r ω → conditionalMass C tie u ω ≤ E / (n:ℝ)^2

private theorem uniformize {r : ℕ} (hr : 0 < r)
    (h : ∀ α : ℝ, 0 < α → ∃ E : ℝ, 0 < E ∧ Filtered r α E) :
    ∃ E : ℝ, 0 < E ∧ Upper E := by
  obtain ⟨E,hE,he⟩ := h _ (threshold_pos r)
  have hc := rate_pos hr
  let D := E + expCost (rate r) 2
  have hd : 0 < D := by unfold D expCost; positivity
  refine ⟨max D ((32*(r:ℝ))^2),lt_of_lt_of_le hd (le_max_left _ _),?_⟩
  intro n hn C hC hw p hi u
  have hx : 0 < (n:ℝ)^2 := by positivity
  by_cases hs : 32*r ≤ n
  · refine le_trans (average_bound p u hr hs hw hE.le (he hn hC p hi u)) ?_
    apply le_trans _ (div_le_div_of_nonneg_right (le_max_left _ _) hx.le)
    rw [le_div_iff₀ hx,add_mul,div_mul_cancel₀ _ hx.ne']
    exact add_le_add le_rfl (exp_weight hc (by positivity) _)
  apply le_trans (b := 1)
  · apply expect_le univ_nonempty
    intro _ _
    split <;> simp
  · rw [le_div_iff₀ hx,one_mul]
    have hs' : (n:ℝ) ≤ 32*r := by exact_mod_cast le_of_not_ge hs
    exact le_trans (by gcongr) (le_max_right _ _)

theorem upper : ∃ E : ℝ, 0 < E ∧ Upper E :=
  uniformize (r := 102400) (by decide) good

/-- The upper bound for polygonal edges in one projection, which the theorem chooses.
Triple points are not excluded in it. `StraightConway.any_frame` gives the bound in
every frame that is good for the corners. -/
theorem spatial :
    ∃ E : ℝ, 0 < E ∧ ∀ {n : ℕ}, 0 < n →
      ∀ (v : Fin n → Point) (g : Finset (Fin n) → List Side),
      Function.Injective v →
      (∀ i j, i ≠ j → Route (g {i,j}) (v i) (v j)) →
      (∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l},
        Disjoint e.image f.image) →
      ∃ F J p, Realizes v g F J ∧
        Travels (fun i => vertex (F.apply (v i))) (fun T => (g T).map F.render) J p ∧
        PathBounds E p := by
  obtain ⟨E,hE,h⟩ := upper
  exact ⟨E,hE,fun hn v g hv hp hd => spatial_upper h hn v g hv hp hd⟩

end
end SharpTour
