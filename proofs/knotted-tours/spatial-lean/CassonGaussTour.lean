/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import CassonGaussFour
import EightTrialsTie

/-! # Finite anti-concentration for the based two-arrow count on spatial tours

The statistic here is the explicit signed Gauss sum. This argument does
not assume a topological exchange identity, a lower bound on trial
probabilities or a degree bound.
-/

namespace CassonGauss

open Finset Equiv EightTrials LinkParity PlaneNull FiniteAtoms MixedWalsh
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- Count interleaved pairs of directed crossings in a based tour, with
their signs. Four visits may occupy fewer than four tour edges. -/
def gauss (p : Fin n → Fin n → List Step) (ω : Perm (Fin n)) : ℤ :=
  ∑ i : Tuple n, tie p i (edge ω ∘ i)

private theorem calculated {p : Fin n → Fin n → List Step} {C : Cross (Fin n)}
    (h : ∀ {i : Tuple n}, StrictMono i → ∀ e : Fin 4 → Fin n × Fin n,
      tie p i e = C (e 2).1 (e 2).2 (e 0).1 (e 0).2 *
        C (e 1).1 (e 1).2 (e 3).1 (e 3).2) :
    (fun ω => (gauss p ω : ℝ)) = tourSum C (tie p) := by
  funext ω
  rw [gauss, Int.cast_sum, tourSum, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hm : Monotone i
  · rw [ite_eq_left hm, score]
    split
    · next hi => rw [h hi, Int.cast_mul]
    · rfl
  · rw [ite_eq_right hm, tie_nonmono hm, Int.cast_zero]

/-- The two estimates of the earlier finite proposition and the strict lower bound
for the complement of any fixed fibre. -/
def Estimates (A : Perm (Fin n) → ℝ) : Prop :=
  tail (n/8) / 16 ≤ 1 - pStar A ∧ pStar A ^ 2 ≤ 1032696 / (5 * n) ∧
    (16 ≤ n → ∀ u : ℝ, 1/840 < 1 - mass A u)

theorem Estimates.of_expansion (hn : 0 < n) {A : Perm (Fin n) → ℝ} {C : Cross (Fin n)}
    {D : Fin n → Fin n → ZMod 2} {W : Finset (Fin n) → Fin n → ZMod 2}
    {P : TriangleRank.Link (Fin n)} (hd : Diagram D W P) (hs : Signed C P) (hr : Reciprocal C)
    (h : Expansion C A) : Estimates A := by
  obtain ⟨h₁,h₂⟩ := h.finite hn hd hs hr
  exact ⟨h₁,h₂,fun h₁₆ => h.away h₁₆ hd hs hr⟩

theorem straight_estimates (hn : 0 < n) (x : Fin n → Point)
    (hx : Function.Injective (fun i => x i 0)) (hy : Projected x) (hz : GeneralPosition x) :
    Estimates (fun ω => (gauss (straight x) ω : ℝ)) := by
  obtain ⟨_,_,_,hd,hs,hr⟩ := euclidean x hx hy hz
  apply Estimates.of_expansion hn hd hs hr
  rw [calculated (C := oriented x) (fun h => straight_strict h x)]
  exact expansion _ _

/-- A single projection and set of traversals for the entire graph.
The only separation condition is on independent edges. -/
theorem spatial_estimates (hn : 0 < n) (v : Fin n → Point) (g : Finset (Fin n) → List Side)
    (hv : Function.Injective v)
    (hp : ∀ i j, i ≠ j → Route (g {i,j}) (v i) (v j))
    (hd : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l},
      Disjoint e.image f.image) :
    ∃ F J p, Realizes v g F J ∧
      Travels (fun i => vertex (F.apply (v i))) (fun T => (g T).map F.render) J p ∧
      Estimates (fun ω => (gauss p ω : ℝ)) := by
  obtain ⟨F,J,_,_,_,h,hD,hS,hR⟩ := spatial_input v g hv hp hd
  obtain ⟨p,ht⟩ := travels_exists h.oriented
  refine ⟨F,J,p,h,ht,Estimates.of_expansion hn hD hS hR ?_⟩
  rw [calculated (C := pathCross J) (tie_strict ht)]
  exact expansion _ _

end
end CassonGauss
