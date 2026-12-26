/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import GraphDense
import GraphHat
import GraphTransport
import GraphShift
import RunFrame
import RunRandom

/-! # A single isotopy to regular diagrams for every straight embedding -/
open PlaneNull TourObservable LatticeLimit
namespace StraightTour
noncomputable section
variable {n : ℕ} {x : Fin n → Point}

/-- The perturbation may be chosen in any neighborhood of the original vertices. -/
theorem general_transport (hn : 2 ≤ n) (hx : Embedded x)
    {U : Set (Fin n → Point)} (hu : U ∈ nhds x) :
    ∃ y ∈ U, Transport x y ∧ GeneralPosition y := by
  choose K g hg hs using hat hn hx
  have hh : Hats x g := hs
  have hev := small_shift x K g hg
  obtain ⟨y,hy,hyu,M,hf,hb,h₀,h₁⟩ :=
    (general_dense n).inter_nhds_nonempty (Filter.inter_mem hu hev)
  exact ⟨y,hyu,⟨M,hf,hb,h₀,hh.vertices hn h₁,hh.edges hn h₁⟩,hy⟩

/-- The initial vertices need not be in general position. The whole graph
is transported by the same ambient isotopy. -/
theorem regularize (hn : 2 ≤ n) (hx : Embedded x) :
    ∃ y, Transport x y ∧ Regular y := by
  obtain ⟨_,_,h,hg⟩ := general_transport hn hx Filter.univ_mem
  obtain ⟨z,k,hz⟩ := regular_transport hg
  exact ⟨z,h.trans k,hz⟩

/-- Two-sided bounds for the based signed diagram statistic in a single
regular representative of each straight complete graph. -/
theorem embedded_headline :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ x : Fin n → Point, Embedded x →
      ∃ y, Transport x y ∧ Regular y ∧ Bounds c C n (tourLaw arrows y) := by
  obtain ⟨c,C,hc,hC,h⟩ := headline
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn x hx
  obtain ⟨y,ht,hr⟩ := regularize hn hx
  exact ⟨y,ht,hr,(h n (by omega)).1 y hr.space hr.projected⟩

end
end StraightTour
