/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import ObservableCross
import GaussBridge

/-! # The signed two-arrow sum as a measurable integer statistic

The Borel representative is defined even on degenerate configurations.
On a regular projection it agrees on the entire permutation orbit with
the existing count. All visits, including repeated edge indices, are tested
in exactly the same order as in the based Gauss diagram.
-/

open PlaneNull EightTrials Equiv CassonGauss

namespace TourObservable

noncomputable section

variable {n : ℕ}

/-- Signed contribution from two directed overcrossings. -/
def contribution (i : Tuple n) (q : Fin 4 → Segment) : ℤ :=
  hitPair i (event (q 2) (q 0)) (event (q 1) (q 3))

/-- The ordered tour through the input points, closed up at the end. -/
def arrows (x : Fin n → Point) : ℤ :=
  ∑ i : Tuple n, contribution i (fun k =>
    (x (edge 1 (i k)).1, x (edge 1 (i k)).2))

variable {X : Type*} [MeasurableSpace X] {e f : X → Segment}

private theorem slope_meas (he : Measurable e) : Measurable (fun x => slope (e x)) :=
  (((coord_measurable 1).comp he.snd).sub ((coord_measurable 1).comp he.fst)).div
    (((coord_measurable 0).comp he.snd).sub ((coord_measurable 0).comp he.fst))

private theorem intercept_meas (he : Measurable e) :
    Measurable (fun x => intercept (e x)) :=
  ((coord_measurable 1).comp he.fst).sub
    ((slope_meas he).mul ((coord_measurable 0).comp he.fst))

theorem cut_meas (he : Measurable e) (hf : Measurable f) :
    Measurable (fun x => cut (e x) (f x)) :=
  ((intercept_meas hf).sub (intercept_meas he)).div ((slope_meas he).sub (slope_meas hf))

private theorem stamp_meas (he : Measurable e) {t : X → ℝ} (ht : Measurable t) :
    Measurable (fun x => stamp (e x) (t x)) :=
  Measurable.ite (measurableSet_lt ((coord_measurable 0).comp he.fst)
    ((coord_measurable 0).comp he.snd)) ht ht.neg

private theorem signed_meas (he : Measurable e) (hf : Measurable f) :
    Measurable (fun x => signed (e x) (f x)) := by
  simpa only [Function.comp_apply,Int.floor_intCast] using
    (signed_measurable.comp (he.prodMk hf)).floor

private theorem lex_meas (i j : Fin n) {t u : X → ℝ} (ht : Measurable t) (hu : Measurable u) :
    MeasurableSet {x | toLex (i,(toLex (0,t x) : Time)) <
      toLex (j,(toLex (0,u x) : Time))} := by
  simp only [Prod.Lex.toLex_lt_toLex,lt_self_iff_false,true_and,false_or,
    Set.ofPred_or,Set.ofPred_and]
  exact (MeasurableSet.const _).union
    ((MeasurableSet.const _).inter (measurableSet_lt ht hu))

theorem contribution_meas (i : Tuple n) {q : X → Fin 4 → Segment}
    (hq : ∀ j, Measurable (fun x => q x j)) :
    Measurable (fun x => contribution i (q x)) := by
  have hx := cut_meas (hq 2) (hq 0)
  have hy := cut_meas (hq 1) (hq 3)
  have h₁ := lex_meas (i 0) (i 1) (stamp_meas (hq 0) hx) (stamp_meas (hq 1) hy)
  have h₂ := lex_meas (i 1) (i 2) (stamp_meas (hq 1) hy) (stamp_meas (hq 2) hx)
  have h₃ := lex_meas (i 2) (i 3) (stamp_meas (hq 2) hx) (stamp_meas (hq 3) hy)
  unfold contribution hitPair
  apply Measurable.ite _ _ measurable_const
  · exact h₁.inter (h₂.inter h₃)
  exact (signed_meas (hq 2) (hq 0)).mul (signed_meas (hq 1) (hq 3))

theorem measurable_arrows : Measurable (arrows (n := n)) := by
  unfold arrows
  apply Finset.measurable_fun_sum
  intro i _
  exact contribution_meas i (fun _ => (measurable_pi_apply _).prodMk (measurable_pi_apply _))

private theorem tie_value {x : Fin n → Point} (hp : Projected x) (i : Tuple n)
    (e : Fin 4 → Fin n × Fin n) :
    tie (straight x) i e = contribution i (fun k => (x (e k).1, x (e k).2)) := by
  have a := straight_hits hp (e 2).1 (e 2).2 (e 0).1 (e 0).2
  have b := straight_hits hp (e 1).1 (e 1).2 (e 3).1 (e 3).2
  rcases a with ⟨a,h⟩|a
  · simp [tie,a,contribution,hitPair,h]
  rcases b with ⟨b,h⟩|b
  · simp [tie,a,b,contribution,hitPair,h]
  simp [tie,a,b,contribution]

/-- On a projected configuration every reordering agrees with the based
two-arrow sum, with the same orientation and the same visit order. -/
theorem reorder {x : Fin n → Point} (hp : Projected x) (ω : Perm (Fin n)) :
    arrows (x ∘ ω) = gauss (straight x) ω := by
  unfold arrows gauss
  apply Finset.sum_congr rfl
  intro i _
  exact (tie_value hp i (edge ω ∘ i)).symm

theorem diagram_value {x : Fin n → Point} (hp : Projected x) (ω : Perm (Fin n)) :
    GaussFormula.value (GaussFormula.diagram (straight x) ω) = arrows (x ∘ ω) :=
  (GaussFormula.value_diagram _ _).trans (reorder hp ω).symm

end
end TourObservable
