/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import PlaneNullCross
import EightTrialsTie

/-! # Deterministic timestamps for straight crossings

The explicit affine abscissa replaces the existential witness in a hit.
On a regular projection, the entire list of hits of two straight sides
is recovered from the abscissa and the signed weight. The statement
allows repeated endpoints and does not require distinct input edges.
-/

open PlaneNull LinkParity EightTrials

namespace TourObservable

noncomputable section

/-- Two endpoints in the direction of travel. -/
abbrev Segment := Point × Point

/-- Projected line intercept, totalized by real division. -/
def intercept (e : Segment) : ℝ := e.1 1 - slope e * e.1 0

/-- Abscissa of the projected intersection for nonparallel sides. -/
def cut (e f : Segment) : ℝ := (intercept f - intercept e) / (slope e - slope f)

/-- Timestamp within a straight edge, in traversal order. -/
def stamp (e : Segment) (t : ℝ) := if e.1 0 < e.2 0 then t else -t

/-- A zero weight is used for a missing hit. -/
def event (e f : Segment) : Hit :=
  ⟨toLex (0,stamp e (cut e f)), toLex (0,stamp f (cut e f)), signed e f⟩

private theorem meet_coordinate (e f : Segment) (he : e.1 0 ≠ e.2 0) (hf : f.1 0 ≠ f.2 0)
    (hs : slope e ≠ slope f) (t : ℝ) :
    ((piece e he).atX t).y = ((piece f hf).atX t).y ↔ t = cut e f := by
  change slope e * t + intercept e = slope f * t + intercept f ↔ t = _
  rw [cut,eq_div_iff (sub_ne_zero.mpr hs)]
  constructor <;> intro h <;> linarith

private theorem side_of_equal_line {n : ℕ} {x : Fin n → Point} (hp : PlaneNull.Projected x)
    {i j k : Fin n} (h : x k 1 = slope (x i,x j) * x k 0 + intercept (x i,x j)) :
    k = i ∨ k = j := by
  by_contra! hn
  apply hp.off i j i k hn.1 hn.2 hn.1
  rw [h]
  simp only [intercept]
  ring

private theorem crossing_nonparallel {n : ℕ} {x : Fin n → Point} (hp : PlaneNull.Projected x)
    {i j k l : Fin n} (h : x i 0 ≠ x j 0) (g : x k 0 ≠ x l 0)
    (ho : (piece (x i,x j) h).Over (piece (x k,x l) g)) :
    slope (x i,x j) ≠ slope (x k,x l) := by
  intro eq
  obtain ⟨t,_,hy,hz⟩ := ho
  have same (u : ℝ) : ((piece (x i,x j) h).atX u).y =
      ((piece (x k,x l) g).atX u).y := by
    change slope (x i,x j) * u + intercept (x i,x j) =
      slope (x k,x l) * u + intercept (x k,x l)
    change slope (x i,x j) * t + intercept (x i,x j) =
      slope (x k,x l) * t + intercept (x k,x l) at hy
    rw [eq] at hy ⊢
    exact congrArg (_ + ·) (add_left_cancel hy)
  have ha := same (x i 0)
  have hb := same (x j 0)
  rw [(endpoints h).1] at ha
  rw [(endpoints h).2] at hb
  have hi : i = k ∨ i = l := side_of_equal_line hp ha
  have hj : j = k ∨ j = l := side_of_equal_line hp hb
  have hij : i ≠ j := fun e => h (congrArg (fun r => x r 0) e)
  have u : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by grind
  rcases u with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (lt_irrefl _ hz)
  rw [piece_symm h] at hz
  exact lt_irrefl _ hz

private theorem signed_of_cross {e f : Segment} (he : e.1 0 ≠ e.2 0)
    (hf : f.1 0 ≠ f.2 0) (hs : slope e ≠ slope f)
    (ho : (piece e he).Over (piece f hf)) :
    signed e f = (if e.1 0 < e.2 0 then 1 else -1) *
      ((if f.1 0 < f.2 0 then 1 else -1) * signedOver (piece e he) (piece f hf)) := by
  obtain ⟨t,ht,hy,hz⟩ := ho
  obtain rfl := (meet_coordinate e f he hf hs t).mp hy
  unfold signed signedOver
  rw [ite_eq_left ⟨⟨he,hf,hs⟩,ht.1,ht.2,hz⟩,
    ite_eq_left (show (piece e he).Over (piece f hf) from ⟨_,ht,hy,hz⟩),mul_assoc]
  rfl

private theorem signed_of_absent {e f : Segment} (he : e.1 0 ≠ e.2 0)
    (hf : f.1 0 ≠ f.2 0) (ho : ¬ (piece e he).Over (piece f hf)) :
    signed e f = 0 := by
  unfold signed
  apply ite_eq_right
  rintro ⟨⟨_,_,hs⟩,hl,hr,hz⟩
  exact ho ⟨cut e f,⟨hl,hr⟩,(meet_coordinate e f he hf hs _).mpr rfl,hz⟩

/-- Every directed edge pair contributes either nothing or its
single explicit event. This includes the two orientations of one edge. -/
theorem straight_hits {n : ℕ} {x : Fin n → Point} (hp : PlaneNull.Projected x)
    (i j k l : Fin n) :
    let a := hits (straight x i j) (straight x k l)
    let e := event (x i,x j) (x k,x l)
    (a = [] ∧ e.weight = 0) ∨ a = [e] := by
  dsimp only
  by_cases h : x i 0 ≠ x j 0
  · by_cases g : x k 0 ≠ x l 0
    · rw [straight,straight,dite_eq_left h,dite_eq_left g]
      simp only [hits,List.zipIdx_singleton,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,meet]
      by_cases ho : (piece (x i,x j) h).Over (piece (x k,x l) g)
      · right
        rw [dite_eq_left ho]
        have hs := crossing_nonparallel hp h g ho
        have hc := (meet_coordinate _ _ h g hs _).mp ho.choose_spec.2.1
        simp only [visit,hc,stepSign,decide_eq_true_eq,event,stamp,signed_of_cross h g hs ho]
      exact .inl ⟨dite_eq_right ho,signed_of_absent h g ho⟩
    left
    refine ⟨by simp [hits,straight,g],?_⟩
    simp only [event,signed]
    exact ite_eq_right (fun hn => g hn.1.2.1)
  left
  refine ⟨by simp [hits,straight,h],?_⟩
  simp only [event,signed]
  exact ite_eq_right (fun hn => h hn.1.1)

end
end TourObservable
