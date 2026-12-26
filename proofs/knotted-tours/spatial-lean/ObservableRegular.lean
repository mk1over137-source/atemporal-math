/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import ObservableValue
import LatticeMixVertex

/-! # Avoiding triple crossings with a fixed camera

Condition on all vertices except one endpoint of the third side.
The forbidden line through its partner and the intersection of the first
two lines lifts to a null plane. The proof works even when the vertex
law is singular with respect to volume.
-/

open MeasureTheory PlaneNull

namespace TourObservable

noncomputable section

variable {n : ℕ} {μ : Measure Point}

/-- No equal encounter coordinates on a line cut by two other lines
with all six endpoints distinct. -/
def Separate (x : Fin n → Point) : Prop :=
  ∀ i j k l p q, [i,j,k,l,p,q].Nodup →
    cut (x i,x j) (x k,x l) ≠ cut (x i,x j) (x p,x q)

/-- Generic position in the fixed first-two-coordinates projection. -/
structure Regular (x : Fin n → Point) : Prop where
  space : GeneralPosition x
  projected : Projected x
  separate : Separate x

private def through (e f : Segment) (p : Point) : ℝ :=
  (slope e * (cut e f - e.1 0) + e.1 1 - p 1) / (cut e f - p 0)

private theorem through_meas (i j k l p : Fin n) :
    Measurable (fun x : Fin n → Point => through (x i,x j) (x k,x l) (x p)) := by
  have hc (a : Fin n) (b : Fin 3) : Measurable (fun x : Fin n → Point => x a b) :=
    (coord_measurable b).comp (measurable_pi_apply a)
  have hs := ((hc j 1).sub (hc i 1)).div ((hc j 0).sub (hc i 0))
  have he (a b : Fin n) : Measurable (fun x : Fin n → Point => (x a,x b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have ht := cut_meas (he i j) (he k l)
  exact (((hs.mul (ht.sub (hc i 0))).add (hc i 1)).sub (hc p 1)).div (ht.sub (hc p 0))

private theorem miss_line (h : PlanesNull μ) (m : ℝ) (p : Point) :
    ∀ᵐ q ∂μ, q 1 - m * q 0 ≠ p 1 - m * p 0 := by
  let f := EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 3) 1 - m • EuclideanSpace.projₗ 0
  have hf : f ≠ 0 := by
    intro e
    have hv : f (WithLp.toLp 2 ![0,1,0]) = 1 := by
      change (1 : ℝ) - m * 0 = 1
      ring
    simp [e] at hv
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact h f hf (f p)

private theorem miss_random_line [SigmaFinite μ] (h : PlanesNull μ)
    (p : Fin n) {m : (Fin n → Point) → ℝ} (hm : Measurable m) :
    ∀ᵐ z ∂μ.prod (Measure.pi fun _ : Fin n => μ),
      z.1 1 - m z.2 * z.1 0 ≠ z.2 p 1 - m z.2 * z.2 p 0 := by
  have good : MeasurableSet {z : Point × (Fin n → Point) |
      z.1 1 - m z.2 * z.1 0 ≠ z.2 p 1 - m z.2 * z.2 p 0} := by
    have ha (i : Fin 3) : Measurable (fun z : Point × (Fin n → Point) => z.1 i) :=
      (coord_measurable i).comp measurable_fst
    have hb (i : Fin 3) : Measurable (fun z : Point × (Fin n → Point) => z.2 p i) :=
      (coord_measurable i).comp ((measurable_pi_apply p).comp measurable_snd)
    have hs : Measurable (fun z : Point × (Fin n → Point) => m z.2) :=
      hm.comp measurable_snd
    exact (measurableSet_eq_fun ((ha 1).sub (hs.mul (ha 0)))
      ((hb 1).sub (hs.mul (hb 0)))).compl
  apply (Measure.ae_prod_iff_ae_ae good).mpr
  apply (Measure.ae_ae_comm (p := fun (q : Point) (x : Fin n → Point) =>
    q 1 - m x * q 0 ≠ x p 1 - m x * x p 0) good).mpr
  exact ae_of_all _ fun x => miss_line h (m x) (x p)

private theorem avoid_through [SigmaFinite μ] (h : PlanesNull μ) (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ i j k l p q, [i,j,k,l,p,q].Nodup →
      let m := through (x i,x j) (x k,x l) (x p)
      x q 1 - m * x q 0 ≠ x p 1 - m * x p 0 := by
  cases n with
  | zero => exact ae_of_all _ fun _ i => i.elim0
  | succ n =>
    have he : ∀ᵐ x ∂Measure.pi (fun _ : Fin (n+1) => μ),
        ∀ q : Fin (n+1), ∀ i j k l p : Fin n,
        let y := x ∘ q.succAbove
        let m := through (y i,y j) (y k,y l) (y p)
        x q 1 - m * x q 0 ≠ y p 1 - m * y p 0 := by
      simp only [ae_all_iff]
      intro q i j k l p
      have hs := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) q).quasiMeasurePreserving.ae
        (miss_random_line h p (through_meas i j k l p))
      exact hs
    filter_upwards [he] with x hx i j k l p q hn
    simp at hn
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq (show i ≠ q by grind)
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq (show j ≠ q by grind)
    obtain ⟨c,rfl⟩ := Fin.exists_succAbove_eq (show k ≠ q by grind)
    obtain ⟨d,rfl⟩ := Fin.exists_succAbove_eq (show l ≠ q by grind)
    obtain ⟨e,rfl⟩ := Fin.exists_succAbove_eq (show p ≠ q by grind)
    exact hx q a b c d e

private theorem through_eq {e f : Segment} {p q : Point}
    (hne : slope e ≠ slope (p,q))
    (hoff : p 1 ≠ slope e * (p 0 - e.1 0) + e.1 1)
    (he : cut e f = cut e (p,q)) : through e f p = slope (p,q) := by
  have eq := (eq_div_iff (sub_ne_zero.mpr hne)).mp he
  change cut e f * (slope e - slope (p,q)) =
    (p 1 - slope (p,q) * p 0) - (e.1 1 - slope e * e.1 0) at eq
  have hcut : cut e f ≠ p 0 := by
    intro hx
    rw [hx] at eq
    apply hoff
    linarith
  apply (div_eq_iff (sub_ne_zero.mpr hcut)).mpr
  linarith

/-- Almost surely the fixed projection is regular simultaneously for every
edge in the entire complete graph, hence also for every choice of tour. -/
theorem ae_regular [IsProbabilityMeasure μ] (h : PlanesNull μ) (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), Regular x := by
  filter_upwards [h.ae_generalPosition (Fin n),h.ae_projected n,avoid_through h n] with x hg hp ha
  refine ⟨hg,hp,?_⟩
  intro i j k l p q hn eq
  have he := ha i j k l p q hn
  simp at hn
  have nd : [i,j,p,q].Nodup := by simp; grind
  have hs := hp.nonparallel i j p q nd
  have hb := hp.off i j i p (by grind) (by grind) (by grind)
  have ht := through_eq (e := (x i,x j)) hs hb eq
  have hx : x q 0 ≠ x p 0 := hp.distinct.ne (by grind)
  apply he
  rw [ht]
  unfold PlaneNull.slope
  linarith [div_mul_cancel₀ (x q 1 - x p 1) (sub_ne_zero.mpr hx)]

end
end TourObservable
