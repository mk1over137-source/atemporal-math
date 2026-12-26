/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import SamplingOverlap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Concentration of successful subsets by their covariance sum -/

namespace BlockSampling
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {N d : ℕ} {Ω : Type*}

/-- Number of index sets on which the property holds, as a real variable. -/
def successes (d : ℕ) (E : Finset (Fin N) → Set Ω) (ω : Ω) : ℝ :=
  ∑ s ∈ choices N d, (E s).indicator (1 : Ω → ℝ) ω

open scoped Classical in
theorem successes_eq (E : Finset (Fin N) → Set Ω) (ω : Ω) :
    successes d E ω = ((choices N d).filter (fun s => ω ∈ E s)).card := by
  simp only [successes,Set.indicator_apply,Pi.one_apply]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private def centered (μ : Measure Ω) (s : Set Ω) (ω : Ω) : ℝ :=
  s.indicator 1 ω - μ.real s

omit [IsProbabilityMeasure μ] in
private theorem centered_mul {s t : Set Ω} :
    (fun ω => centered μ s ω * centered μ t ω) = fun ω =>
      (s ∩ t).indicator (1 : Ω → ℝ) ω - s.indicator 1 ω * μ.real t -
        t.indicator 1 ω * μ.real s + μ.real s * μ.real t := by
  funext ω
  by_cases hs : ω ∈ s <;> by_cases ht : ω ∈ t <;> simp [centered,hs,ht] <;> ring

private theorem centered_moment {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Integrable (fun ω => centered μ s ω * centered μ t ω) μ ∧
      (∫ ω, centered μ s ω * centered μ t ω ∂μ) = μ.real (s ∩ t) - μ.real s * μ.real t := by
  have ind (A : Set Ω) (hA : MeasurableSet A) : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hA
  have hu := ind _ (hs.inter ht)
  have ha := (ind s hs).mul_const (μ.real t)
  have hb := (ind t ht).mul_const (μ.real s)
  have hc := integrable_const (μ := μ) (μ.real s * μ.real t)
  rw [centered_mul]
  refine ⟨((hu.sub' ha).sub' hb).add hc, ?_⟩
  rw [integral_add ((hu.sub' ha).sub' hb) hc, integral_sub (hu.sub' ha) hb,
    integral_sub hu ha, integral_mul_const, integral_mul_const,
    integral_indicator_one hs, integral_indicator_one ht, integral_indicator_one (hs.inter ht)]
  simp
  ring

private theorem variance_sum {E : Finset (Fin N) → Set Ω}
    (hm : ∀ i ∈ choices N d, MeasurableSet (E i)) :
    Integrable (fun ω => (∑ i ∈ choices N d, centered μ (E i) ω)^2) μ ∧
      (∫ ω, (∑ i ∈ choices N d, centered μ (E i) ω)^2 ∂μ) =
        ∑ i ∈ choices N d, ∑ j ∈ choices N d,
          (μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j)) := by
  have hi (i) (h : i ∈ choices N d) (j) (g : j ∈ choices N d) :=
    (centered_moment (μ := μ) (hm _ h) (hm _ g)).1
  have hr (i) (h : i ∈ choices N d) := integrable_finsetSum _ (hi i h)
  simp only [sq,sum_mul]
  simp only [mul_sum]
  refine ⟨integrable_finsetSum _ hr, ?_⟩
  rw [integral_finsetSum _ hr]
  refine sum_congr rfl fun i h => ?_
  rw [integral_finsetSum _ (hi i h)]
  exact sum_congr rfl fun j g => (centered_moment (hm i h) (hm j g)).2

private theorem weighted_bound {E : Finset (Fin N) → Set Ω} {ρ : ℝ}
    (hm : ∀ s ∈ choices N d, MeasurableSet (E s)) (hρ : 0 ≤ ρ)
    (hl : ∀ s ∈ choices N d, ρ ≤ μ.real (E s)) :
    μ.real {ω | successes d E ω < ρ/2 * N.choose d} * (ρ/2 * N.choose d)^2 ≤
      ∑ i ∈ choices N d, ∑ j ∈ choices N d,
        (μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j)) := by
  have hm' : Measurable (successes d E) :=
    Finset.measurable_sum _ fun s h => measurable_const.indicator (hm s h)
  have hb := measurableSet_lt hm' (measurable_const (a := ρ/2 * N.choose d))
  have he : ρ * N.choose d ≤ ∑ i ∈ choices N d, μ.real (E i) := by
    have h := sum_le_sum (f := fun _ => ρ) hl
    rwa [sum_const,nsmul_eq_mul,choices_card,mul_comm] at h
  obtain ⟨hi,eq⟩ := variance_sum (μ := μ) hm
  rw [← eq,← smul_eq_mul,← integral_indicator_const _ hb]
  apply integral_mono ((integrable_const _).indicator hb) hi
  intro ω
  rw [Set.indicator_apply]
  split
  · rename_i hs
    change successes d E ω < ρ/2 * N.choose d at hs
    dsimp only
    rw [← neg_sq (∑ i ∈ choices N d, centered μ (E i) ω)]
    apply pow_le_pow_left₀ (by positivity)
    simp only [successes, centered,sum_sub_distrib] at hs ⊢
    linarith
  · exact sq_nonneg _

private theorem covariance_sum {E : Finset (Fin N) → Set Ω} {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i ∈ choices N d, ∀ j ∈ choices N d, Disjoint i j →
      μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j) ≤ δ) :
    (∑ i ∈ choices N d, ∑ j ∈ choices N d,
      (μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j))) ≤
      (N.choose d : ℝ)^2 * (δ + (d:ℝ)^2/N) := by
  have h (i) (hi : i ∈ choices N d) (j) (hj : j ∈ choices N d) :
      μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j) ≤
        δ + if Disjoint i j then (0:ℝ) else 1 := by
    split
    · rename_i hij
      rw [add_zero]
      exact hc i hi j hj hij
    · have hu : μ.real (E i ∩ E j) ≤ 1 := by simp
      exact (sub_le_self _ (mul_nonneg measureReal_nonneg measureReal_nonneg)).trans
        (hu.trans (le_add_of_nonneg_left hδ))
  apply le_trans (sum_le_sum fun i hi => sum_le_sum (h i hi))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,choices_card]
  have ho := sum_le_sum (fun i hi => overlap (N := N) (d := d) (s := i) hi)
  rw [sum_const, nsmul_eq_mul, choices_card] at ho
  exact (add_le_add le_rfl ho).trans (by right; ring)

/-- Chebyshev's bound for properties of d-subsets with uniformly bounded
covariance on disjoint pairs. The estimate includes d = 0 and d > N. -/
theorem sampling_bound {E : Finset (Fin N) → Set Ω} {ρ δ : ℝ}
    (hm : ∀ s ∈ choices N d, MeasurableSet (E s)) (hρ : 0 < ρ)
    (hl : ∀ s ∈ choices N d, ρ ≤ μ.real (E s)) (hδ : 0 ≤ δ)
    (hc : ∀ i ∈ choices N d, ∀ j ∈ choices N d, Disjoint i j →
      μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j) ≤ δ) :
    μ.real {ω | successes d E ω < ρ/2 * N.choose d} ≤
      4 * (δ + (d:ℝ)^2/N) / ρ^2 := by
  by_cases h : d ≤ N
  · have hp : (0:ℝ) < N.choose d := Nat.cast_pos.mpr (Nat.choose_pos h)
    have hu := (weighted_bound hm hρ.le hl).trans (covariance_sum hδ hc)
    apply (le_div_iff₀ (sq_pos_of_pos hρ)).mpr
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    linarith only [hu]
  · have h0 : N.choose d = 0 := Nat.choose_eq_zero_of_lt (lt_of_not_ge h)
    have hc : choices N d = ∅ := card_eq_zero.mp ((choices_card _ _).trans h0)
    simp only [successes,hc,sum_empty,h0,Nat.cast_zero,mul_zero,lt_self_iff_false,
      Set.ofPred_false,measureReal_empty]
    positivity

/-- Independent records may have different distributions and types at
different positions. Each test uses just the subfamily indexed by its set. -/
theorem independent_sampling {β : Fin N → Type*} [∀ i, MeasurableSpace (β i)]
    {X : (i : Fin N) → Ω → β i} (hi : iIndepFun X μ) (hx : ∀ i, Measurable (X i))
    (A : (s : Finset (Fin N)) → Set ((i : s) → β i))
    (ha : ∀ s ∈ choices N d, MeasurableSet (A s)) {ρ : ℝ} (hρ : 0 < ρ)
    (hl : ∀ s ∈ choices N d, ρ ≤ μ.real {ω | (fun i : s => X i ω) ∈ A s}) :
    μ.real {ω | successes d (fun s => {u | (fun i : s => X i u) ∈ A s}) ω <
      ρ/2 * N.choose d} ≤ 4 * ((d:ℝ)^2/N) / ρ^2 := by
  have hm (s) (h : s ∈ choices N d) :
      MeasurableSet {u | (fun i : s => X i u) ∈ A s} :=
    (ha s h).preimage (Measurable.of_eval (fun i : s => hx i))
  rw [← zero_add ((d:ℝ)^2/N)]
  refine sampling_bound hm hρ hl le_rfl ?_
  intro i hi' j hj' hd
  have he := (hi.indepFun_finset i j hd hx).measure_inter_preimage_eq_mul
    _ _ (ha _ hi') (ha _ hj')
  exact sub_nonpos.mpr (le_of_eq ((congrArg ENNReal.toReal he).trans ENNReal.toReal_mul))

end
end BlockSampling
