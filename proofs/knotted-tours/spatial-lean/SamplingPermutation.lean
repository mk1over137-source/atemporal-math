/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import SamplingMoment
import SamplingCoupling
import Mathlib.Probability.Distributions.Uniform

/-! # Applying the second moment estimate to random permutations -/

namespace BlockSampling
open MeasureTheory Equiv Finset
open scoped BigOperators
noncomputable section

variable {N d n : ℕ}

/-- Probability of a set under a uniform permutation of n vertices. -/
def uniform (A : Set (Perm (Fin n))) : ℝ := 𝔼 σ, A.indicator (1 : Perm (Fin n) → ℝ) σ

open scoped Classical in
theorem uniform_count (A : Set (Perm (Fin n))) :
    uniform A = ((univ.filter (fun σ => σ ∈ A)).card : ℝ) / n.factorial := by
  rw [uniform,expect_eq_sum_div_card]
  simp only [Set.indicator_apply,Pi.one_apply,sum_boole,card_univ,Fintype.card_perm,
    Fintype.card_fin]

private theorem uniform_probability (n : ℕ) [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] :
    IsProbabilityMeasure (Measure.uniformOfFinset (univ : Finset (Perm (Fin n)))) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self]

private theorem uniform_real [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] (A : Set (Perm (Fin n))) :
    (Measure.uniformOfFinset univ).real A = uniform A := by
  rw [Measure.real,Measure.uniformOfFinset_apply,ENNReal.toReal_div,uniform_count]
  simp [Fintype.card_perm]

private theorem unit_interval (E : Set (Perm (Fin n))) (σ : Perm (Fin n)) :
    E.indicator (1 : Perm (Fin n) → ℝ) σ ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : σ ∈ E <;> simp [h]

/-- Covariance bound in terms of the number of permutation entries read. -/
theorem uniform_covariance {s t : Finset (Fin n)} {A B : Set (Perm (Fin n))}
    (ha : Reads s (A.indicator 1)) (hb : Reads t (B.indicator 1)) (hd : Disjoint s t) :
    uniform (A ∩ B) - uniform A * uniform B ≤ (s.card:ℝ)*t.card/n := by
  have hu := covariance_perm ha hb hd (unit_interval A) (unit_interval B)
  rw [Fintype.card_fin] at hu
  have he (σ : Perm (Fin n)) : (A ∩ B).indicator (1 : Perm (Fin n) → ℝ) σ =
      A.indicator 1 σ * B.indicator 1 σ := by
    by_cases h : σ ∈ A <;> by_cases k : σ ∈ B <;> simp [h,k]
  simp only [uniform, he]
  exact hu

/-- Sampling without replacement from a uniform permutation. The property
for each d-subset reads at most k entries, and disjoint subsets read disjoint
positions. The bound is valid without any restriction on when k exceeds n. -/
theorem permutation_sampling (E : Finset (Fin N) → Set (Perm (Fin n)))
    (I : Finset (Fin N) → Finset (Fin n)) {k : ℕ}
    (hi : ∀ s ∈ choices N d, (I s).card ≤ k)
    (hd : ∀ s ∈ choices N d, ∀ t ∈ choices N d, Disjoint s t → Disjoint (I s) (I t))
    (hr : ∀ s ∈ choices N d, Reads (I s) ((E s).indicator 1)) {ρ : ℝ}
    (hρ : 0 < ρ) (hl : ∀ s ∈ choices N d, ρ ≤ uniform (E s)) :
    uniform {ω | successes d E ω < ρ/2 * N.choose d} ≤
      4 * ((k:ℝ)^2/n + (d:ℝ)^2/N) / ρ^2 := by
  let _ : MeasurableSpace (Perm (Fin n)) := ⊤
  have : MeasurableSingletonClass (Perm (Fin n)) := ⟨fun _ => trivial⟩
  have := uniform_probability n
  rw [← uniform_real]
  refine sampling_bound (fun s _ => (E s).toFinite.measurableSet) hρ
    (fun s h => by rw [uniform_real]; exact hl s h) (by positivity) ?_
  intro s hs t ht h
  simp only [uniform_real]
  apply (uniform_covariance (hr s hs) (hr t ht) (hd s hs t ht h)).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sq]
  exact_mod_cast Nat.mul_le_mul (hi s hs) (hi t ht)

end
end BlockSampling
