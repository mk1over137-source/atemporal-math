/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import BlockReplacement
import DensityEstimate
import EstimatorPeak

/-! # The cutoff estimate from a time projection and symmetric replacements -/

open MeasureTheory LatticeLimit Set
open scoped ProbabilityTheory Real
namespace DensityEstimate
noncomputable section

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {ν : ProbabilityMeasure ℝ} {μ : Measure ℝ}
  {B K U L c C : ℝ}

/-- Uniform coefficient of B⁴ for scales of total fourth power at most U. -/
def blockCost (K U : ℝ) : ℝ :=
  U * (2 * ((2*π)^4 + (2*π)^2) * K)

private theorem scale {s : ℝ} (hB : 1 ≤ B) (hs : s ∈ Icc (-B) B) :
    (2*π*s)^2 ≤ (2*π)^2*B^2 ∧
    (2*π*s)^4 + (2*π*s)^2 ≤ ((2*π)^4 + (2*π)^2)*B^4 := by
  have h₂ : s^2 ≤ B^2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hs) 2
  have h₄ : s^4 ≤ B^4 := by
    simpa only [pow_mul,show 4 = 2 * 2 from rfl] using pow_le_pow_left₀ (sq_nonneg s) h₂ 2
  rw [mul_pow (2*π) s 2, mul_pow (2*π) s 4, add_mul]
  exact ⟨mul_le_mul_of_nonneg_left h₂ (by positivity),
    add_le_add (mul_le_mul_of_nonneg_left h₄ (by positivity))
      (mul_le_mul_of_nonneg_left (h₂.trans (pow_le_pow_right₀ hB (by decide))) (by positivity))⟩

theorem approximation (hm : m ≤ m₀) (hx : MemLp X 2 P) (hν : (ν : Measure ℝ) = P.map X)
    (hB : 1 ≤ B) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (he : (∫ w, (X w - P[X | m] w)^2 ∂P) ≤ L)
    (hr : ∀ s ∈ Icc (-B) B, Replacement K (2*π*s) U
      (charFun (P.map P[X | m]) (2*π*s)) (charFun μ (2*π*s)))
    (s : ℝ) (hs : s ∈ Icc (-B) B) :
    ‖charFun μ (2*π*s) - cyclicChar ν s‖ ≤
      ((2*π)^2/2*L)*B^2 + blockCost K U*B^4 := by
  obtain ⟨hs₂,hs₄⟩ := scale hB hs
  rw [cyclicChar,hν,norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (charFun (P.map P[X | m]) (2*π*s)) _).trans
    (add_le_add ?_ ?_)
  · refine (charFun_projection hm hx _).trans ?_
    apply le_trans (b := (2*π*s)^2/2*L)
    · exact mul_le_mul_of_nonneg_left he (by positivity)
    have hL : 0 ≤ L := (integral_nonneg fun _ => sq_nonneg _).trans he
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs₂ (by norm_num)) hL).trans_eq
      (by ring)
  · rw [norm_sub_rev,blockCost]
    refine (replacement_bound hK (hr s hs)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs₄ (by norm_num : (0:ℝ) ≤ 2)) hK) hU).trans_eq (by ring)

/-- Explicit uniform bound. L is the mean squared time projection error
and U controls the sum of fourth powers of the replaced scales. -/
def risk (C c K U L B : ℝ) (N : ℕ) : ℝ :=
  (2*π)^2*L*B^3 + 2*blockCost K U*B^5 + 2*B/Real.sqrt N +
    tailCost C c * Real.exp (-(c/2)*B^(1/6:ℝ))

variable [IsProbabilityMeasure μ]

/-- The uniform error bound includes the errors at zero and in the
supremum of the real estimator. The replacement and time projection
hypotheses are explicit, as is the decay needed for the target. -/
theorem gaussdensity {N : ℕ} (hN : 0 < N) (hB : 1 ≤ B)
    (hm : m ≤ m₀) (hx : MemLp X 2 P) (hν : (ν : Measure ℝ) = P.map X)
    (hK : 0 ≤ K) (hU : 0 ≤ U) (hc : 0 < c) (hC : 0 ≤ C)
    (he : (∫ w, (X w - P[X | m] w)^2 ∂P) ≤ L)
    (hr : ∀ s ∈ Icc (-B) B, Replacement K (2*π*s) U
      (charFun (P.map P[X | m]) (2*π*s)) (charFun μ (2*π*s)))
    (hd : ∀ s, ‖cyclicChar ν s‖ ≤ C * Real.exp (-c * |s| ^ (1/6:ℝ))) :
    let R := risk C c K U L B N
    let S := Measure.pi (fun _ : Fin N => μ)
    let err := supError (N := N) B (fun x => (density ν x : ℂ))
    Integrable err S ∧ (∫ w, err w ∂S) ≤ R ∧
      (∫ w, |(estimate B w 0).re - density ν 0| ∂S) ≤ R ∧
      (∫ w, |samplePeak B w - ⨆ x, density ν x| ∂S) ≤ R := by
  have hb := zero_le_one.trans hB
  have ha := approximation hm hx hν hB hK hU he hr
  obtain ⟨hint,he'⟩ := cutoff_sampling μ hN hb hc hC hd ha
  have hu (w : Fin N → ℝ) := (uniform_error μ (cutoff_bias μ hb hc hC hd ha) w).1
  have hi : (∫ w : Fin N → ℝ, supError B (fun x => (density ν x : ℂ)) w
      ∂Measure.pi (fun _ => μ)) ≤ risk C c K U L B N :=
    he'.trans_eq (by unfold risk; ring)
  exact ⟨hint,hi,expected_zero_peak hint hu hi⟩

end
end DensityEstimate
