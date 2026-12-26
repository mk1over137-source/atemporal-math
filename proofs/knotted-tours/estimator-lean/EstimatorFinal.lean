/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import EstimatorRate
import BinAverage
import TimeVariance

/-! # Conditional density estimate at the two resolutions of the manuscript -/

open MeasureTheory ProbabilityTheory LatticeLimit Set
open scoped ProbabilityTheory Real
namespace DensityEstimate
noncomputable section

/-- The error bounds for the full target law and N independent draws of
an approximating law. The variance and replacement hypotheses describe
the two distinct approximations. The same constants work for all B, M, N
and fourth-power budgets satisfying the hypotheses. -/
theorem density_rate {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    {ν : ProbabilityMeasure ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {grid : Bool} {M N : ℕ} {T U H B K c C : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hB : 1 ≤ B)
    (hm : m ≤ m₀) (hx : MemLp X 2 P) (hν : (ν : Measure ℝ) = P.map X)
    (hU : 0 ≤ U) (hK : 0 ≤ K) (hH : 0 ≤ H) (hc : 0 < c) (hC : 0 ≤ C)
    (hX : variance X P = fullVariance grid T U)
    (hY : variance P[X | m] P = timeVariance grid M T U)
    (hr : ∀ s ∈ Icc (-B) B, Replacement K (2*π*s) H
      (charFun (P.map P[X | m]) (2*π*s)) (charFun μ (2*π*s)))
    (hd : ∀ s, ‖cyclicChar ν s‖ ≤ C * Real.exp (-c * |s| ^ (1/6:ℝ))) :
    let R := rateConstant C c K (2*T^2+U) *
      (B^3/M + B^5*H + B/Real.sqrt N + Real.exp (-(c/2)*B^(1/6:ℝ)))
    let S := Measure.pi (fun _ : Fin N => μ)
    let err := supError (N := N) B (fun x => (density ν x : ℂ))
    Integrable err S ∧ (∫ w, err w ∂S) ≤ R ∧
      (∫ w, |(estimate B w 0).re - density ν 0| ∂S) ≤ R ∧
      (∫ w, |samplePeak B w - ⨆ x, density ν x| ∂S) ≤ R := by
  have he := (projection_time_error hm hx hX hY).trans_le (timeVariance_gap grid hM T hU)
  obtain ⟨hi,h₁,h₂,h₃⟩ := gaussdensity hN hB hm hx hν hK hH hc hC he hr hd
  have hu := risk_rate (M := M) (N := N) (zero_le_one.trans hB) hH C c K (2*T^2+U)
  exact ⟨hi,h₁.trans hu,h₂.trans hu,h₃.trans hu⟩

/-- The binned sum and the five tied-bin pattern costs produce the stated
variance polynomial. Orthogonality of the corresponding Gaussian terms
and the covariance for each pattern are separate inputs to the model. -/
theorem bin_variance (grid : Bool) {M : ℕ} (hM : 0 < M) (t u : ℝ) :
    let ε : ℝ := if grid then 1 else -1
    timeVariance grid M t u = binAlpha M ε * u + ((M:ℝ)^4)⁻¹ * (
      (M.choose 4:ℝ) * t^2 + 3 * (M.choose 3:ℝ) * ((t^2 + u)/4) +
      (M.choose 2:ℝ) * ((t^2 + u)/8) + 2 * (M.choose 2:ℝ) * ((1+ε)*(t^2+2*u)/36) +
      M * ((1+ε)^2*(t^2+2*u)/288)) := by
  dsimp only [timeVariance]
  congr 2
  · cases grid
    · exact (binAlpha_petal hM).symm
    · exact (binAlpha_grid hM).symm
  · ring

end
end DensityEstimate
