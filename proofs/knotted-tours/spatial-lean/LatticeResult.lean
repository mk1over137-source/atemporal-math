/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeScale
import LatticeCritical

/-! # Local laws and critical residues from four probabilistic inputs -/
open MeasureTheory Filter Topology
open scoped Real ContDiff
namespace LatticeLimit
noncomputable section

/-- Quadratic normalization of the integer-valued invariant. -/
def quad (n : ℕ) : ℝ := (n:ℝ)^2

theorem quad_top : Tendsto quad atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop

theorem eventually_radius {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ => (Real.log n/(40*C))^2) atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (by positivity : 0 < 40*C))

variable {μ : ℕ → ProbabilityMeasure ℤ} {ν : ProbabilityMeasure ℝ}
variable {a b B K c₀ C₀ : ℝ}

theorem quadratic_gradient (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ n, 0 < n → Decay (μ n) (quad n) a b B) :
    ∃ L : ℝ, 0 < L ∧ ∀ n, Gradient (μ n) (quad n) L := by
  refine ⟨max (cost a b B 1) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro n i
  rcases Nat.eq_zero_or_pos n with h | h
  · subst n
    simp only [quad,Nat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
    exact le_trans zero_le_one (le_max_right _ _)
  exact ((hd n h).to_gradient (by unfold quad; positivity) ha hb i).trans (le_max_left _ _)

theorem quadratic_law (hw : Tendsto (fun n => scaled (μ n) (quad n)) atTop (𝓝 ν))
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < K) (hc : 0 < c₀) (hC : 0 < C₀)
    (hd : ∀ n, 0 < n → Decay (μ n) (quad n) a b B)
    (hh : ∀ n, High (μ n) (quad n) K)
    (hi : ∀ᶠ n in atTop, Smoothed (μ n) n c₀ C₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ n k, quad n * atom (μ n) k ≤ C * Real.exp (-c * √|(k:ℝ)/quad n|)) ∧
    Window quad (fun n => (Real.log n/(40*C₀))^2) μ c C ∧
    (∀ (q u : ℕ → ℤ) (d x : ℝ), 0 < d →
      Tendsto (fun n => (q n:ℝ)/quad n) atTop (𝓝 d) →
      Tendsto (fun n => (u n:ℝ)/quad n) atTop (𝓝 x) →
      Summable (fun j : ℤ => density ν (x + j*d)) ∧
      Tendsto (fun n => (q n:ℝ) * (μ n : Measure ℤ).real {k | u n ≡ k [ZMOD q n]})
        atTop (𝓝 (d * ∑' j : ℤ, density ν (x+j*d)))) ∧
    ContDiff ℝ ∞ (density ν) ∧ (∀ x, 0 < density ν x) ∧
    (∫ x, density ν x) = 1 ∧
    (ν : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (density ν x)) ∧
    (∀ x, c * Real.exp (-C * Real.sqrt |x|) ≤ density ν x ∧
      density ν x ≤ C * Real.exp (-c * Real.sqrt |x|)) ∧
    (∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℤ,
      ‖(quad n : ℂ) ^ (j + 1) * difference^[j] (mass (μ n)) k -
        iteratedDeriv j (fun x => (density ν x : ℂ)) (k / quad n)‖ < ε) ∧
    (∃ x, (∀ y, density ν y ≤ density ν x) ∧
      Tendsto (fun n => quad n * largest (μ n)) atTop (𝓝 (density ν x))) ∧
    (∀ (k : ℕ → ℤ) (x : ℝ), Tendsto (fun n => (k n:ℝ) / quad n) atTop (𝓝 x) →
      Tendsto (fun n => quad n * atom (μ n) (k n)) atTop (𝓝 (density ν x))) ∧
    (∀ k : ℕ, Tendsto (fun n => ∫ x, x^k ∂(scaled (μ n) (quad n) : Measure ℝ))
      atTop (𝓝 (∫ x, x^k ∂(ν : Measure ℝ)))) ∧ Indeterminate ν := by
  obtain ⟨L,hL,hg⟩ := quadratic_gradient ha hb hd
  obtain ⟨c,C,hc',hC',hu,hw'⟩ := shape hc hC hL hK hg hh hi
  have hd' := (eventually_gt_atTop 0).mono hd
  have hl := local_law quad_top (eventually_radius hC) hw ha hb hc' hC' hd' hw' (high_control hh)
  refine ⟨c,C,hc',hC',hu,hw',?_,hl⟩
  intro q u d x hp hq hx
  exact (local_approx quad_top hw ha hb hd').periodized hl.1.continuous
    (quad_top.eventually (eventually_gt_atTop _)) hc' hC'.le (Eventually.of_forall hu) hp hq hx

end
end LatticeLimit
