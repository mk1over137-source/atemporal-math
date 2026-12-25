import WritheLimit
import WritheLocalLimit

/-!
# Local limits for linear statistics of the walk

This combines the two estimates of the characteristic function with the inversion lemma. A
family of parameters depending linearly on `d` variables gives a local limit theorem for `d`
integer statistics, uniformly over all values.
-/

namespace Writhe

open MeasureTheory Filter Topology

variable {d : ℕ}

/-- The combination `μM + βξ + γλ`. -/
noncomputable def Param.pair (p : Param) (w : Word) (s : Bool) : ℝ :=
  p.μ * selfSum w s + p.β * average w + p.γ * linking w s

/-- A linear family of parameters for which the resonance points of the box are only the origin. -/
structure Family (d : ℕ) where
  /-- the parameters -/
  toFun : (Fin d → ℝ) → Param
  scale : ∀ (t : ℝ) u, toFun (t • u) = (toFun u).scale t
  cont_μ : Continuous fun u => (toFun u).μ
  cont_β : Continuous fun u => (toFun u).β
  cont_γ : Continuous fun u => (toFun u).γ
  /-- the constant in the lower bound for the gap -/
  κ : ℝ
  pos : 0 < κ
  gap : ∀ θ ∈ box d, κ * ∑ i, θ i ^ 2 ≤ (toFun θ).gap ^ 2

/-- The words of `W n` with an orientation that satisfy a condition. -/
def count (n : ℕ) (P : Word → Bool → Prop) [∀ w s, Decidable (P w s)] : ℕ :=
  ∑ w ∈ W n, (Finset.univ.filter fun s => P w s).card

theorem inversion (A : Family d) (n : ℕ) (y : Fin d → ℝ) (z : Word → Bool → Fin d → ℤ)
    (hz : ∀ w ∈ W n, ∀ s θ, (A.toFun θ).pair w s = ∑ i, θ i * y i + ∑ i, θ i * z w s i) :
    ∫ θ in box d, cis (-∑ i, θ i * y i) * charFun (A.toFun θ) n
      = (((2 * Real.pi) ^ d * (count n (fun w s => z w s = 0)
        / (2 * (W n).card : ℕ)) : ℝ) : ℂ) := by
  have h1 : ∀ θ, cis (-∑ i, θ i * y i) * charFun (A.toFun θ) n
      = (∑ w ∈ W n, ∑ s : Bool, Complex.exp (((∑ i, θ i * z w s i : ℝ) : ℂ) * Complex.I))
        / (2 * (W n).card : ℕ) := by
    intro θ
    rw [charFun, charSum, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := hz w hw s θ
    rw [Param.pair] at this
    rw [this, ← cis_add, neg_add_cancel_left, cis]
  have h2 (w : Word) (s : Bool) : IntegrableOn
      (fun θ : Fin d → ℝ => Complex.exp (((∑ i, θ i * z w s i : ℝ) : ℂ) * Complex.I)) (box d) := by
    have hc : Continuous fun θ : Fin d → ℝ =>
        Complex.exp (((∑ i, θ i * z w s i : ℝ) : ℂ) * Complex.I) := by fun_prop
    refine (hc.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ : Fin d => isCompact_Icc (a := -Real.pi) (b := Real.pi))).mono_set ?_
    exact Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self
  simp only [h1]
  rw [integral_div, integral_finsetSum _ fun w _ => integrable_finsetSum _ fun s _ => h2 w s]
  simp only [integral_finsetSum _ fun s _ => h2 _ s, integral_box_character]
  rw [count]
  push_cast
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- The local limit theorem for a family. The number of crossings is `c = n + 2`. -/
theorem Family.local_limit (A : Family d) (G : (Fin d → ℝ) → ℝ)
    (hG : ∀ a, ∫ u, cis (-∑ i, u i * a i) * ((Real.exp (-(A.toFun u).Q / 2) : ℝ) : ℂ)
      = ((2 * Real.pi) ^ d * G a : ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ c ≥ N, ∀ (y : Fin d → ℝ) (z : Word → Bool → Fin d → ℤ),
      (∀ w ∈ W (c - 2), ∀ s θ, (A.toFun θ).pair w s = ∑ i, θ i * y i + ∑ i, θ i * z w s i) →
      |√(c : ℝ) ^ d * (count (c - 2) (fun w s => z w s = 0) / (2 * (W (c - 2)).card : ℕ))
        - G ((1 / √(c : ℝ)) • y)| ≤ ε := by
  have hcf (n : ℕ) : Continuous fun θ => charFun (A.toFun θ) n := by
    have := A.cont_μ
    have := A.cont_β
    have := A.cont_γ
    simp only [charFun, charSum, cis]
    fun_prop
  have hcg : Continuous fun u => ((Real.exp (-(A.toFun u).Q / 2) : ℝ) : ℂ) := by
    have := A.cont_μ
    have := A.cont_β
    have := A.cont_γ
    simp only [Param.Q]
    fun_prop
  have hπ : (0 : ℝ) < (2 * Real.pi) ^ d := by have := Real.pi_pos; positivity
  obtain ⟨N, hN⟩ := uniform_inversion (fun c θ => charFun (A.toFun θ) (c - 2)) _
    (fun c => hcf _) hcg 4 12 (A.κ / 12000000) (div_pos A.pos (by norm_num))
    (fun c hc θ hθ => by
      refine (norm_charFun_le (A.toFun θ) (c - 2)).trans ?_
      gcongr
      have h1 := A.gap θ hθ
      have h2 : (c : ℝ) ≤ 2 * ((c - 2 : ℕ) : ℝ) := by
        have : c ≤ 2 * (c - 2) := by omega
        exact_mod_cast this
      have h3 : 0 ≤ A.κ * ∑ i, θ i ^ 2 :=
        mul_nonneg A.pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc (c : ℝ) * (A.κ / 12000000) * ∑ i, θ i ^ 2
          = c * (A.κ * ∑ i, θ i ^ 2) / 12000000 := by ring
        _ ≤ (2 * ((c - 2 : ℕ) : ℝ)) * (A.toFun θ).gap ^ 2 / 12000000 := by gcongr
        _ = _ := by ring)
    (fun u => by simpa only [A.scale] using tendsto_charFun (A.toFun u))
    ((2 * Real.pi) ^ d * ε) (by positivity)
  refine ⟨N, fun c hc y z hz => ?_⟩
  have h1 := hN c hc (fun θ => cis (-∑ i, θ i * y i))
    (by simp only [cis]; fun_prop) (fun θ => (norm_cis _).le)
  rw [inversion A (c - 2) y z hz] at h1
  have h2 : ∀ u : Fin d → ℝ, ∑ i, ((1 / √(c : ℝ)) • u) i * y i
      = ∑ i, u i * ((1 / √(c : ℝ)) • y) i := by
    intro u; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [h2, hG] at h1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
  rw [show √(c : ℝ) ^ d * ((2 * Real.pi) ^ d * (count (c - 2) (fun w s => z w s = 0)
      / (2 * (W (c - 2)).card : ℕ) : ℝ)) - (2 * Real.pi) ^ d * G ((1 / √(c : ℝ)) • y)
    = (2 * Real.pi) ^ d * (√(c : ℝ) ^ d * (count (c - 2) (fun w s => z w s = 0)
      / (2 * (W (c - 2)).card : ℕ)) - G ((1 / √(c : ℝ)) • y)) by ring, abs_mul,
    abs_of_pos hπ] at h1
  exact le_of_mul_le_mul_left h1 hπ

end Writhe
