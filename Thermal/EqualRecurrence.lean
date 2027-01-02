/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualVariation
public import Thermal.EqualRoots
public import Thermal.EqualGibbs
public import Thermal.PoissonSmooth

@[expose] public section

/-!
# A scalar recurrence from diagonal evaluations
-/

open MeasureTheory MvPolynomial Filter
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

open Thermal.Outer

private theorem diagonal {μ : Measure (Fin n → Circle)} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {w : ℂ} {p : Circle → ℝ} (B : Factor p) {k : ℕ}
    (hc : Best μ (∑ i, Z i k) (ContinuousMap.const _ w)) {u : Fin n → Boundary n}
    (hu : ∀ i, Disk (u i))
    (ht : ∀ i (x : Fin n → Circle), (x i : ℂ)^(k+1) * u i x = ratioTerm B (x i) k)
    (hi : ∀ i, Best μ (Z i k) (u i)) (z : Circle) :
    (z:ℂ)^(k+1) * w * Complex.exp (B.g z) =
      (n:ℂ) * rem (wave B.b.coeff z) k := by
  have hz := DFunLike.congr_fun (hc.sum hu hi) (fun _ => z)
  simp only [sum_apply, ContinuousMap.const_apply] at hz
  have h (i) : (z:ℂ)^(k+1) * u i (fun _ => z) = ratioTerm B z k := ht i (fun _ => z)
  rw [← hz, Finset.mul_sum]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ratioTerm, mul_assoc, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

private theorem tail {p : Circle → ℝ} (B : Factor p) (z : Circle) (k : ℕ) :
    rem (wave B.b.coeff z) k =
      B.b.coeff (k+1) * (z:ℂ)^(k+1) + rem (wave B.b.coeff z) (k+1) := by
  let a := wave B.b.coeff z
  have hs : Summable a := (B.b.eval z).summable
  rw [rem, (summable_nat_add_iff (k+1)).mpr hs |>.tsum_eq_zero_add]
  simp [a, rem, wave, Nat.add_assoc, Nat.add_comm 1]

private theorem solve {N w v b c : ℂ} (hN : N ≠ 0) (hb : b ≠ 0)
    (hw : (N - w) * b = (N + w) * c)
    {u : ℂ} (hv : (v-u) * b = (v+u) * c) : N * u = w * v := by
  have hs : b + c ≠ 0 := by
    intro hz
    apply hb
    apply mul_left_cancel₀ hN
    rw [mul_zero]
    linear_combination (1/2:ℂ) * hw + ((N+w)/2) * hz
  apply mul_right_cancel₀ hs
  linear_combination v * hw - N * hv

private theorem recurrence {p : Circle → ℝ} (B : Factor p) (hn : 0 < n)
    {w : ℕ → ℂ}
    (he : ∀ k (z : Circle), (z:ℂ)^(k+1) * w k * Complex.exp (B.g z) =
      (n:ℂ) * rem (wave B.b.coeff z) k) (k : ℕ) :
    (n:ℂ) * w (k+1) = w 0 * w k := by
  have h0 (z : Circle) : ((n:ℂ) - (z:ℂ) * w 0) * Complex.exp (B.g z) =
      (n:ℂ) * B.b.coeff 0 := by
    have h := he 0 z
    have e : Complex.exp (B.g z) = B.b.coeff 0 + rem (wave B.b.coeff z) 0 := by
      have hd : HasSum (wave B.b.coeff z) (Complex.exp (B.g z)) := B.b.eval z
      rw [← hd.tsum_eq, hd.summable.tsum_eq_zero_add]
      simp [wave, rem]
    simp only [zero_add, pow_one] at h
    linear_combination (n : ℂ) * e - h
  have hk (z : Circle) : (w k - (z:ℂ) * w (k+1)) * Complex.exp (B.g z) =
      (n:ℂ) * B.b.coeff (k+1) := by
    apply mul_left_cancel₀ (pow_ne_zero (k+1) (Circle.coe_ne_zero z))
    have h := he k z
    rw [tail] at h
    have h' := he (k+1) z
    rw [pow_succ _ (k+1)] at h'
    linear_combination h - h'
  apply solve (c := Complex.exp (B.g (-1))) (by exact_mod_cast hn.ne')
    (Complex.exp_ne_zero (B.g 1))
  · simpa using (h0 1).trans (h0 (-1)).symm
  · simpa using (hk 1).trans (hk (-1)).symm

/-- Every saturated collective test is a finite power sum. Below the
transition, the separate tests force all frequencies into a geometric progression. -/
theorem saturated_modes (ν : Measure Circle) [ν.IsHaarMeasure] {γ s : ℝ} {t : ℕ → ℂ}
    (hγ : 0 < γ) (hg : γ ≤ 1) (hn : 0 < n)
    (ht : Summable fun k : ℕ => ((k : ℝ)+1) * ‖t k‖ ^ 2)
    (hs : 0 < s) (hp : ∀ z, 0 < Poisson.p n t s z)
    (hr : Poisson.ZeroRate ν n γ t) :
    ∃ b : Fin n → ℂ, (γ < 1 → ∀ i j, b i = b j) ∧
      ∀ k, radialMode t s k = ∑ i, (b i)^(k+1) := by
  let B := Outer.factor hp ((Poisson.p_smooth ht n hs).of_le (by simp))
  obtain ⟨F, H, hG, he, hh⟩ := graph_field γ ht hs B
  let f := NormedSpace.exp F
  let μ := law ν γ f
  have hf (x) : ‖f x‖ ^ 2 = tilt γ (Poisson.V t) (Poisson.p n t) s x := by
    rw [show f = _ from rfl, ev_exp, he]
    exact norm_exp_field γ ht hs B x
  let := law_finite ν hγ.le f
  have : μ.IsOpenPosMeasure := full_law ν hγ (f := f) fun x => by
    simp [f, ev_exp, Complex.exp_ne_zero]
  have hμ : NeZero μ := inferInstance
  have hbest := trials_best ν hγ hg hn ht hs hp B hG.exponential hh hf (hr s hs)
  by_cases hlt : γ < 1
  · have hd (k) : (n:ℂ) * radialMode t s (k+1) = radialMode t s 0 * radialMode t s k := by
      apply recurrence B hn _ k
      intro j z
      obtain ⟨u, hu, ht', hi⟩ := (hbest j).2 hlt
      exact diagonal B (hbest j).1 hu ht' hi z
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    refine ⟨fun _ => radialMode t s 0 / n, fun _ _ _ => rfl, fun k => ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    induction k with
    | zero => rw [zero_add, pow_one, mul_div_cancel₀ _ hn']
    | succ k ih =>
      rw [pow_succ _ (k+1), ← mul_assoc, ← ih]
      field_simp
      linear_combination hd k
  obtain ⟨a, ha⟩ := power_roots μ hμ.out (fun k => (hbest k).1.character)
  refine ⟨fun i => conj (a i), fun h => (hlt h).elim, fun k => ?_⟩
  simpa [map_sum] using congrArg (starRingEnd ℂ) (ha k)

end Thermal.Angle
