/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.AngularEstimate
public import Thermal.OuterRate

@[expose] public section

/-!
# Optimality of every analytic trial when the rate vanishes
-/

open MeasureTheory MvPolynomial Filter
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Angle

variable {n : ℕ}

open Thermal.Outer Thermal.Poisson
variable {t : ℕ → ℂ} {s γ : ℝ}

theorem Disk.add {f g : Boundary n} (hf : Disk f) (hg : Disk g) : Disk (f + g) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨fun j => p j + q j, ?_⟩
  simp_rw [map_add]
  exact hp.add hq

theorem Disk.sum {ι : Type*} [Fintype ι] {u : ι → Boundary n} (h : ∀ i, Disk (u i)) :
    Disk (∑ i, u i) := by
  choose p hp using h
  refine ⟨fun j => ∑ i, p i j, ?_⟩
  simp_rw [map_sum]
  exact tendsto_finsetSum _ (fun i _ => hp i)

private theorem maximize {a b : ℕ → ℝ} {L : ℝ} (ha : HasSum a L)
    (hb : ∀ d, ∑ i ∈ Finset.range d, b i ≤ L)
    (k : ℕ) (he : ∀ i, i ≠ k → b i = a i) : b k ≤ a k := by
  have h : Function.update a k (b k) = b := by
    funext i
    by_cases hik : i = k
    · subst i
      simp
    · rw [Function.update_of_ne hik, he i hik]
  have hl := ha.update k (b k)
  rw [h] at hl
  have := le_of_tendsto hl.tendsto_sum_nat (Eventually.of_forall hb)
  linarith

/-- Value of testing a multiplier against one analytic function. -/
def value (μ : Measure (Fin n → Circle)) (A u : Boundary n) :=
  2 * (∫ x, (A x * u x).re ∂μ) - ∫ x, ‖u x‖ ^ 2 ∂μ

theorem trial_value (ν : Measure Circle) [IsFiniteMeasure ν] (hg : 0 ≤ γ)
    (f u : Boundary n) (v : Fin n → Boundary n) (k : ℕ) :
    trial ν γ f (f*u) (fun i => f * v i) k =
    γ * value (law ν γ f) (∑ i, Z i k) u +
    (1 - γ) * ∑ i, value (law ν γ f) (Z i k) (v i) := by
  let := law_finite ν hg f
  have hi (i : Fin n) : Integrable (fun x => (Z i k x * u x).re) (law ν γ f) :=
    ((Z i k * u).continuous.re).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold trial value
  simp_rw [mul_left_comm (Z _ _) f, dot_right ν hg, dot_both ν hg]
  simp only [mul_apply, sum_apply, Finset.sum_mul, Complex.re_sum,
    integral_finsetSum _ (fun i _ => hi i)]

/-- Every analytic trial is bounded above by this one. -/
def Best (μ : Measure (Fin n → Circle)) (A u : Boundary n) : Prop :=
  ∀ v, Disk v → value μ A v ≤ value μ A u

private theorem better (ν : Measure Circle) [ν.IsHaarMeasure] (hγ : 0 < γ) (hg : γ ≤ 1)
    {f G : Boundary n} (h : Graph f G) {u : ℕ → Boundary n} {v : ℕ → Fin n → Boundary n}
    (hu : ∀ k, Disk (u k)) (hv : ∀ k i, Disk (v k i))
    (he : HasSum (fun k => trial ν γ f (f * u k) (fun i => f * v k i) k) (dot ν γ f G))
    (k : ℕ) (a : Boundary n) (b : Fin n → Boundary n) (ha : Disk a) (hb : ∀ i, Disk (b i)) :
    trial ν γ f (f*a) (fun i => f * b i) k ≤ trial ν γ f (f*u k) (fun i => f * v k i) k := by
  let U := Function.update u k a
  let V := Function.update v k b
  have hu' (j) : Disk (U j) := by
    by_cases hj : j = k <;> simp [U, hj, ha, hu]
  have hv' (j i) : Disk (V j i) := by
    by_cases hj : j = k <;> simp [V, hj, hb, hv]
  have hx := h.bound ν hγ hg (u := fun j => f * U j) (v := fun j i => f * V j i)
    (fun j => h.disk.mul (hu' j)) (fun j i => h.disk.mul (hv' j i))
  simpa only [U, V, Function.update_self] using
    maximize he hx k (fun j hj => by simp [U, V, hj])

private theorem best (ν : Measure Circle) [ν.IsHaarMeasure] (hγ : 0 < γ) (hg : γ ≤ 1)
    {f G : Boundary n} (h : Graph f G) {u : ℕ → Boundary n} {v : ℕ → Fin n → Boundary n}
    (hu : ∀ k, Disk (u k)) (hv : ∀ k i, Disk (v k i))
    (he : HasSum (fun k => trial ν γ f (f * u k) (fun i => f * v k i) k) (dot ν γ f G))
    (k : ℕ) :
    Best (law ν γ f) (∑ i, Z i k) (u k) ∧
      (γ < 1 → ∀ i, Best (law ν γ f) (Z i k) (v k i)) := by
  have hc := better ν hγ hg h hu hv he k
  constructor
  · intro a ha
    have hx := hc a (v k) ha (hv k)
    rw [trial_value ν hγ.le, trial_value ν hγ.le] at hx
    exact le_of_mul_le_mul_left (le_of_add_le_add_right hx) hγ
  intro hlt i a ha
  let b := Function.update (v k) i a
  have hb (j) : Disk (b j) := by
    by_cases hj : j = i <;> simp [b, hj, ha, hv]
  have hx := hc (u k) b (hu k) hb
  rw [trial_value ν hγ.le, trial_value ν hγ.le] at hx
  have hy := le_of_mul_le_mul_left (le_of_add_le_add_left hx) (sub_pos.mpr hlt)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => value _ (Z j k) (v k j)) (Finset.mem_univ i)] at hy
  have hz : (∑ j ∈ Finset.univ.erase i, value (law ν γ f) (Z j k) (b j)) =
      ∑ j ∈ Finset.univ.erase i, value (law ν γ f) (Z j k) (v k j) :=
    Finset.sum_congr rfl fun j hj => by rw [show b j = _ from
      Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  rw [hz, show b i = a from Function.update_self ..] at hy
  exact le_of_add_le_add_right hy

private theorem integral_zero (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ]
    {g : (Fin n → Circle) → ℝ} (hi : Integrable g μ) (hm : μ.real Set.univ ≠ 0)
    {c : ℝ} (he : (∫ x, g x ∂μ) / μ.real Set.univ + 2 * c = 0) :
    (∫ x, -g x / 2 - c ∂μ) = 0 := by
  rw [integral_sub (show Integrable (fun x => -g x / 2) μ from hi.neg.div_const _) (integrable_const _),
    integral_div, integral_neg, integral_const, smul_eq_mul]
  have hx := (div_eq_iff hm).mp (eq_neg_of_add_eq_zero_left he)
  linarith only [hx]

/-- The analytic tilt gives full support, despite vanishing on the diagonals. -/
theorem full_law (ν : Measure Circle) [ν.IsHaarMeasure] (hg : 0 < γ)
    {f : Boundary n} (hf : ∀ x, f x ≠ 0) : (law ν γ f).IsOpenPosMeasure := by
  have := Weighted.haar_nullSingleton ν
  constructor
  intro U hU h
  by_contra hz
  have hh : ∀ᵐ x ∂law ν γ f, x ∉ U := by simpa [ae_iff] using hz
  have hw : Continuous fun x => chordProduct x ^ (2 * γ) * ‖f x‖ ^ 2 :=
    (Weighted.continuous_weight hg.le).mul (f.continuous.norm.pow 2)
  rw [law, ae_withDensity_iff hw.measurable.ennreal_ofReal] at hh
  have h0 : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => ν), x ∉ U := by
    filter_upwards [hh, distinct_ae ν] with x hx hd
    have hδ := chordProduct_pos hd
    have hp := norm_pos_iff.mpr (hf x)
    exact hx (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact (hU.measure_pos (Measure.pi fun _ : Fin n => ν) h).ne' (by simpa [ae_iff] using h0)

/-- Vanishing rate pins both tests at every frequency. -/
theorem trials_best (ν : Measure Circle) [ν.IsHaarMeasure] (hγ : 0 < γ) (hg : γ ≤ 1)
    (hn : 0 < n) (ht : Summable fun k : ℕ => ((k : ℝ)+1) * ‖t k‖ ^ 2)
    (hs : 0 < s) (hp : ∀ z, 0 < p n t s z) (B : Factor (p n t s))
    {f H : Boundary n} (h : Graph f (f * H)) (he : ∀ x, H x = slope γ B x)
    (hf : ∀ x, ‖f x‖ ^ 2 = tilt γ (V t) (p n t) s x)
    [NeZero (law ν γ f)]
    (hr : logPartitionRate (ensemble ν (chordProduct (n := n)) γ (angleCost n γ)) γ
      (V t) (V' t) (p n t) (p' n t) s + 2 * γ * ∑' k, ‖radialMode t s k‖ ^ 2 = 0) :
    ∀ k, Best (law ν γ f) (∑ i, Z i k) (ContinuousMap.const _ (radialMode t s k)) ∧
      (γ < 1 → ∃ v : Fin n → Boundary n, (∀ i, Disk (v i)) ∧
        (∀ i (x : Fin n → Circle), (x i : ℂ)^(k+1) * v i x = ratioTerm B (x i) k) ∧
        ∀ i, Best (law ν γ f) (Z i k) (v i)) := by
  let := law_finite ν hγ.le f
  choose u hu hv using fun k i => disk_ratio B k (i : Fin n)
  have htst (k) := integral_test ν hγ.le B f k (hv k)
  rw [rate_eq_law ν hγ.le _ hf, mul_assoc 2 γ] at hr
  have hi := (score_continuous γ ht hs hp).integrable_of_hasCompactSupport
    (μ := law ν γ f) (HasCompactSupport.of_compactSpace _)
  have hz := integral_zero _ hi measureReal_univ_pos.ne' hr
  have hj : Integrable (fun x => (H x).re) (law ν γ f) :=
    H.continuous.re.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : Integrable (fun x => -score γ (V' t) (p n t) (p' n t) s x / 2 -
      γ * ∑' k, ‖radialMode t s k‖ ^ 2) (law ν γ f) :=
    (hi.neg.div_const _).sub (integrable_const _)
  have lim := integrated_limit (law ν γ f) γ hs ht B (fun k => (htst k).1)
  simp_rw [fun x => (earning_sum γ hn hs ht B x).tsum_eq, ← he, integral_add hj hm, hz,
    add_zero, ← dot_right ν hγ.le, ← fun k => (htst k).2] at lim
  intro k
  have hx := best ν hγ hg h (fun j => disk_const (radialMode t s j)) hu lim k
  exact ⟨hx.1, fun hlt => ⟨u k, hu k, hv k, hx.2 hlt⟩⟩

end Thermal.Angle
