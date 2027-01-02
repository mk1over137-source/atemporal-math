/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.Weighted
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Recovering one value from sums on configurations

Adjoin a point y and compare the original n-tuple with the n tuples obtained
by replacing one coordinate by y. The minimum of the n+1 weights is almost
everywhere positive. Its integral over the tuple is independent of y by
simultaneous rotation. Each replacement preserves product integrals.
-/

open MeasureTheory Function Set

noncomputable section

namespace Thermal

namespace Separation

variable {n : ℕ} {w : (Fin n → Circle) → ℝ}

/-- Minimum of the original weight and all single replacements. -/
private def common (hn : 0 < n) (w : (Fin n → Circle) → ℝ)
    (y : Circle) (x : Fin n → Circle) : ℝ :=
  min (w x) (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i => w (update x i y))

private theorem common_continuous (hn : 0 < n) (hc : Continuous w) :
    Continuous (uncurry (common hn w)) := by
  refine (hc.comp continuous_snd).min ?_
  exact Continuous.finset_inf'_apply _
    (f := fun i (p : Circle × (Fin n → Circle)) => w (update p.2 i p.1)) fun i _ =>
      hc.comp (continuous_snd.update i continuous_fst)

private theorem common_nonneg (hn : 0 < n) (hw : 0 ≤ w)
    (y : Circle) (x : Fin n → Circle) : 0 ≤ common hn w y x :=
  le_min (hw x) (Finset.le_inf' _ _ fun _ _ => hw _)

private theorem replace_injective {x : Fin n → Circle} (hx : Injective x)
    {y : Circle} (hy : ∀ j, x j ≠ y) (i : Fin n) : Injective (update x i y) := by
  intro j k hjk
  by_cases hj : j = i
  · subst j
    by_contra h
    rw [update_self, update_of_ne (Ne.symm h)] at hjk
    exact hy k hjk.symm
  by_cases hk : k = i
  · subst k
    rw [update_of_ne hj, update_self] at hjk
    exact (hy j hjk).elim
  rw [update_of_ne hj, update_of_ne hk] at hjk
  exact hx hjk

private theorem common_mass_pos (ν : Measure Circle) [ν.IsHaarMeasure] (hn : 0 < n)
    (hc : Continuous w) (hw : 0 ≤ w) (hp : ∀ x, Injective x → 0 < w x) :
    0 < ∫ x, common hn w 1 x ∂Measure.pi (fun _ => ν) := by
  let := Weighted.haar_nullSingleton ν
  let μ := Measure.pi (fun _ : Fin n => ν)
  have ha : ∀ᵐ x : Fin n → Circle ∂μ, ∀ i, x i ≠ 1 :=
    ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ => ν) i 1
  obtain ⟨x, hx, h1⟩ := ((distinct_ae ν).and ha).exists
  have hcont : Continuous (common hn w 1) :=
    (common_continuous hn hc).comp (continuous_const.prodMk continuous_id)
  refine integral_pos_of_integrable_nonneg_ne_zero hcont
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (common_nonneg hn hw 1) (x := x) ?_
  exact (lt_min (hp x hx) ((Finset.lt_inf'_iff _).mpr fun i _ =>
    hp _ (replace_injective hx h1 i))).ne'

private theorem common_mass_eq (ν : Measure Circle) [ν.IsHaarMeasure] (hn : 0 < n)
    (hr : ∀ (u : Circle) x, w ((fun _ => u) * x) = w x) (y : Circle) :
    (∫ x, common hn w y x ∂Measure.pi (fun _ => ν)) =
      ∫ x, common hn w 1 x ∂Measure.pi (fun _ => ν) := by
  rw [← integral_mul_left_eq_self (common hn w y) (fun _ => y)]
  have h (x : Fin n → Circle) (i : Fin n) :
      update ((fun _ => y) * x) i y = (fun _ => y) * update x i 1 := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, update_of_ne]
  simp only [common, h, hr]

private theorem replacement_integral (ν : Measure Circle) [ν.IsHaarMeasure] (i : Fin n)
    {g : (Fin n → Circle) → ℝ} (hg : Continuous g) :
    (∫ p, g (update p.2 i p.1) ∂ν.prod (Measure.pi fun _ => ν)) =
      ν.real univ * ∫ x, g x ∂Measure.pi (fun _ => ν) := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  let F := fun (u : Circle) (x : Fin n → Circle) => g (Pi.mulSingle i u * x)
  have hc : Continuous (uncurry F) :=
    hg.comp (((continuous_mulSingle (A := fun _ => Circle) i).comp continuous_fst).mul
      continuous_snd)
  have hf : Integrable (uncurry F) (ν.prod μ) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ (u : Circle) : (∫ x, F u x ∂μ) = ∫ x, g x ∂μ :=
    integral_mul_left_eq_self g (Pi.mulSingle i u)
  have h₂ (x : Fin n → Circle) : (∫ u, F u x ∂ν) = ∫ y, g (update x i y) ∂ν := by
    rw [← integral_mul_right_eq_self (fun y => g (update x i y)) (x i)]
    refine integral_congr_ae (ae_of_all ν fun u => ?_)
    apply congrArg g
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [Pi.mulSingle_eq_of_ne hj, update_of_ne hj]
  have h := integral_integral_swap hf
  simp_rw [h₁, h₂] at h
  rw [integral_const, smul_eq_mul] at h
  have hi : Integrable (fun p => g (update p.2 i p.1)) (ν.prod μ) :=
    (hg.comp (continuous_snd.update i continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact (integral_prod_symm _ hi).trans h.symm

private def total (v : Circle → ℂ) (x : Fin n → Circle) := ∑ i, v (x i)

private theorem recover (v : Circle → ℂ) (x : Fin n → Circle) (y : Circle) :
    (n : ℂ) * v y = (∑ i, total v (update x i y)) - ((n : ℂ) - 1) * total v x := by
  have he (i : Fin n) : total v (update x i y) = v y + total v x - v (x i) := by
    unfold total
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => v (x j)) (Finset.mem_univ i)]
    rw [update_self, Finset.sum_congr (s₁ := Finset.univ.erase i) rfl
      (g := fun j => v (x j)) (fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1])]
    abel
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold total
  ring

private theorem recovery_bound (hn : 0 < n) (v : Circle → ℂ) (x : Fin n → Circle)
    (y : Circle) : (n : ℝ) ^ 2 * ‖v y‖ ^ 2 ≤
    2 * n * ∑ i, ‖total v (update x i y)‖ ^ 2 +
      2 * ((n : ℝ) - 1) ^ 2 * ‖total v x‖ ^ 2 := by
  let f := fun i => total v (update x i y)
  have h : ‖∑ i, f i‖ ^ 2 ≤ (n : ℝ) * ∑ i, ‖f i‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ f) 2).trans ?_
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖f i‖))
  have h₁ : ‖(n : ℂ) - 1‖ = (n : ℝ) - 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hn')]
  have h₂ : (n : ℝ) * ‖v y‖ ≤ ‖∑ i, f i‖ + ((n : ℝ) - 1) * ‖total v x‖ := by
    rw [← h₁, ← Complex.norm_natCast, ← norm_mul, recover v x y, ← norm_mul]
    exact norm_sub_le _ _
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow] at h₃
  change _ ≤ 2 * n * ∑ i, ‖f i‖ ^ 2 + _
  nlinarith only [h₃, h, sq_nonneg (‖∑ i, f i‖ - ((n : ℝ) - 1) * ‖total v x‖)]

private theorem common_estimate (hn : 0 < n) (hw : 0 ≤ w) (v : Circle → ℂ)
    (x : Fin n → Circle) (y : Circle) :
    common hn w y x * ((n : ℝ) ^ 2 * ‖v y‖ ^ 2) ≤
    2 * n * ∑ i, w (update x i y) * ‖total v (update x i y)‖ ^ 2 +
      2 * ((n : ℝ) - 1) ^ 2 * (w x * ‖total v x‖ ^ 2) := by
  refine (mul_le_mul_of_nonneg_left (recovery_bound hn v x y)
    (common_nonneg hn hw y x)).trans ?_
  rw [mul_add, mul_left_comm, Finset.mul_sum, mul_left_comm (common hn w y x)]
  refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
    (by positivity)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · exact mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _)
      (Finset.inf'_le (fun j => w (update x j y)) (Finset.mem_univ i))) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)



private theorem integrated_cost (ν : Measure Circle) [ν.IsHaarMeasure]
    {g : (Fin n → Circle) → ℝ} (hg : Continuous g) (a b : ℝ) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let L := fun p : Circle × (Fin n → Circle) =>
      a * ∑ i, g (update p.2 i p.1) + b * g p.2
    Integrable L (ν.prod μ) ∧
      (∫ p, L p ∂ν.prod μ) = ((a * n + b) * ν.real univ) * ∫ x, g x ∂μ := by
  intro μ L
  let F := fun (i : Fin n) (p : Circle × (Fin n → Circle)) => g (update p.2 i p.1)
  have hi (i : Fin n) : Integrable (F i) (ν.prod μ) :=
    (hg.comp (continuous_snd.update i continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : Integrable (fun p => ∑ i, F i p) (ν.prod μ) :=
    integrable_finsetSum _ fun i _ => hi i
  have ht : Integrable (fun p => g p.2) (ν.prod μ) :=
    (hg.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨(hs.const_mul a).add (ht.const_mul b), ?_⟩
  have he (i : Fin n) : ∫ p, F i p ∂ν.prod μ = ν.real univ * ∫ x, g x ∂μ :=
    replacement_integral ν i hg
  unfold L
  change (∫ p, a * ∑ i, F i p + b * g p.2 ∂ν.prod μ) = _
  rw [integral_add (hs.const_mul a) (ht.const_mul b), integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => hi i), integral_prod _ ht]
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const,
    smul_eq_mul]
  ring

private theorem integrated_common (ν : Measure Circle) [ν.IsHaarMeasure] (hn : 0 < n)
    (hc : Continuous w) (hr : ∀ (u : Circle) x, w ((fun _ => u) * x) = w x)
    {v : Circle → ℂ} (hv : Continuous v) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let L := fun p : Circle × (Fin n → Circle) =>
      common hn w p.1 p.2 * ((n : ℝ) ^ 2 * ‖v p.1‖ ^ 2)
    Integrable L (ν.prod μ) ∧ (∫ p, L p ∂ν.prod μ) =
      ((∫ x, common hn w 1 x ∂μ) * (n : ℝ) ^ 2) * (∫ y, ‖v y‖ ^ 2 ∂ν) := by
  intro μ L
  have hcont : Continuous L :=
    (common_continuous hn hc).mul (continuous_const.mul ((hv.comp continuous_fst).norm.pow 2))
  have hi : Integrable L (ν.prod μ) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hi, ?_⟩
  rw [integral_prod L hi]
  have he (y : Circle) : (∫ x, L (y, x) ∂μ) =
      ((∫ x, common hn w 1 x ∂μ) * (n : ℝ) ^ 2) * ‖v y‖ ^ 2 := by
    dsimp only [L, μ]
    rw [integral_mul_const, common_mass_eq ν hn hr, mul_assoc]
  simp_rw [he]
  rw [integral_const_mul]

private theorem separation (ν : Measure Circle) [ν.IsHaarMeasure] (hn : 0 < n)
    (hc : Continuous w) (hw : 0 ≤ w) (hp : ∀ x, Injective x → 0 < w x)
    (hr : ∀ (u : Circle) x, w ((fun _ => u) * x) = w x) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Circle → ℂ, Continuous v →
      c * (∫ z, ‖v z‖ ^ 2 ∂ν) ≤
        ∫ x, w x * ‖∑ i, v (x i)‖ ^ 2 ∂Measure.pi (fun _ => ν) := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  let b := (2 * (n : ℝ) * n + 2 * ((n : ℝ) - 1) ^ 2) * ν.real univ
  have hm : 0 < ν.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos ν univ_nonempty).ne' (measure_ne_top _ _)
  have hb : 0 < b := by unfold b; positivity
  have hW : 0 < ∫ x, common hn w 1 x ∂μ := common_mass_pos ν hn hc hw hp
  refine ⟨((∫ x, common hn w 1 x ∂μ) * (n : ℝ) ^ 2) / b, by positivity, ?_⟩
  intro v hv
  let g := fun x => w x * ‖total v x‖ ^ 2
  have hg : Continuous g :=
    hc.mul ((continuous_finsetSum _ fun i _ => hv.comp (continuous_apply i)).norm.pow 2)
  obtain ⟨hl, el⟩ := integrated_common ν hn hc hr hv
  obtain ⟨hu, eu⟩ := integrated_cost ν hg (2 * (n : ℝ)) (2 * ((n : ℝ) - 1) ^ 2)
  have hi := integral_mono hl hu (fun p => common_estimate hn hw v p.2 p.1)
  rw [el, eu] at hi
  rw [div_mul_eq_mul_div, div_le_iff₀ hb, mul_comm _ b]
  exact hi

end Separation

/-- A continuous single-coordinate test is controlled in L² by the sum of its
values over the particles with the circular ensemble weight. -/
theorem sum_separation (ν : Measure Circle) [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ}
    (hn : 0 < n) (hγ : 0 ≤ γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Circle → ℂ, Continuous v →
      c * (∫ z, ‖v z‖ ^ 2 ∂ν) ≤
        ∫ x : Fin n → Circle, chordProduct x ^ (2 * γ) * ‖∑ i, v (x i)‖ ^ 2
          ∂Measure.pi (fun _ => ν) := by
  refine Separation.separation ν hn (Weighted.continuous_weight hγ)
    (fun x => Real.rpow_nonneg (chordProduct_nonneg x) _)
    (fun x hx => Real.rpow_pos_of_pos (chordProduct_pos hx) _) ?_
  intro u x
  rw [Weighted.chordProduct_rotate]

end Thermal
