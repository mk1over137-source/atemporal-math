/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingSharpPrice
public import Thermal.LeadingCutLaw

@[expose] public section

/-!
# The two-cap event has coefficient one
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {g c L C : ℝ} {γ : ℕ → ℝ} {w : ℕ → Window m}

theorem remainder_zero {n : ℕ} {p : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 0)) (hg : 0 < g) (hγ : Tendsto γ atTop (𝓝 g)) :
    Tendsto (fun j => priceRemainder (p j) (threshold n (γ j))) atTop (𝓝 0) := by
  have h := (binEntropy_continuous.tendsto _).comp hp
  have ht := (threshold_continuousAt n hg.le).tendsto.comp hγ
  have he := (h.add (hp.mul ht)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hp) (by norm_num)
  rw [binEntropy_zero, zero_mul, zero_add, zero_div] at he
  exact he

variable (a : Track ν γ w g c L C) {δ : ℝ} {u : ℕ → Circle → ℝ}
include a

theorem Track.cut_price (hd₀ : 0 < δ) (hd₁ : δ < 1 / 2)
    (hd : ∀ᶠ j in atTop, CircleData ν (keep ν (w j) δ) (u j)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop,
      deficit ν (γ j) (keep ν (w j) δ) (u j) - deficit ν (γ j) (w j).P (w j).ρ +
        (1 - γ j) * (∫ z in beltG δ, (w j).ρ z ∂ν) ≤
      excluded ν (w j) (γ j) δ + ε * budget γ w j := by
  obtain ⟨D, hD, h⟩ := a.omitted hd₀ hd₁
  have hp := a.lost_zero hd₀ hd₁
  have hr := remainder_zero (n := m + 1) hp a.hg a.param
  let r := ε / D / 2
  have h₁ : 0 < r := half_pos (div_pos he hD)
  have hn : 0 < 4 * ((m + 1 : ℕ) : ℝ) := by positivity
  have h₂ := a.keep_potential hd₀ hd₁ hd (div_pos h₁ hn)
  filter_upwards [hr.eventually_lt_const h₁, h₂, hd, h, hp.eventually_lt_const zero_lt_one,
    a.param.eventually (Ioo_mem_nhds a.hg a.hl)] with j hj ht hdj hj' hq hg
  have s := a.sel j
  have hm := a.lost_nn δ j
  have hs := narrow_support s.data (δ := δ) rfl hdj
  have hc := exclusion_price a.mass (Nat.succ_pos m) hg.1 hg.2 s.data s.sub
    (outside_meas m δ) rfl hm hq hdj (measurable_beltG δ) hs
    (balanced_profile ν m s.hx) (balancedPool_mass a.mass m s.hx) ht
  rw [mul_div_cancel₀ _ hn.ne'] at hc
  unfold excluded balancedW
  rw [integral_const_mul]
  refine hc.trans (add_le_add_right ?_ _)
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add hj.le (mul_le_of_le_one_left h₁.le hg.2.le)) hm
  rw [show r + r = ε / D from add_halves _] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right hj'.2 (div_pos he hD).le).trans_eq ?_)
  field_simp

end Thermal.Stability.Rate.Leading
