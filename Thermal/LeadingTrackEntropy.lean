/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTrack
public import Thermal.LeadingRetainEntropy

@[expose] public section

/-!
# Convergence of the full intensity entropy at nominal centres
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {g c L C : ℝ} {γ : ℕ → ℝ} {w : ℕ → Window m}

theorem nominal_nonneg {P : (Fin (m + 1) → Circle) → ℝ} {u : Circle → ℝ} {x : ℝ}
    (hν : ν.real univ = 2 * π) (hx : 0 ≤ x) (d : CircleData ν P u) :
    0 ≤ relative ν u (balancedPool m x) := by
  have a := profile_of_law (Nat.succ_pos m) d
  have b := reference_continuous (balancedPool_continuous m hx) (balancedPool_pos m hx) a.mass
  exact b.nonneg a (balanced_profile ν m hx).mass (d.mass_eq.trans (balancedPool_mass hν m hx).symm)

theorem Track.relative_limit (a : Track ν γ w g c L C) :
    Tendsto (fun j => relative ν (w j).ρ (balancedPool m (w j).x)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := marginal_budget_moving ν (Nat.succ_pos m) a.hg a.hl a.param
  have h := drop_square a.depth
    (fullPrice_decay a.hm a.hg a.hl a.param a.depth a.sel a.small B)
  refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall fun j =>
    hr.trans_le (nominal_nonneg a.mass (a.sel j).hx (a.sel j).data), ?_⟩
  intro r hr
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hR := one_lt_exp_iff.mpr (div_pos (half_pos hr) hm)
  filter_upwards [hB, h.eventually_lt_const (half_pos hr), a.factor hR,
    a.param.eventually (Ioo_mem_nhds a.hg a.hl)] with j bj hj fj gj
  have s := a.sel j
  have hf := s.full_fit a.mass a.hm a.hc.le a.hL.le gj.1 gj.2 bj
  have hf' := nominal_fit a.hm s fj (exp_pos _) hf
  have ha := poleAt_internal s.hx
  have hb : ‖-poleAt (w j).x‖ < 1 := by rwa [norm_neg]
  have he := hf'.entropy a.hm ha hb (profile_of_law (Nat.succ_pos m) s.data)
  rw [log_exp, mul_div_cancel₀ _ hm.ne'] at he
  exact he.trans_lt (by linarith only [hj])

end Thermal.Stability.Rate.Leading
