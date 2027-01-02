/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingEntropyBounds

@[expose] public section

/-!
# Quantitative entropy price of the exceptional component
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m n : ℕ} {v u : Circle → ℝ}
  {B γ p c L g : ℝ} {w : Window m}

private theorem endpoint_interpolation
    (ν : Measure Circle) (γ : ℝ) (P : (Fin n → Circle) → ℝ) :
    Stability.joint ν γ P = (1 - γ) * Stability.joint ν 0 P + γ * Stability.joint ν 1 P +
      angleCost n γ - ((1 - γ) * angleCost n 0 + γ * angleCost n 1) := by
  unfold Stability.joint
  ring

/-- A single upper cost works for every law along the chosen temperatures.
Use only the archived marginal estimates at the two fixed endpoints. -/
theorem marginal_budget_moving (ν : Measure Circle) [ν.IsHaarMeasure] (hn : 0 < n)
    {γ : ℕ → ℝ} (hg : 0 < g) (hg' : g < 1) (hγ : Tendsto γ atTop (𝓝 g)) :
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → marginal ν n ρ ≤ Stability.joint ν (γ k) P + B := by
  obtain ⟨A, -, hA⟩ := marginal_budget ν hn (le_refl 0)
  obtain ⟨C, -, hC⟩ := marginal_budget ν hn zero_le_one
  let R (t : ℝ) := (1 - t) * (A + angleCost n 0) + t * (C + angleCost n 1) - angleCost n t
  have hr : ContinuousAt R g := by
    exact (((continuousAt_const.sub continuousAt_id).mul_const _).add
      (continuousAt_id.mul_const _)).sub (angleCost_continuousAt n hg.le)
  refine ⟨R g + 1, ?_⟩
  filter_upwards [hγ.eventually_const_lt hg, hγ.eventually_lt_const hg',
    (hr.tendsto.comp hγ).eventually_lt_const (lt_add_one _)] with k hl hu hh P ρ d
  change R (γ k) < _ at hh
  refine le_trans ?_ (add_le_add_right hh.le (Stability.joint ν (γ k) P))
  rw [endpoint_interpolation]
  unfold R
  linarith only [mul_le_mul_of_nonneg_left (hA P ρ d) (sub_nonneg.mpr hu.le),
    mul_le_mul_of_nonneg_left (hC P ρ d) hl.le]

/-- Reserve the exceptional conditional deficit and the full error of its
interaction with the retained component. -/
def exceptionPrice (m : ℕ) (γ L x p : ℝ) : ℝ :=
  p * threshold (m + 1) γ + L * (width x + p) + binEntropy p

/-- Total relative entropy allowed when restoring both groups. -/
def fullPrice (ν : Measure Circle) (m : ℕ) (γ B L x p H : ℝ) : ℝ :=
  H + (2 * exceptionPrice m γ L x p +
    p * (B + γ * (3 * ((m + 1 : ℕ) : ℝ) * keptPotentialCost ν m x))) / γ +
    p * (((m + 1 : ℕ) : ℝ) * (x + log 16384 + 2 * log 2))

theorem Selected.conditional_price [IsFiniteMeasure ν] (s : Selected ν γ c L w)
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hg : γ ≤ 1)
    {T : (Fin (m + 1) → Circle) → ℝ} (du : CircleData ν w.Q u)
    (dv : CircleData ν T v) (ru : LogReference ν u w.ρ) (rv : LogReference ν v w.ρ)
    (hid : deficit ν γ w.P w.ρ =
        (1 - w.p) * deficit ν γ w.Q u + w.p * deficit ν γ T v - binEntropy w.p +
          γ * w.p * (1 - w.p) * differenceEnergy ν v u +
          (1 - γ) * ((1 - w.p) * relative ν u w.ρ + w.p * relative ν v w.ρ)) :
    w.p * deficit ν γ T v + γ * w.p * (1 - w.p) * differenceEnergy ν v u ≤
      exceptionPrice m γ L w.x w.p := by
  have hq : 0 ≤ 1 - w.p := by linarith only [s.hq]
  have hd := s.data.density_integrable (Nat.succ_pos m)
  have hu := ru.nonneg (profile_of_law (Nat.succ_pos m) du) hd
    (du.mass_eq.trans s.data.mass_eq.symm)
  have hv := rv.nonneg (profile_of_law (Nat.succ_pos m) dv) hd
    (dv.mass_eq.trans s.data.mass_eq.symm)
  have hr := mul_nonneg (sub_nonneg.mpr hg)
    (add_nonneg (mul_nonneg hq hu) (mul_nonneg s.hp hv))
  have hl := mul_le_mul_of_nonneg_left s.price hq
  rw [deficit_intensity γ _ (same_intensity s.law du)] at hl
  have hs := mul_nonneg s.hp (mul_nonneg hL
    (add_nonneg (show 0 ≤ width w.x from (exp_pos _).le) s.hp))
  rw [exceptionPrice]
  linarith only [hl, s.sub, hid, hr, hs, mul_nonneg hq (mul_nonneg hc s.hh)]

variable [ν.IsHaarMeasure]

theorem Selected.exceptional_charge (s : Selected ν γ c L w)
    (hν : ν.real univ = 2 * π) (hm : 0 < m) (hγ : 0 < γ) (hg : γ < 1)
    {T : (Fin (m + 1) → Circle) → ℝ} (du : CircleData ν w.Q u)
    (dv : CircleData ν T v) (hB : marginal ν (m + 1) v ≤ Stability.joint ν γ T + B)
    (hprice : w.p * deficit ν γ T v + γ * w.p * (1 - w.p) * differenceEnergy ν v u ≤
      exceptionPrice m γ L w.x w.p) :
    (1 - w.p) * w.H + w.p * (marginal ν (m + 1) v +
      ((m + 1 : ℕ) : ℝ) * (w.x + log 16384 + 2 * log 2)) ≤
      fullPrice ν m γ B L w.x w.p w.H := by
  have hn := Nat.succ_pos m
  have hE := exceptional_energy (profile_of_law hn du) (profile_of_law hn dv)
    du.mass_eq dv.mass_eq (s.kept_potential hν hm du)
  have hD := differenceEnergy_nonneg (profile_of_law hn dv) (profile_of_law hn du)
  have ht := mul_nonneg s.hp (dv.nonneg hν hγ hg hn)
  have hs := mul_nonneg (mul_nonneg (mul_nonneg hγ.le s.hp)
    (show 0 ≤ 1 - 2 * w.p by linarith only [s.hq])) hD
  have hl : w.p * marginal ν (m + 1) v ≤ (2 * exceptionPrice m γ L w.x w.p +
      w.p * (B + γ * (3 * ((m + 1 : ℕ) : ℝ) * keptPotentialCost ν m w.x))) / γ := by
    apply (le_div_iff₀ hγ).mpr
    have hd := deficit_eq ν γ hn T v
    change deficit ν γ T v = Stability.joint ν γ T - _ - γ * pairing ν v v at hd
    linarith only [mul_le_mul_of_nonneg_left hE (mul_nonneg hγ.le s.hp), hprice, ht, hs,
      mul_le_mul_of_nonneg_left hB s.hp, congrArg (w.p * ·) hd]
  rw [fullPrice]
  linarith only [hl, mul_nonneg s.hp s.hh]

omit [ν.IsHaarMeasure] in
private theorem enlarge_fit {A H : ℝ} {a b : ℂ} (fit : pairFit ν m u a b H) (h : H ≤ A) :
    pairFit ν m u a b A := by
  obtain ⟨f, g, df, dg, hf, hg, hu, hh⟩ := fit
  exact ⟨f, g, df, dg, hf, hg, hu, hh.trans h⟩

/-- The selected conditional fit extends to the whole measured intensity
with a controlled exceptional entropy cost. -/
theorem Selected.full_fit (s : Selected ν γ c L w)
    (hν : ν.real univ = 2 * π) (hm : 0 < m) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hγ : 0 < γ) (hg : γ < 1) (hB : ∀ (T : (Fin (m + 1) → Circle) → ℝ) (v : Circle → ℝ),
      CircleData ν T v → marginal ν (m + 1) v ≤ Stability.joint ν γ T + B) :
    pairFit ν m w.ρ w.a w.b (fullPrice ν m γ B L w.x w.p w.H) := by
  have hn := Nat.succ_pos m
  rcases s.hp.eq_or_lt with hz | hp
  · have hu := s.law
    rw [Window.Q, retained, ite_eq_left hz.symm] at hu
    refine enlarge_fit (s.fit.change (same_intensity hu s.data)) ?_
    simp only [fullPrice, exceptionPrice, ← hz, binEntropy_zero, zero_mul, zero_add, add_zero]
    exact le_add_of_nonneg_right (div_nonneg
      (mul_nonneg two_pos.le (mul_nonneg hL (exp_pos _).le)) hγ.le)
  have hq : w.p < 1 := by linarith only [s.hq]
  obtain ⟨u, v, du, dv, he, ru, rv, hid⟩ :=
    conditional_deficit γ hn s.data w.meas s.mass hp hq
  have du' : CircleData ν w.Q u := by rw [Window.Q, retained, ite_eq_right hp.ne']; exact du
  have hh := s.conditional_price hc hL hg.le du' dv ru rv
    (by rw [Window.Q, retained, ite_eq_right hp.ne']; exact hid)
  have ht := s.exceptional_charge hν hm hγ hg du' dv (hB _ _ dv) hh
  have hv := dv.mass_eq
  have ha := relative_exception hn s.ha (profile_of_law hn dv) hv s.widths.1
  have hb := relative_exception hn s.hb (profile_of_law hn dv) hv s.widths.2
  push_cast at ha hb hv ht
  exact enlarge_fit (restore_fit hm hp hq s.ha s.hb (profile_of_law hn s.data)
    (profile_of_law hn dv) hv he (s.fit.change (same_intensity s.law du')) ha hb) ht

omit [ν.IsHaarMeasure] in
/-- With the empty exceptional set, the returned fit applies to the original
law itself. No preservation of the conditional deficit is required. -/
theorem return_full_fit [IsFiniteMeasure ν] {P Q : (Fin (m + 1) → Circle) → ℝ}
    {ρ : Circle → ℝ} {a b : ℂ} {H : ℝ} (ret : returnsFits ν P Q)
    (d : CircleData ν P ρ) (dq : CircleData ν Q u) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (fit : pairFit ν m u a b H) :
    ∃ α β : ℂ, ‖α‖ < 1 ∧ ‖β‖ < 1 ∧ separation α β = separation a b ∧
      pairFit ν m ρ α β H := by
  obtain ⟨A, -, -, k⟩ := ret ∅ MeasurableSet.empty
  obtain ⟨α, β, v, hα, hβ, he, dv, hf⟩ := k 0 H a b u ha hb
    (by simpa only [retained, ite_true] using dq) fit
  simp only [retained, ite_true] at dv
  exact ⟨α, β, hα, hβ, he, hf.change (same_intensity dv d)⟩

end Thermal.Stability.Rate.Leading
