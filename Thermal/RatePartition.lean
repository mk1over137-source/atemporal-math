/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateEnvelope
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

/-!
# Disjoint conditioning for the finite circle deficit

The joint supports are disjoint. The two marginal profiles can overlap.
Keep both marginal relative entropies and the full energy of the difference.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

/-- Density of the binary mixture with mass p on the second component. -/
def mix {X : Type*} (p : ℝ) (u v : X → ℝ) (x : X) := (1 - p) * u x + p * v x

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g k : X → ℝ} {p : ℝ}

private theorem mix_integral (p : ℝ) (hf : Integrable (fun x => f x * k x) μ)
    (hg : Integrable (fun x => g x * k x) μ) :
    (∫ x, mix p f g x * k x ∂μ) =
      (1 - p) * (∫ x, f x * k x ∂μ) + p * ∫ x, g x * k x ∂μ := by
  simp_rw [mix, add_mul, mul_assoc]
  rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul]

private theorem portion (hf : ∀ x, 0 ≤ f x) (h1 : ∫ x, f x ∂μ = 1)
    (he : Integrable (fun x => f x * log (f x)) μ) (hp : 0 < p) :
    let part x := p * f x * log (p * f x)
    Integrable part μ ∧ (∫ x, part x ∂μ) = p * log p + p * ∫ x, f x * log (f x) ∂μ := by
  have hi := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have eq : (fun x => p * f x * log (p * f x)) =
      fun x => p * log p * f x + p * (f x * log (f x)) := by
    funext x
    rcases (hf x).eq_or_lt with h | h
    · simp [← h]
    rw [log_mul hp.ne' h.ne']
    ring
  dsimp only
  rw [eq]
  refine ⟨(hi.const_mul _).add (he.const_mul _), ?_⟩
  rw [integral_add (hi.const_mul _) (he.const_mul _), integral_const_mul, integral_const_mul,
    h1, mul_one]

/-- Disjointness is needed only on the joint space. -/
theorem disjoint_entropy (hp : 0 < p) (hq : p < 1)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hf1 : ∫ x, f x ∂μ = 1)
    (hg1 : ∫ x, g x ∂μ = 1) (he : Integrable (fun x => f x * log (f x)) μ)
    (hh : Integrable (fun x => g x * log (g x)) μ)
    (hd : ∀ᵐ x ∂μ, f x = 0 ∨ g x = 0) :
    (∫ x, mix p f g x * log (mix p f g x) ∂μ) =
      (1 - p) * (∫ x, f x * log (f x) ∂μ) +
        p * (∫ x, g x * log (g x) ∂μ) - binEntropy p := by
  obtain ⟨hfi, ef⟩ := portion hf hf1 he (sub_pos.mpr hq)
  obtain ⟨hgi, eg⟩ := portion hg hg1 hh hp
  have eq : (fun x => mix p f g x * log (mix p f g x)) =ᵐ[μ] fun x =>
      (1 - p) * f x * log ((1 - p) * f x) + p * g x * log (p * g x) := by
    filter_upwards [hd] with x hx
    rcases hx with h | h <;> simp [mix, h]
  rw [integral_congr_ae eq, integral_add hfi hgi, ef, eg,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  ring

variable {ν : Measure Circle} {u v : Circle → ℝ}

theorem mix_references (hp : 0 < p) (hq : p < 1) (a : Profile ν u)
    (b : Profile ν v) (c : Profile ν (mix p u v)) :
    LogReference ν u (mix p u v) ∧ LogReference ν v (mix p u v) :=
  ⟨LogReference.of_mul_le a c (sub_pos.mpr hq)
      (fun z => le_add_of_nonneg_right (mul_nonneg hp.le (b.nn z))),
    LogReference.of_mul_le b c hp
      (fun z => le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hq.le) (a.nn z)))⟩

theorem marginal_balance (hp : 0 < p) (hq : p < 1) (a : Profile ν u)
    (b : Profile ν v) (c : Profile ν (mix p u v)) :
    let w := mix p u v
    (∫ z, w z * log (w z) ∂ν) + (1 - p) * relative ν u w + p * relative ν v w =
      (1 - p) * (∫ z, u z * log (u z) ∂ν) + p * ∫ z, v z * log (v z) ∂ν := by
  obtain ⟨r, t⟩ := mix_references hp hq a b c
  dsimp only
  rw [(relative_eq a.nn (ae_of_all _ r.support) a.ent r.cross).2,
    (relative_eq b.nn (ae_of_all _ t.support) b.ent t.cross).2,
    mix_integral (k := fun z => log (mix p u v z)) p r.cross t.cross]
  ring

variable [ν.IsHaarMeasure]

theorem energy_balance (p : ℝ) (a : Profile ν u) (b : Profile ν v)
    (c : Profile ν (mix p u v)) :
    pairing ν (mix p u v) (mix p u v) + p * (1 - p) * differenceEnergy ν v u =
      (1 - p) * pairing ν u u + p * pairing ν v v := by
  have aux {w : Circle → ℝ} (d : Profile ν w) :
      pairing ν (mix p u v) w = (1 - p) * pairing ν u w + p * pairing ν v w :=
    mix_integral (k := circlePotential ν w) p (a.pair_integrable d) (b.pair_integrable d)
  rw [aux c, pairing_comm a c, pairing_comm b c, aux a, aux b, pairing_comm a b,
    differenceEnergy]
  ring

variable {n : ℕ} {Q T : (Fin n → Circle) → ℝ}

/-- The deficit identity for the two conditional densities. Only the component
laws and the marginal entropy of the mixture need to be supplied. -/
theorem mix_deficit (γ : ℝ) (hn : 0 < n) (hp : 0 < p) (hq : p < 1)
    (d : CircleData ν Q u) (e : CircleData ν T v) (c : Profile ν (mix p u v))
    (hd : ∀ᵐ x ∂Measure.pi (fun _ => ν), Q x = 0 ∨ T x = 0) :
    let w := mix p u v
    deficit ν γ (mix p Q T) w =
      (1 - p) * deficit ν γ Q u + p * deficit ν γ T v - binEntropy p +
        γ * p * (1 - p) * differenceEnergy ν v u +
        (1 - γ) * ((1 - p) * relative ν u w + p * relative ν v w) := by
  have a := profile_of_law hn d
  have b := profile_of_law hn e
  have hm := marginal_balance hp hq a b c
  have hD := energy_balance p a b c
  unfold pairing at hD
  dsimp only at hm
  dsimp only [deficit]
  rw [disjoint_entropy hp hq d.hp e.hp d.h1 e.h1 d.hE e.hE hd,
    mix_integral (k := pairSum) p d.hH e.hH]
  linarith only [congrArg (fun y => γ * y) hD, congrArg (fun y => (1 - γ) * y) hm]

end Thermal.Stability.Rate
