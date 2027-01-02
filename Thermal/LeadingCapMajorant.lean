/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapDensity

@[expose] public section

/-!
# An integrable product for domination of the singular block

The one-coordinate integrability statement follows already from the
positive value of the one-particle moment. No collision exclusion is
needed to tensor this majorant.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

variable (ν : Measure Circle) [ν.IsHaarMeasure] {s : ℝ}

theorem avoid_pole (n : ℕ) (p : Circle) :
    ∀ᵐ x ∂configBase ν n, ∀ i, x i ≠ p := by
  let _ := Weighted.haar_nullSingleton ν
  exact ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin n => ν) i p

theorem chord_integral_pos (p : Circle) (hs : -(1 / 2) < s) :
    0 < ∫ z, dist z p ^ (2 * s) ∂ν := by
  have hd (x : Fin 1 → Circle) : chordProduct x = 1 := by
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
    exact (Finset.mem_Ioi.mp hj).ne.elim (Subsingleton.elim i j)
  have hp := Morris.power_pos ν one_pos 1 hs
  unfold Morris.power at hp
  simp_rw [hd, Real.one_rpow, one_mul, ← Morris.magnitude_power (1 : Circle) s, one_mul] at hp
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin 1) (z : Circle) => dist z 1 ^ (2 * s))] at hp
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at hp
  rw [← integral_mul_left_eq_self _ p]
  have h (z : Circle) : dist (p * z) p = dist z 1 := by
    change dist (↑(p * z) : ℂ) (p : ℂ) = dist (z : ℂ) ((1 : Circle) : ℂ)
    rw [Complex.dist_eq, Complex.dist_eq, Circle.coe_mul, Circle.coe_one,
      show (p : ℂ) * z - p = p * ((z : ℂ) - 1) by ring, norm_mul, Circle.norm_coe, one_mul]
  simp_rw [h]
  exact hp

theorem chord_product_integrable (n : ℕ) (p : Circle) (hs : -(1 / 2) < s) :
    Integrable (fun x : Fin n → Circle => ∏ i, dist (x i) p ^ (2 * s)) (configBase ν n) := by
  have h : 0 < ∫ x : Fin n → Circle, ∏ i, dist (x i) p ^ (2 * s) ∂configBase ν n := by
    rw [configBase, integral_fintype_prod_eq_prod
      (fun (_ : Fin n) (z : Circle) => dist z p ^ (2 * s))]
    exact Finset.prod_pos fun _ _ => chord_integral_pos ν p hs
  exact of_not_not fun hi => h.ne' (integral_undef hi)

variable {a : ℂ} {p : Circle} {c γ g : ℝ} {n : ℕ}

theorem product_bound (ha : ‖a‖ < 1) (hr : radial a p) (hc : 0 ≤ c)
    (hγ : 0 ≤ γ) (hl : γ ≤ g) (hg : g ≤ 1 / 2) {x : Fin n → Circle}
    (hy : ∀ i, x i ≠ p) (hz : ∀ i, 3 / 4 ≤ dist (move a (x i)) p) :
    (∏ i, factor a c γ (x i)) ≤
      (16 * (1 + c * 64)) ^ n * ∏ i, dist (x i) p ^ (2 * -g) := by
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => (factor_pos ha hc γ (x i)).le)
    (fun i _ => factor_bound ha hr hc hγ hl hg (hy i) (hz i))
  rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h

end Thermal.Stability.Rate.Leading.Cap
