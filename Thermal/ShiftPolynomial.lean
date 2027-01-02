/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The angular operators on polynomials

The target commutation relation is that of Lapointe and Vinet, arXiv:q-alg/9509003
§3.1. Compare the underlying polynomial formula in Tau Ceti, module
TauCeti.RingTheory.MvPolynomial.Dunkl, theorem dunkl_X_self_mul. This independent
Mathlib-only argument uses a quotient obtained by polynomial induction and
cancellation. The angular operator is multiplication by the corresponding
variable after application of the rational Dunkl operator.
-/

open MvPolynomial

namespace Thermal.Polynomial

variable {ι K : Type*} [DecidableEq ι] [CommRing K]

/-- Antisymmetrization vanishes to first order on the diagonal. -/
theorem swap_dvd (i j : ι) (p : MvPolynomial ι K) :
    X i - X j ∣ p - rename (Equiv.swap i j) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, ← sub_add_sub_comm]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hd : (X i - X j : MvPolynomial ι K) ∣ X n - X (Equiv.swap i j n) := by
      by_cases hi : n = i
      · simp [hi]
      by_cases hj : n = j
      · rw [hj, Equiv.swap_apply_right, ← neg_sub (X i)]
        exact dvd_neg.mpr (dvd_refl _)
      simp [Equiv.swap_apply_of_ne_of_ne hi hj]
    rw [map_mul, rename_X]
    let q := rename (Equiv.swap i j) p
    rw [show p * X n - q * X (Equiv.swap i j n) =
      (p - q) * X n + q * (X n - X (Equiv.swap i j n)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hd _)

variable [IsDomain K]

/-- The quotient by the difference of two variables, as a linear operator. -/
noncomputable def swapQuot (i j : ι) : Module.End K (MvPolynomial ι K) :=
  if hij : i = j then 0 else
  have hn : (X i - X j : MvPolynomial ι K) ≠ 0 :=
    sub_ne_zero.mpr (X_injective.ne hij)
  { toFun := fun p => (swap_dvd i j p).choose
    map_add' := by
      intro p q
      apply mul_left_cancel₀ hn
      rw [mul_add, ← (swap_dvd i j _).choose_spec, ← (swap_dvd i j _).choose_spec,
        ← (swap_dvd i j _).choose_spec, map_add, sub_add_sub_comm]
    map_smul' := by
      intro r p
      apply mul_left_cancel₀ hn
      rw [← (swap_dvd i j _).choose_spec, RingHom.id_apply, mul_smul_comm,
        ← (swap_dvd i j _).choose_spec, map_smul, smul_sub] }

/-- The quotient identity is a polynomial equality, including at collisions. -/
theorem swapQuot_spec (i j : ι) (p : MvPolynomial ι K) :
    (X i - X j) * swapQuot i j p = p - rename (Equiv.swap i j) p := by
  by_cases hij : i = j
  · simp [hij]
  rw [swapQuot, dite_eq_right hij]
  exact (swap_dvd i j p).choose_spec.symm

/-- When the differentiated variable multiplies the polynomial the
remainder of the divided difference is exactly the swapped polynomial. -/
theorem swapQuot_X_mul {i j : ι} (hij : i ≠ j) (p : MvPolynomial ι K) :
    swapQuot i j (X i * p) = X i * swapQuot i j p + rename (Equiv.swap i j) p := by
  have hn : (X i - X j : MvPolynomial ι K) ≠ 0 := sub_ne_zero.mpr (X_injective.ne hij)
  apply mul_left_cancel₀ hn
  rw [swapQuot_spec, map_mul, rename_X, Equiv.swap_apply_left, mul_add,
    mul_left_comm _ (X i) (swapQuot i j p), swapQuot_spec]
  ring

/-- Projection to degree d + 1 in the factorization forces the divided
difference of a homogeneous polynomial to have degree d. -/
theorem swapQuot_homogeneous (i j : ι) {d : ℕ}
    {p : MvPolynomial ι K} (hp : p.IsHomogeneous (d + 1)) :
    (swapQuot i j p).IsHomogeneous d := by
  by_cases hij : i = j
  · rw [swapQuot, dite_eq_left hij, LinearMap.zero_apply]
    exact isHomogeneous_zero _ _ _
  have hn : (X i - X j : MvPolynomial ι K) ≠ 0 := sub_ne_zero.mpr (X_injective.ne hij)
  have hq := (isHomogeneous_X K i).sub (isHomogeneous_X K j)
  have hf : (swapQuot i j p * (X i - X j)).IsHomogeneous (d + 1) := by
    rw [mul_comm, swapQuot_spec]
    exact hp.sub hp.rename_isHomogeneous
  have he := weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
    (f := swapQuot i j p) hq (Nat.le_add_left 1 d)
  rw [weightedHomogeneousComponent_eq_self hf, Nat.add_sub_cancel] at he
  exact (mul_right_cancel₀ hn he).symm ▸ homogeneousComponent_isHomogeneous d (swapQuot i j p)

variable [Fintype ι]

/-- Angular Dunkl operator on analytic polynomials, fixing the convention
that multiplication by the coordinate occurs after differentiation. -/
noncomputable def angular (γ : K) (i : ι) : Module.End K (MvPolynomial ι K) :=
  (LinearMap.mulLeft K (X i)).comp
    ((pderiv i).toLinearMap + γ • ∑ j ∈ Finset.univ.erase i, swapQuot i j)

/-- Evaluate the angular operator as the sum of a derivative and divided differences. -/
theorem angular_apply (γ : K) (i : ι) (p : MvPolynomial ι K) :
    angular γ i p = X i * (pderiv i p + γ • ∑ j ∈ Finset.univ.erase i, swapQuot i j p) := by
  simp [angular, LinearMap.sum_apply]

/-- The angular operator takes values in the range of multiplication by X i. -/
theorem angular_range (γ : K) (i : ι) (p : MvPolynomial ι K) :
    ∃ q, angular γ i p = X i * q :=
  ⟨_, angular_apply γ i p⟩

/-- On an invariant polynomial, all reflection terms disappear. -/
theorem angular_invariant (γ : K) (i : ι) {p : MvPolynomial ι K}
    (hp : ∀ j, rename (Equiv.swap i j) p = p) :
    angular γ i p = X i * pderiv i p := by
  have h (j : ι) (hj : j ∈ Finset.univ.erase i) : swapQuot i j p = 0 := by
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hn : (X i - X j : MvPolynomial ι K) ≠ 0 := sub_ne_zero.mpr (X_injective.ne hne)
    apply mul_left_cancel₀ hn
    rw [swapQuot_spec, hp, sub_self, mul_zero]
  rw [angular_apply, Finset.sum_eq_zero h, smul_zero, add_zero]

/-- Commutator in the diagonal-inclusive form used in the abstract shift system. -/
theorem angular_X_mul (γ : K) (i : ι) (p : MvPolynomial ι K) :
    angular γ i (X i * p) =
      X i * (angular γ i p + ((1 - γ) • p + γ • ∑ j, rename (Equiv.swap i j) p)) := by
  have h : (∑ j ∈ Finset.univ.erase i, swapQuot i j (X i * p)) =
      ∑ j ∈ Finset.univ.erase i, (X i * swapQuot i j p + rename (Equiv.swap i j) p) :=
    Finset.sum_congr rfl fun _ hj => swapQuot_X_mul (Finset.ne_of_mem_erase hj).symm p
  rw [angular_apply, pderiv_mul, pderiv_X_self, h, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_erase_eq_sub (f := fun j => rename (Equiv.swap i j) p) (Finset.mem_univ i),
    Equiv.swap_self, angular_apply]
  simp only [Equiv.coe_refl, rename_id_apply, smul_eq_C_mul, map_sub, map_one]
  ring

/-- Every angular operator preserves the full homogeneous block,
including nonsymmetric vectors. -/
theorem angular_homogeneous (γ : K) (i : ι) {d : ℕ}
    {p : MvPolynomial ι K} (hp : p.IsHomogeneous d) :
    (angular γ i p).IsHomogeneous d := by
  cases d with
  | zero =>
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp, angular_invariant γ i (fun _ => by simp), pderiv_C, mul_zero]
    exact isHomogeneous_zero _ _ _
  | succ d =>
    have hs : (∑ j ∈ Finset.univ.erase i, swapQuot i j p).IsHomogeneous d :=
      IsHomogeneous.sum _ _ _ fun j _ => swapQuot_homogeneous i j hp
    have hd : (pderiv i p).IsHomogeneous d := hp.pderiv
    rw [angular_apply, smul_eq_C_mul, mul_comm]
    exact (hd.add (hs.C_mul γ)).mul (isHomogeneous_X K i)

/-- For a symmetric homogeneous vector, the sum of all angular operators
is the degree operator. -/
theorem sum_angular (γ : K) {d : ℕ} {p : MvPolynomial ι K} (hp : p.IsHomogeneous d)
    (hs : ∀ i j, rename (Equiv.swap i j) p = p) :
    ∑ i, angular γ i p = d • p := by
  simp_rw [fun i => angular_invariant γ i (hs i)]
  exact hp.sum_X_mul_pderiv

end Thermal.Polynomial
