/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Residue counts for an integer matrix on a bounded box

The adjugate converts equality modulo a power of two into equality of
each scaled coordinate modulo the same power. Keeping the quotient as a
second coordinate counts residue fibres and integer representatives at once.
-/

namespace DyadicPack

open Matrix Finset

variable {h k r M q : ℕ}

theorem cancel_det {d x : ℤ} (hd : ¬ (2:ℤ)^(h+1) ∣ d)
    (hm : (2:ℤ)^k ∣ d*x) : (2:ℤ)^k ∣ 2^h*x := by
  induction h generalizing x d with
  | zero =>
    simp only [zero_add,pow_one] at hd
    simpa using Int.prime_two.pow_dvd_of_dvd_mul_left k hd hm
  | succ h ih =>
    by_cases ht : 2 ∣ d
    · obtain ⟨u,rfl⟩ := ht
      have hu : ¬ (2:ℤ)^(h+1) ∣ u := fun e => hd (by
        rw [pow_succ']
        exact mul_dvd_mul_left _ e)
      rw [pow_succ,mul_assoc]
      apply ih hu
      rwa [← mul_assoc, mul_comm u]
    · exact dvd_mul_of_dvd_right (Int.prime_two.pow_dvd_of_dvd_mul_left k ht hm) _

/-- Matrix-vector product in the dyadic residue space. -/
def residue (q : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℤ)
    (i : Fin r) : ZMod q := (A *ᵥ x) i

variable {A : Matrix (Fin r) (Fin r) ℤ} {x y : Fin r → ℤ}

theorem scaled_collision (hd : ¬ (2:ℤ)^(h+1) ∣ A.det)
    (he : residue (2^k) A x = residue (2^k) A y) (i : Fin r) :
    (2:ℤ)^k ∣ 2^h * (x i-y i) := by
  have hw (j) : (2:ℤ)^k ∣ (A *ᵥ (x-y)) j := by
    rw [mulVec_sub,Pi.sub_apply]
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^k)).mp
      ((Int.cast_sub ((A *ᵥ x) j) ((A *ᵥ y) j)).trans (sub_eq_zero.mpr (congrFun he j)))
    simpa using hh
  have hz : (2:ℤ)^k ∣ (A.adjugate *ᵥ (A *ᵥ (x-y))) i :=
    dvd_sum (s := univ) fun j _ => dvd_mul_of_dvd_right (hw j) (A.adjugate i j)
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,
    smul_eq_mul,Pi.sub_apply] at hz
  exact cancel_det hd hz

/-- Quotient index of a signed coordinate after translating by the box radius. -/
def bin (q h M : ℕ) (x : ℤ) : ℤ := 2^h * (x+M) / q

theorem bin_bounds {a : ℤ} (ha : |a| ≤ M) (hq : 0 < q) (h : ℕ) :
    bin q h M a ∈ Icc (0:ℤ) ((2^h * (2*M) / q : ℕ) : ℤ) := by
  obtain ⟨hl,hr⟩ := abs_le.mp ha
  simp only [bin,mem_Icc,Int.natCast_ediv,Int.natCast_mul,Int.natCast_pow]
  constructor
  · exact Int.ediv_nonneg (mul_nonneg (by positivity) (by omega)) (by omega)
  apply Int.ediv_le_ediv (by omega)
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)

theorem bin_injective {a b : ℤ} (hc : (q:ℤ) ∣ 2^h * (a-b))
    (he : bin q h M a = bin q h M b) : a = b := by
  let u := (2:ℤ)^h * (a+M)
  let v := (2:ℤ)^h * (b+M)
  have h₁ : u % q = v % q := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    simpa only [u,v,← mul_sub,add_sub_add_right_eq_sub] using hc
  have h₂ : u / q = v / q := he
  have eq : u = v := by
    calc
      _ = u % q + q * (u / q) := (Int.emod_add_mul_ediv _ _).symm
      _ = _ := by rw [h₁,h₂, Int.emod_add_mul_ediv]
  exact add_right_cancel (mul_left_cancel₀ (by positivity : (2:ℤ)^h ≠ 0) eq)

/-- Count vectors whose residue image lies coordinatewise in S. -/
theorem box_bound (hd : ¬ (2:ℤ)^(h+1) ∣ A.det) (B : Finset (Fin r → ℤ))
    (S : Finset (ZMod (2^k))) (hb : ∀ x ∈ B, ∀ i, |x i| ≤ M)
    (hs : ∀ x ∈ B, ∀ i, residue (2^k) A x i ∈ S) :
    #B ≤ (#S * (2^h * (2*M) / 2^k + 1)) ^ r := by
  let N := 2^h * (2*M) / 2^k
  let T := Icc (0 : ℤ) (N:ℤ)
  let f (x : B) (i : Fin r) : S × T :=
    (⟨residue (2^k) A x.val i,hs _ x.property i⟩,
      ⟨bin (2^k) h M (x.val i), bin_bounds (hb _ x.property i) (by positivity) _⟩)
  have hf : Function.Injective f := by
    intro x y he
    have hr : residue (2^k) A x.val = residue (2^k) A y.val :=
      funext fun i => congrArg (fun z : S × T => z.1.val) (congrFun he i)
    apply Subtype.ext
    funext i
    apply bin_injective (q := 2^k) (h := h) (M := M)
    · simpa using scaled_collision hd hr i
    · exact congrArg (fun z : S × T => z.2.val) (congrFun he i)
  have ht : #T = N+1 := by simp [T,Int.card_Icc]
  simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,ht]
    using Fintype.card_le_of_injective f hf

end DyadicPack
