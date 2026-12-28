-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- Adapted from v3 (88417dd9481d309e49e7894b95a5f721a6781aad) on 27 December 2026.
-- Selected the layer proof, changed namespace and imports, and ported to Lean 4.37.1.
-- See third-party/goel/ for LICENSE, LICENSE-APACHE and NOTICE.
module

public import FccCharts
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
open Set Metric
namespace Fcc.Goel

/-- Points of close-packed layers with contact length one in integer coordinates; the last
coordinate is the layer. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- Integer triples for the two basal coordinates and the layer index. -/
abbrev Z3 := ℤ × ℤ × ℤ
/-- Physical position of an integer triple with nearest-neighbour distance one. -/
def pos (P : Z3) : E3 := !₂[(P.1 + P.2.1/2)/3, √3/6*P.2.1, √(2/3)*P.2.2]
/-- The six contacts in the layer, three contacts in the layer `k = ±1`, and the star of twelve, for
signs `ε`, `ε'` equal to `1` or `-1`. The star is hexagonal for `ε' = ε` and cubic for `ε' = -ε`. -/
def Hex : Finset Z3 := {(3,0,0),(-3,0,0),(0,3,0),(0,-3,0),(3,-3,0),(-3,3,0)}
/-- Three off-plane neighbours in layer k with signed shift ε. -/
def Cap (ε k : ℤ) : Finset Z3 := {(ε,ε,k),(ε,-2*ε,k),(-2*ε,ε,k)}
/-- Six planar neighbours together with upper and lower caps. -/
def Star (ε ε' : ℤ) : Finset Z3 := Hex ∪ Cap ε 1 ∪ Cap ε' (-1)
/-- The contact stars of FCC and HCP, and the vectors from `x` to its contacts in `X`. -/
def starF : Set E3 := pos '' (Star 1 (-1) : Set Z3)
/-- The hexagonal star with equal cap shifts. -/
def starH : Set E3 := pos '' (Star 1 1 : Set Z3)
/-- Relative position vectors to the unit neighbours of x in X. -/
def starOf (X : Set E3) (x : E3) : Set E3 := {v | x + v ∈ X ∧ ‖v‖ = 1}

/-- Hales, A proof of Fejes Tóth's conjecture on sphere packings with kissing number twelve,
Theorem 1, p. 1, with lengths halved: if every ball touches twelve others, every contact star is
the one of FCC or of HCP. -/
def Hales12 : Prop := ∀ X : Set E3, X.Nonempty → X.Pairwise (fun a b => 1 ≤ dist a b) →
  (∀ x ∈ X, {y ∈ X | dist x y = 1}.ncard = 12) →
  ∀ x ∈ X, ∃ g : E3 ≃ₗᵢ[ℝ] E3, starOf X x = g '' starF ∨ starOf X x = g '' starH

/-- Nine times the squared length in physical coordinates. -/
def N (P : Z3) : ℤ := P.1^2 + P.1*P.2.1 + P.2.1^2 + 6*P.2.2^2          -- 9·‖pos P‖²
/-- Eighteen times the inner product in physical coordinates. -/
def B (P Q : Z3) : ℤ := 2*P.1*Q.1 + P.1*Q.2.1 + P.2.1*Q.1 + 2*P.2.1*Q.2.1 + 12*P.2.2*Q.2.2
/-- Consecutive letters of the layer sequence are different. -/
def Adj (σ : ℤ → ZMod 3) : Prop := ∀ i, σ i ≠ σ (i+1)
/-- Both basal residues equal the letter at the given height. -/
def Site (σ : ℤ → ZMod 3) : Set Z3 := {P | (P.1 : ZMod 3) = σ P.2.2 ∧ (P.2.1 : ZMod 3) = σ P.2.2}
/-- The set of physical positions of a sequence of layers. -/
def Bar (σ : ℤ → ZMod 3) : Set E3 := pos '' Site σ

@[simp]
theorem pos_zero_apply (P : Z3) : pos P 0 = ((P.1 : ℝ) + P.2.1/2)/3 := rfl
@[simp]
theorem pos_one_apply (P : Z3) : pos P 1 = √3/6*P.2.1 := rfl
@[simp]
theorem pos_two_apply (P : Z3) : pos P 2 = √(2/3)*P.2.2 := rfl

theorem ext_three {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem pos_add (P Q : Z3) : pos (P + Q) = pos P + pos Q := by
  ext i
  fin_cases i <;> simp <;> ring

/-- The position map as an additive homomorphism. -/
def posHom : Z3 →+ E3 := AddMonoidHom.mk' pos pos_add

@[simp]
theorem posHom_apply (P : Z3) : posHom P = pos P := rfl
@[simp]
theorem pos_zero : pos 0 = 0 := posHom.map_zero
theorem pos_neg (P : Z3) : pos (-P) = -pos P := posHom.map_neg P
theorem pos_sub (P Q : Z3) : pos (P - Q) = pos P - pos Q := posHom.map_sub P Q

theorem sq_sqrt_three : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
theorem sq_sqrt_two_thirds : √(2/3) * √(2/3) = (2/3 : ℝ) := Real.mul_self_sqrt (by norm_num)
theorem sqrt_two_thirds_pos : 0 < √(2/3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)

theorem inner_three (x y : E3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

theorem norm_sq_three (x : E3) : ‖x‖^2 = x 0^2 + x 1^2 + x 2^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_three]
  ring

/-- Inner products of sites are integers divided by 18. -/
theorem inner_pos (P Q : Z3) : inner ℝ (pos P) (pos Q) = (B P Q : ℝ)/18 := by
  have h1 := sq_sqrt_three
  have h2 := sq_sqrt_two_thirds
  simp only [inner_three, pos_zero_apply, pos_one_apply, pos_two_apply, B]
  push_cast
  linear_combination ((P.2.1 : ℝ) * Q.2.1 / 36) * h1 + ((P.2.2 : ℝ) * Q.2.2) * h2

theorem B_self (P : Z3) : B P P = 2 * N P := by simp only [B, N]; ring

/-- Nine times the squared norm of a site is an integer form. -/
theorem norm_pos (P : Z3) : ‖pos P‖^2 = (N P : ℝ)/9 := by
  rw [← real_inner_self_eq_norm_sq, inner_pos, B_self]
  push_cast
  ring

theorem N_neg (P : Z3) : N (-P) = N P := by
  simp only [N, Prod.fst_neg, Prod.snd_neg]; ring

theorem N_eq_zero {P : Z3} : N P = 0 ↔ P = 0 := by
  constructor
  · intro h
    obtain ⟨p, q, k⟩ := P
    simp only [N] at h
    have hk : k^2 = 0 := by nlinarith [sq_nonneg (p + q), sq_nonneg p, sq_nonneg q, sq_nonneg k]
    have hq : q^2 = 0 := by nlinarith [sq_nonneg (2*p + q), sq_nonneg k, sq_nonneg q]
    have hp : p^2 = 0 := by nlinarith [sq_nonneg (2*q + p), sq_nonneg k, sq_nonneg p]
    rw [pow_eq_zero_iff two_ne_zero] at hk hq hp
    rw [hk, hq, hp]
    rfl
  · rintro rfl
    simp [N]

theorem pos_inj : Function.Injective pos := by
  intro P Q h
  have h0 : (N (P - Q) : ℝ)/9 = 0 := by rw [← norm_pos, pos_sub, h]; simp
  have h1 : N (P - Q) = 0 := by exact_mod_cast (by linarith : (N (P - Q) : ℝ) = 0)
  exact sub_eq_zero.mp (N_eq_zero.mp h1)

theorem dist_pos (P Q : Z3) : dist (pos P) (pos Q)^2 = (N (P - Q) : ℝ)/9 := by
  rw [dist_eq_norm, ← pos_sub, norm_pos]

/-- The norm of a site from its integer form. -/
theorem norm_pos_eq (P : Z3) : ‖pos P‖ = √((N P : ℝ)/9) := by
  rw [← norm_pos, Real.sqrt_sq (norm_nonneg _)]

theorem norm_pos_eq_one {P : Z3} : ‖pos P‖ = 1 ↔ N P = 9 := by
  rw [norm_pos_eq, Real.sqrt_eq_one]
  constructor
  · intro h
    exact_mod_cast (by linarith : (N P : ℝ) = 9)
  · intro h
    rw [h]; norm_num

theorem exists_eq_val_add (t : ZMod 3) {p : ℤ} (h : (p : ZMod 3) = t) :
    ∃ m : ℤ, p = 3*m + (t.val : ℤ) := by
  have h1 : ((p - (t.val : ℤ) : ℤ) : ZMod 3) = 0 := by
    push_cast
    rw [h, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h1
  exact ⟨m, by push_cast at hm; linarith⟩

theorem cast_three_mul_add (m a : ℤ) : ((3*m + a : ℤ) : ZMod 3) = a := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  push_cast
  rw [h3, zero_mul, zero_add]

theorem cast_val_add (t : ZMod 3) (m : ℤ) : ((3*m + (t.val : ℤ) : ℤ) : ZMod 3) = t := by
  rw [cast_three_mul_add]
  push_cast
  rw [ZMod.natCast_zmod_val]

end Fcc.Goel
