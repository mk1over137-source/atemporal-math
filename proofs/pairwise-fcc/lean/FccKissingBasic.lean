module

public import Mathlib

@[expose] public section

/-!
# Delsarte bounds in dimension three and Musin's polynomial

Adapted from Marek Wrzos, kissing-number-lean, KissingNumber/Basic.lean,
revision 2e403b0d1afe84f41a90cb77d926bc31666a8972, under Apache 2.0.
This port renames the module, revises its introduction, uses Lean's default
settings and renames q9_0 through q9_18 to q9Basis0 through q9Basis18 for lint.
The mathematical statements and proofs are unchanged up to this renaming.

The positivity identities for degrees one through five and nine give the linear
programming estimates and Musin's lower bound. The upper bound of twelve requires
the additional spherical cap estimates in the companion development.
-/

namespace Kissing3D

open Finset

/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A hard-core configuration in space: no two particles closer than `1`. -/
def HardCore (X : Finset E3) : Prop :=
  ∀ z ∈ X, ∀ w ∈ X, z ≠ w → 1 ≤ dist z w

open scoped Classical in
/-- The particles bonded to `z`. -/
noncomputable def neighbors (X : Finset E3) (z : E3) : Finset E3 :=
  X.filter (fun w => dist z w = 1)

/-- Twice the contact number. -/
noncomputable def contactCount (X : Finset E3) : ℕ := ∑ z ∈ X, (neighbors X z).card

/-- **The hypothesis this file is conditional on**: the kissing number of `ℝ³` is at most 12.

True (Schütte–van der Waerden 1953); proved in `KissingNumber/Musin.lean` as
`kissingBound3`. -/
def KissingBound3 : Prop :=
  ∀ S : Finset E3, (∀ u ∈ S, ‖u‖ = 1) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ dist u v) → S.card ≤ 12

/-- Given the kissing bound, no particle has more than twelve bonds. -/
theorem card_neighbors_le_twelve (hk : KissingBound3) {X : Finset E3} (hX : HardCore X)
    (z : E3) : (neighbors X z).card ≤ 12 := by
  classical
  have hinj : Set.InjOn (· - z) (neighbors X z) := fun a _ b _ h => by
    simpa using sub_left_injective h
  rw [← Finset.card_image_of_injOn hinj]
  refine hk _ ?_ ?_
  · intro u hu
    simp only [Finset.mem_image, neighbors, Finset.mem_filter] at hu
    obtain ⟨w, ⟨_, hw2⟩, rfl⟩ := hu
    rw [← hw2, dist_eq_norm]
    exact norm_sub_rev w z
  · intro u hu v hv huv
    simp only [Finset.mem_image, neighbors, Finset.mem_filter] at hu hv
    obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hu
    obtain ⟨b, ⟨hb1, _⟩, rfl⟩ := hv
    have hab : a ≠ b := fun h => huv (by rw [h])
    have hd : dist (a - z) (b - z) = dist a b := by
      simp [dist_eq_norm, sub_sub_sub_cancel_right]
    rw [hd]
    exact hX a ha1 b hb1 hab

/-- **The bulk bound**: a packing of `N` balls has at most `6N` contacts (`contactCount`
counts each twice). A handshake; all the content is in the kissing bound it assumes. -/
theorem contactCount_le (hk : KissingBound3) {X : Finset E3} (hX : HardCore X) :
    contactCount X ≤ 12 * X.card := by
  calc contactCount X ≤ ∑ _z ∈ X, 12 :=
        Finset.sum_le_sum fun z _ => card_neighbors_le_twelve hk hX z
    _ = 12 * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ## Building the Delsarte machinery

`KissingBound3` has to come from somewhere. The route is Delsarte's linear-programming bound,
and computing it (`scripts/delsarte_lp.py`) shows exactly what is needed:

| Legendre degree | bound on the kissing number |
|---|---|
| 2 | infeasible |
| 3 | 24 |
| 4 | 14 |
| **5** | **13.2857 → ≤ 13** |
| 9–12 | 13.16, saturating |

`pd_nine` below is proved anyway: the LP cannot reach 12 at any degree, but Musin's cap
extension needs degree 9 specifically, and degrees 6–8 are worthless (identical LP optimum to
degree 5).

Two things follow. Degree 5 suffices for `≤ 13` — the Newton–Gregory bound. And the LP
**never** reaches 12 however high the degree goes, which is why Musin's cap extension exists.

The engine is: for unit vectors on `S²`, `∑ᵤ∑ᵥ Pₖ(⟨u,v⟩) ≥ 0` for every `k`. Each such fact
is an explicit sum of squares of the harmonic part of the `k`-th moment tensor. Below are the
skeleton and rungs `k = 1,2,3`; `k = 4,5` are the remaining work.
-/

/-- Dot product in `ℝ³`, written out so no inner-product-space instances are involved. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- The moment matrix `M a b = ∑ᵤ uₐ u_b`. Its harmonic (traceless) part is what makes the
degree-2 positivity a sum of squares. -/
noncomputable def moment (S : Finset (Fin 3 → ℝ)) (a b : Fin 3) : ℝ := ∑ u ∈ S, u a * u b

/-- **Degree 1 positivity**: `∑ᵤ∑ᵥ ⟨u,v⟩ = ‖∑ᵤ u‖² ≥ 0`. -/
theorem pd_one (S : Finset (Fin 3 → ℝ)) : 0 ≤ ∑ u ∈ S, ∑ v ∈ S, dot3 u v := by
  have h : ∑ u ∈ S, ∑ v ∈ S, dot3 u v
      = (∑ u ∈ S, u 0) ^ 2 + (∑ u ∈ S, u 1) ^ 2 + (∑ u ∈ S, u 2) ^ 2 := by
    simp only [dot3, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [h]; positivity

/-- The double sum of squared inner products is the squared Frobenius norm of the moment
matrix. -/
theorem sq_sum_eq_moment (S : Finset (Fin 3 → ℝ)) :
    ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 2 = ∑ a : Fin 3, ∑ b : Fin 3, (moment S a b) ^ 2 := by
  simp only [Fin.sum_univ_three, moment, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [dot3]
  ring

/-- The trace of the moment matrix is the number of unit vectors. -/
theorem trace_moment {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment S 0 0 + moment S 1 1 + moment S 2 2 = S.card := by
  simp only [moment, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun u hu => (by simpa [dot3] using hunit u hu : _ = (1:ℝ))]
  simp

/-- **Degree 2 positivity**, stated as `N² ≤ 3∑∑⟨u,v⟩²` — which is exactly
`∑∑P₂(⟨u,v⟩) ≥ 0` for `P₂(t) = (3t²−1)/2`.

The content is `‖M‖²_F ≥ (tr M)²/3` for the moment matrix: dropping the off-diagonal squares
and then applying the power-mean inequality to the diagonal. -/
theorem pd_two {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    ((S.card : ℝ)) ^ 2 ≤ 3 * ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 2 := by
  rw [sq_sum_eq_moment]
  have htr := trace_moment hunit
  have hdiag : (moment S 0 0) ^ 2 + (moment S 1 1) ^ 2 + (moment S 2 2) ^ 2
      ≤ ∑ a : Fin 3, ∑ b : Fin 3, (moment S a b) ^ 2 := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (moment S 0 1), sq_nonneg (moment S 0 2), sq_nonneg (moment S 1 0),
      sq_nonneg (moment S 1 2), sq_nonneg (moment S 2 0), sq_nonneg (moment S 2 1)]
  nlinarith [hdiag, htr, sq_nonneg (moment S 0 0 - moment S 1 1),
    sq_nonneg (moment S 0 0 - moment S 2 2), sq_nonneg (moment S 1 1 - moment S 2 2)]

/-! ### Degree 3

`∑∑P₃(⟨u,v⟩) ≥ 0` is `5‖T‖² ≥ 3‖V‖²` for the third moment tensor `T` and the vector sum `V`.
The sum of squares realising it is the harmonic (trace-free) part

`H a b c = T a b c − (1/5)(δ_ab V_c + δ_ac V_b + δ_bc V_a)`,

for which `‖H‖² = ‖T‖² − (3/5)‖V‖²`. Note the coefficient is `1/(d+2) = 1/5`, not `1/3`;
the crude Cauchy–Schwarz bound only gives `9‖T‖² ≥ 3‖V‖²`, which is too weak. -/

/-- The third moment tensor `T a b c = ∑ᵤ uₐ u_b u_c`. -/
noncomputable def moment3 (S : Finset (Fin 3 → ℝ)) (a b c : Fin 3) : ℝ :=
  ∑ u ∈ S, u a * u b * u c

/-- The vector sum `V a = ∑ᵤ uₐ`. -/
noncomputable def vsum (S : Finset (Fin 3 → ℝ)) (a : Fin 3) : ℝ := ∑ u ∈ S, u a

/-- The cube analogue of `sq_sum_eq_moment`. -/
theorem cube_sum_eq_moment3 (S : Finset (Fin 3 → ℝ)) :
    ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3
      = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (moment3 S a b c) ^ 2 := by
  simp only [Fin.sum_univ_three, moment3, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [dot3]
  ring

/-- Contracting two indices of the third moment recovers the vector sum — this is where the
unit-length hypothesis enters. -/
theorem contract_moment3 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1)
    (a : Fin 3) : moment3 S a 0 0 + moment3 S a 1 1 + moment3 S a 2 2 = vsum S a := by
  simp only [moment3, vsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u a) * h

/-- The pair sum of inner products is `‖V‖²`. -/
theorem sum_eq_vsum (S : Finset (Fin 3 → ℝ)) :
    ∑ u ∈ S, ∑ v ∈ S, dot3 u v = (vsum S 0) ^ 2 + (vsum S 1) ^ 2 + (vsum S 2) ^ 2 := by
  simp only [dot3, vsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Any permutation of the indices leaves the third moment unchanged. -/
theorem moment3_perm {S : Finset (Fin 3 → ℝ)} {a b c a' b' c' : Fin 3}
    (h : ∀ u : Fin 3 → ℝ, u a * u b * u c = u a' * u b' * u c') :
    moment3 S a b c = moment3 S a' b' c' :=
  Finset.sum_congr rfl fun u _ => h u

/-- **Degree 3 positivity**: `3∑∑⟨u,v⟩ ≤ 5∑∑⟨u,v⟩³`, i.e. `∑∑P₃(⟨u,v⟩) ≥ 0`.

The certificate is a positive *linear* combination of the ten distinct squares of the harmonic
tensor `H = T − (1/5)(δ⊗V symmetrised)`, verified symbolically in `scripts/harmonic_sos.py`.
Because it is linear in those squares, `linarith` suffices — `nlinarith` times out, since it
forms pairwise products it does not need. The seventeen non-canonical index orders have to be
identified with their sorted representatives first. -/
theorem pd_three {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    3 * ∑ u ∈ S, ∑ v ∈ S, dot3 u v ≤ 5 * ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3 := by
  rw [cube_sum_eq_moment3, sum_eq_vsum]
  have c0 := contract_moment3 hunit 0
  have c1 := contract_moment3 hunit 1
  have c2 := contract_moment3 hunit 2
  simp only [Fin.sum_univ_three]
  have e1 : moment3 S 0 1 0 = moment3 S 0 0 1 := moment3_perm fun u => by ring
  have e2 : moment3 S 0 2 0 = moment3 S 0 0 2 := moment3_perm fun u => by ring
  have e3 : moment3 S 0 2 1 = moment3 S 0 1 2 := moment3_perm fun u => by ring
  have e4 : moment3 S 1 0 0 = moment3 S 0 0 1 := moment3_perm fun u => by ring
  have e5 : moment3 S 1 0 1 = moment3 S 0 1 1 := moment3_perm fun u => by ring
  have e6 : moment3 S 1 0 2 = moment3 S 0 1 2 := moment3_perm fun u => by ring
  have e7 : moment3 S 1 1 0 = moment3 S 0 1 1 := moment3_perm fun u => by ring
  have e8 : moment3 S 1 2 0 = moment3 S 0 1 2 := moment3_perm fun u => by ring
  have e9 : moment3 S 1 2 1 = moment3 S 1 1 2 := moment3_perm fun u => by ring
  have e10 : moment3 S 2 0 0 = moment3 S 0 0 2 := moment3_perm fun u => by ring
  have e11 : moment3 S 2 0 1 = moment3 S 0 1 2 := moment3_perm fun u => by ring
  have e12 : moment3 S 2 0 2 = moment3 S 0 2 2 := moment3_perm fun u => by ring
  have e13 : moment3 S 2 1 0 = moment3 S 0 1 2 := moment3_perm fun u => by ring
  have e14 : moment3 S 2 1 1 = moment3 S 1 1 2 := moment3_perm fun u => by ring
  have e15 : moment3 S 2 1 2 = moment3 S 1 2 2 := moment3_perm fun u => by ring
  have e16 : moment3 S 2 2 0 = moment3 S 0 2 2 := moment3_perm fun u => by ring
  have e17 : moment3 S 2 2 1 = moment3 S 1 2 2 := moment3_perm fun u => by ring
  rw [← c0, ← c1, ← c2, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  linarith [sq_nonneg (2 * moment3 S 0 0 0 - 3 * moment3 S 0 1 1 - 3 * moment3 S 0 2 2),
    sq_nonneg (4 * moment3 S 0 0 1 - moment3 S 1 1 1 - moment3 S 1 2 2),
    sq_nonneg (4 * moment3 S 0 0 2 - moment3 S 1 1 2 - moment3 S 2 2 2),
    sq_nonneg (3 * moment3 S 0 0 1 - 2 * moment3 S 1 1 1 + 3 * moment3 S 1 2 2),
    sq_nonneg (3 * moment3 S 0 0 2 + 3 * moment3 S 1 1 2 - 2 * moment3 S 2 2 2),
    sq_nonneg (moment3 S 0 0 0 + moment3 S 0 1 1 - 4 * moment3 S 0 2 2),
    sq_nonneg (moment3 S 0 0 0 - 4 * moment3 S 0 1 1 + moment3 S 0 2 2),
    sq_nonneg (moment3 S 0 0 1 + moment3 S 1 1 1 - 4 * moment3 S 1 2 2),
    sq_nonneg (moment3 S 0 0 2 - 4 * moment3 S 1 1 2 + moment3 S 2 2 2),
    sq_nonneg (moment3 S 0 1 2)]

/-! ### Degrees 4 and 5, machine-generated

Grouping index tuples by sorted representative builds the multiplicities in and removes
symmetry bookkeeping entirely — the 17 hand-written rewrites at degree 3 would have become 66
and 222. Contractions are emitted in sorted form for the same reason: stated naively they
reintroduce non-canonical orders and silently break the normalisation.

SOS certificates come from `scripts/harmonic_sos.py`, which diagonalises each quadratic form
exactly over `ℚ`. -/

theorem pow2_sum_eq (S : Finset (Fin 3 → ℝ)) :
    ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 2 = 1 * (moment S 0 0) ^ 2 + 2 * (moment S 0 1) ^ 2 + 2 * (moment S 0 2) ^ 2 + 1 * (moment S 1 1) ^ 2 + 2 * (moment S 1 2) ^ 2 + 1 * (moment S 2 2) ^ 2 := by
  simp only [moment, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [dot3]
  ring

theorem pow3_sum_eq (S : Finset (Fin 3 → ℝ)) :
    ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3 = 1 * (moment3 S 0 0 0) ^ 2 + 3 * (moment3 S 0 0 1) ^ 2 + 3 * (moment3 S 0 0 2) ^ 2 + 3 * (moment3 S 0 1 1) ^ 2 + 6 * (moment3 S 0 1 2) ^ 2 + 3 * (moment3 S 0 2 2) ^ 2 + 1 * (moment3 S 1 1 1) ^ 2 + 3 * (moment3 S 1 1 2) ^ 2 + 3 * (moment3 S 1 2 2) ^ 2 + 1 * (moment3 S 2 2 2) ^ 2 := by
  simp only [moment3, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [dot3]
  ring

theorem contract3_0 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment3 S 0 0 0 + moment3 S 0 1 1 + moment3 S 0 2 2 = vsum S 0 := by
  simp only [moment3, vsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0) * h

theorem contract3_1 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment3 S 0 0 1 + moment3 S 1 1 1 + moment3 S 1 2 2 = vsum S 1 := by
  simp only [moment3, vsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 1) * h

theorem contract3_2 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment3 S 0 0 2 + moment3 S 1 1 2 + moment3 S 2 2 2 = vsum S 2 := by
  simp only [moment3, vsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 2) * h

/-- The 4-th moment tensor. -/
noncomputable def moment4 (S : Finset (Fin 3 → ℝ)) (a : Fin 3) (b : Fin 3) (c : Fin 3) (d : Fin 3) : ℝ := ∑ u ∈ S, u a * u b * u c * u d

theorem pow4_sum_eq (S : Finset (Fin 3 → ℝ)) :
    ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 4 = 1 * (moment4 S 0 0 0 0) ^ 2 + 4 * (moment4 S 0 0 0 1) ^ 2 + 4 * (moment4 S 0 0 0 2) ^ 2 + 6 * (moment4 S 0 0 1 1) ^ 2 + 12 * (moment4 S 0 0 1 2) ^ 2 + 6 * (moment4 S 0 0 2 2) ^ 2 + 4 * (moment4 S 0 1 1 1) ^ 2 + 12 * (moment4 S 0 1 1 2) ^ 2 + 12 * (moment4 S 0 1 2 2) ^ 2 + 4 * (moment4 S 0 2 2 2) ^ 2 + 1 * (moment4 S 1 1 1 1) ^ 2 + 4 * (moment4 S 1 1 1 2) ^ 2 + 6 * (moment4 S 1 1 2 2) ^ 2 + 4 * (moment4 S 1 2 2 2) ^ 2 + 1 * (moment4 S 2 2 2 2) ^ 2 := by
  simp only [moment4, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [dot3]
  ring

theorem contract4_0 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment4 S 0 0 0 0 + moment4 S 0 0 1 1 + moment4 S 0 0 2 2 = moment S 0 0 := by
  simp only [moment4, moment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 0) * h

theorem contract4_1 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment4 S 0 0 0 1 + moment4 S 0 1 1 1 + moment4 S 0 1 2 2 = moment S 0 1 := by
  simp only [moment4, moment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 1) * h

theorem contract4_2 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment4 S 0 0 0 2 + moment4 S 0 1 1 2 + moment4 S 0 2 2 2 = moment S 0 2 := by
  simp only [moment4, moment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 2) * h

theorem contract4_3 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment4 S 0 0 1 1 + moment4 S 1 1 1 1 + moment4 S 1 1 2 2 = moment S 1 1 := by
  simp only [moment4, moment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 1 * u 1) * h

theorem contract4_4 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment4 S 0 0 1 2 + moment4 S 1 1 1 2 + moment4 S 1 2 2 2 = moment S 1 2 := by
  simp only [moment4, moment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 1 * u 2) * h

theorem contract4_5 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment4 S 0 0 2 2 + moment4 S 1 1 2 2 + moment4 S 2 2 2 2 = moment S 2 2 := by
  simp only [moment4, moment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 2 * u 2) * h

/-- **Degree 4 positivity**: `∑∑P_4(⟨u,v⟩) ≥ 0`. SOS certificate: 9 squares. -/
theorem pd_four {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    30 * ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 2
      ≤ 35 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 4) + 3 * ((S.card : ℝ)) ^ 2 := by
  have htr := trace_moment hunit
  rw [pow4_sum_eq, pow2_sum_eq, ← htr]
  rw [← contract4_0 hunit]
  rw [← contract4_1 hunit]
  rw [← contract4_2 hunit]
  rw [← contract4_3 hunit]
  rw [← contract4_4 hunit]
  rw [← contract4_5 hunit]
  linarith [sq_nonneg ((moment4 S 0 0 0 0) - 3*(moment4 S 0 0 1 1) - 3*(moment4 S 0 0 2 2) + 3*(moment4 S 1 1 1 1)/8 + 3*(moment4 S 1 1 2 2)/4 + 3*(moment4 S 2 2 2 2)/8),
    sq_nonneg ((moment4 S 0 0 0 1) - 3*(moment4 S 0 1 1 1)/4 - 3*(moment4 S 0 1 2 2)/4),
    sq_nonneg ((moment4 S 0 0 0 2) - 3*(moment4 S 0 1 1 2)/4 - 3*(moment4 S 0 2 2 2)/4),
    sq_nonneg ((moment4 S 0 0 1 1) - (moment4 S 0 0 2 2) - (moment4 S 1 1 1 1)/6 + (moment4 S 2 2 2 2)/6),
    sq_nonneg ((moment4 S 0 0 1 2) - (moment4 S 1 1 1 2)/6 - (moment4 S 1 2 2 2)/6),
    sq_nonneg ((moment4 S 0 1 1 1) - 3*(moment4 S 0 1 2 2)),
    sq_nonneg ((moment4 S 0 1 1 2) - (moment4 S 0 2 2 2)/3),
    sq_nonneg ((moment4 S 1 1 1 1) - 6*(moment4 S 1 1 2 2) + (moment4 S 2 2 2 2)),
    sq_nonneg ((moment4 S 1 1 1 2) - (moment4 S 1 2 2 2))]

/-- The 5-th moment tensor. -/
noncomputable def moment5 (S : Finset (Fin 3 → ℝ)) (a : Fin 3) (b : Fin 3) (c : Fin 3) (d : Fin 3) (e : Fin 3) : ℝ := ∑ u ∈ S, u a * u b * u c * u d * u e

theorem pow5_sum_eq (S : Finset (Fin 3 → ℝ)) :
    ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 5 = 1 * (moment5 S 0 0 0 0 0) ^ 2 + 5 * (moment5 S 0 0 0 0 1) ^ 2 + 5 * (moment5 S 0 0 0 0 2) ^ 2 + 10 * (moment5 S 0 0 0 1 1) ^ 2 + 20 * (moment5 S 0 0 0 1 2) ^ 2 + 10 * (moment5 S 0 0 0 2 2) ^ 2 + 10 * (moment5 S 0 0 1 1 1) ^ 2 + 30 * (moment5 S 0 0 1 1 2) ^ 2 + 30 * (moment5 S 0 0 1 2 2) ^ 2 + 10 * (moment5 S 0 0 2 2 2) ^ 2 + 5 * (moment5 S 0 1 1 1 1) ^ 2 + 20 * (moment5 S 0 1 1 1 2) ^ 2 + 30 * (moment5 S 0 1 1 2 2) ^ 2 + 20 * (moment5 S 0 1 2 2 2) ^ 2 + 5 * (moment5 S 0 2 2 2 2) ^ 2 + 1 * (moment5 S 1 1 1 1 1) ^ 2 + 5 * (moment5 S 1 1 1 1 2) ^ 2 + 10 * (moment5 S 1 1 1 2 2) ^ 2 + 10 * (moment5 S 1 1 2 2 2) ^ 2 + 5 * (moment5 S 1 2 2 2 2) ^ 2 + 1 * (moment5 S 2 2 2 2 2) ^ 2 := by
  simp only [moment5, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [dot3]
  ring

theorem contract5_0 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 0 0 0 + moment5 S 0 0 0 1 1 + moment5 S 0 0 0 2 2 = moment3 S 0 0 0 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 0 * u 0) * h

theorem contract5_1 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 0 0 1 + moment5 S 0 0 1 1 1 + moment5 S 0 0 1 2 2 = moment3 S 0 0 1 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 0 * u 1) * h

theorem contract5_2 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 0 0 2 + moment5 S 0 0 1 1 2 + moment5 S 0 0 2 2 2 = moment3 S 0 0 2 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 0 * u 2) * h

theorem contract5_3 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 0 1 1 + moment5 S 0 1 1 1 1 + moment5 S 0 1 1 2 2 = moment3 S 0 1 1 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 1 * u 1) * h

theorem contract5_4 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 0 1 2 + moment5 S 0 1 1 1 2 + moment5 S 0 1 2 2 2 = moment3 S 0 1 2 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 1 * u 2) * h

theorem contract5_5 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 0 2 2 + moment5 S 0 1 1 2 2 + moment5 S 0 2 2 2 2 = moment3 S 0 2 2 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 0 * u 2 * u 2) * h

theorem contract5_6 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 1 1 1 + moment5 S 1 1 1 1 1 + moment5 S 1 1 1 2 2 = moment3 S 1 1 1 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 1 * u 1 * u 1) * h

theorem contract5_7 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 1 1 2 + moment5 S 1 1 1 1 2 + moment5 S 1 1 2 2 2 = moment3 S 1 1 2 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 1 * u 1 * u 2) * h

theorem contract5_8 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 1 2 2 + moment5 S 1 1 1 2 2 + moment5 S 1 2 2 2 2 = moment3 S 1 2 2 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 1 * u 2 * u 2) * h

theorem contract5_9 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    moment5 S 0 0 2 2 2 + moment5 S 1 1 2 2 2 + moment5 S 2 2 2 2 2 = moment3 S 2 2 2 := by
  simp only [moment5, moment3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := hunit u hu
  simp only [dot3] at h
  linear_combination (u 2 * u 2 * u 2) * h

/-- **Degree 5 positivity**: `∑∑P_5(⟨u,v⟩) ≥ 0`. SOS certificate: 11 squares. -/
theorem pd_five {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    70 * ∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3
      ≤ 63 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 5) + 15 * ∑ u ∈ S, ∑ v ∈ S, dot3 u v := by
  rw [pow5_sum_eq, pow3_sum_eq, sum_eq_vsum]
  rw [← contract3_0 hunit]
  rw [← contract3_1 hunit]
  rw [← contract3_2 hunit]
  rw [← contract5_0 hunit]
  rw [← contract5_1 hunit]
  rw [← contract5_2 hunit]
  rw [← contract5_3 hunit]
  rw [← contract5_4 hunit]
  rw [← contract5_5 hunit]
  rw [← contract5_6 hunit]
  rw [← contract5_7 hunit]
  rw [← contract5_8 hunit]
  rw [← contract5_9 hunit]
  linarith [sq_nonneg ((moment5 S 0 0 0 0 0) - 5*(moment5 S 0 0 0 1 1) - 5*(moment5 S 0 0 0 2 2) + 15*(moment5 S 0 1 1 1 1)/8 + 15*(moment5 S 0 1 1 2 2)/4 + 15*(moment5 S 0 2 2 2 2)/8),
    sq_nonneg ((moment5 S 0 0 0 0 1) - 3*(moment5 S 0 0 1 1 1)/2 - 3*(moment5 S 0 0 1 2 2)/2 + (moment5 S 1 1 1 1 1)/8 + (moment5 S 1 1 1 2 2)/4 + (moment5 S 1 2 2 2 2)/8),
    sq_nonneg ((moment5 S 0 0 0 0 2) - 3*(moment5 S 0 0 1 1 2)/2 - 3*(moment5 S 0 0 2 2 2)/2 + (moment5 S 1 1 1 1 2)/8 + (moment5 S 1 1 2 2 2)/4 + (moment5 S 2 2 2 2 2)/8),
    sq_nonneg ((moment5 S 0 0 0 1 1) - (moment5 S 0 0 0 2 2) - (moment5 S 0 1 1 1 1)/2 + (moment5 S 0 2 2 2 2)/2),
    sq_nonneg ((moment5 S 0 0 0 1 2) - (moment5 S 0 1 1 1 2)/2 - (moment5 S 0 1 2 2 2)/2),
    sq_nonneg ((moment5 S 0 0 1 1 1) - 3*(moment5 S 0 0 1 2 2) - (moment5 S 1 1 1 1 1)/8 + (moment5 S 1 1 1 2 2)/4 + 3*(moment5 S 1 2 2 2 2)/8),
    sq_nonneg ((moment5 S 0 0 1 1 2) - (moment5 S 0 0 2 2 2)/3 - (moment5 S 1 1 1 1 2)/8 - (moment5 S 1 1 2 2 2)/12 + (moment5 S 2 2 2 2 2)/24),
    sq_nonneg ((moment5 S 0 1 1 1 1) - 6*(moment5 S 0 1 1 2 2) + (moment5 S 0 2 2 2 2)),
    sq_nonneg ((moment5 S 0 1 1 1 2) - (moment5 S 0 1 2 2 2)),
    sq_nonneg ((moment5 S 1 1 1 1 1) - 10*(moment5 S 1 1 1 2 2) + 5*(moment5 S 1 2 2 2 2)),
    sq_nonneg ((moment5 S 1 1 1 1 2) - 2*(moment5 S 1 1 2 2 2) + (moment5 S 2 2 2 2 2)/5)]


/-! ### Degree 9

The one ingredient Musin's `13 → 12` argument needs beyond what is proved above.
Degrees 6, 7 and 8 are useless here: the linear program they generate has exactly the
same optimum as degree 5 (`scripts/delsarte_lp.py`), and degree 9 is the first that
clears the bar. So this is not an arbitrary jump.

Rather than the moment-tensor contractions used for degrees 3–5, this uses the
reproducing kernel of the space of harmonic polynomials directly: with `Q₁ … Q₁₉` an
orthogonal basis of the degree-9 harmonics,
`19·P₉(⟨u,v⟩) = ∑ₚ Qₚ(u)Qₚ(v)/‖Qₚ‖²`, so summing over pairs gives a sum of squares.
The basis is computed in `scripts/emit_pd9.py`. -/

/-- Harmonic basis polynomial 0 of degree 9. -/
def q9Basis0 (u : Fin 3 → ℝ) : ℝ := 9 * u 1 ^ 8*u 2 - 84 * u 1 ^ 6*u 2 ^ 3 + 126 * u 1 ^ 4*u 2 ^ 5 - 36 * u 1 ^ 2*u 2 ^ 7 + 1 * u 2 ^ 9

/-- Harmonic basis polynomial 1 of degree 9. -/
def q9Basis1 (u : Fin 3 → ℝ) : ℝ := 1 * u 1 ^ 9 - 36 * u 1 ^ 7*u 2 ^ 2 + 126 * u 1 ^ 5*u 2 ^ 4 - 84 * u 1 ^ 3*u 2 ^ 6 + 9 * u 1*u 2 ^ 8

/-- Harmonic basis polynomial 2 of degree 9. -/
def q9Basis2 (u : Fin 3 → ℝ) : ℝ := 1 * u 0*u 1 ^ 7*u 2 - 7 * u 0*u 1 ^ 5*u 2 ^ 3 + 7 * u 0*u 1 ^ 3*u 2 ^ 5 - 1 * u 0*u 1*u 2 ^ 7

/-- Harmonic basis polynomial 3 of degree 9. -/
def q9Basis3 (u : Fin 3 → ℝ) : ℝ := 1 * u 0*u 1 ^ 8 - 28 * u 0*u 1 ^ 6*u 2 ^ 2 + 70 * u 0*u 1 ^ 4*u 2 ^ 4 - 28 * u 0*u 1 ^ 2*u 2 ^ 6 + 1 * u 0*u 2 ^ 8

/-- Harmonic basis polynomial 4 of degree 9. -/
def q9Basis4 (u : Fin 3 → ℝ) : ℝ := 112 * u 0 ^ 2*u 1 ^ 6*u 2 - 560 * u 0 ^ 2*u 1 ^ 4*u 2 ^ 3 + 336 * u 0 ^ 2*u 1 ^ 2*u 2 ^ 5 - 16 * u 0 ^ 2*u 2 ^ 7 - 7 * u 1 ^ 8*u 2 + 28 * u 1 ^ 6*u 2 ^ 3 + 14 * u 1 ^ 4*u 2 ^ 5 - 20 * u 1 ^ 2*u 2 ^ 7 + 1 * u 2 ^ 9

/-- Harmonic basis polynomial 5 of degree 9. -/
def q9Basis5 (u : Fin 3 → ℝ) : ℝ := 16 * u 0 ^ 2*u 1 ^ 7 - 336 * u 0 ^ 2*u 1 ^ 5*u 2 ^ 2 + 560 * u 0 ^ 2*u 1 ^ 3*u 2 ^ 4 - 112 * u 0 ^ 2*u 1*u 2 ^ 6 - 1 * u 1 ^ 9 + 20 * u 1 ^ 7*u 2 ^ 2 - 14 * u 1 ^ 5*u 2 ^ 4 - 28 * u 1 ^ 3*u 2 ^ 6 + 7 * u 1*u 2 ^ 8

/-- Harmonic basis polynomial 6 of degree 9. -/
def q9Basis6 (u : Fin 3 → ℝ) : ℝ := 42 * u 0 ^ 3*u 1 ^ 5*u 2 - 140 * u 0 ^ 3*u 1 ^ 3*u 2 ^ 3 + 42 * u 0 ^ 3*u 1*u 2 ^ 5 - 9 * u 0*u 1 ^ 7*u 2 + 21 * u 0*u 1 ^ 5*u 2 ^ 3 + 21 * u 0*u 1 ^ 3*u 2 ^ 5 - 9 * u 0*u 1*u 2 ^ 7

/-- Harmonic basis polynomial 7 of degree 9. -/
def q9Basis7 (u : Fin 3 → ℝ) : ℝ := 14 * u 0 ^ 3*u 1 ^ 6 - 210 * u 0 ^ 3*u 1 ^ 4*u 2 ^ 2 + 210 * u 0 ^ 3*u 1 ^ 2*u 2 ^ 4 - 14 * u 0 ^ 3*u 2 ^ 6 - 3 * u 0*u 1 ^ 8 + 42 * u 0*u 1 ^ 6*u 2 ^ 2 - 42 * u 0*u 1 ^ 2*u 2 ^ 6 + 3 * u 0*u 2 ^ 8

/-- Harmonic basis polynomial 8 of degree 9. -/
def q9Basis8 (u : Fin 3 → ℝ) : ℝ := 280 * u 0 ^ 4*u 1 ^ 4*u 2 - 560 * u 0 ^ 4*u 1 ^ 2*u 2 ^ 3 + 56 * u 0 ^ 4*u 2 ^ 5 - 140 * u 0 ^ 2*u 1 ^ 6*u 2 + 140 * u 0 ^ 2*u 1 ^ 4*u 2 ^ 3 + 252 * u 0 ^ 2*u 1 ^ 2*u 2 ^ 5 - 28 * u 0 ^ 2*u 2 ^ 7 + 5 * u 1 ^ 8*u 2 - 14 * u 1 ^ 4*u 2 ^ 5 - 8 * u 1 ^ 2*u 2 ^ 7 + 1 * u 2 ^ 9

/-- Harmonic basis polynomial 9 of degree 9. -/
def q9Basis9 (u : Fin 3 → ℝ) : ℝ := 56 * u 0 ^ 4*u 1 ^ 5 - 560 * u 0 ^ 4*u 1 ^ 3*u 2 ^ 2 + 280 * u 0 ^ 4*u 1*u 2 ^ 4 - 28 * u 0 ^ 2*u 1 ^ 7 + 252 * u 0 ^ 2*u 1 ^ 5*u 2 ^ 2 + 140 * u 0 ^ 2*u 1 ^ 3*u 2 ^ 4 - 140 * u 0 ^ 2*u 1*u 2 ^ 6 + 1 * u 1 ^ 9 - 8 * u 1 ^ 7*u 2 ^ 2 - 14 * u 1 ^ 5*u 2 ^ 4 + 5 * u 1*u 2 ^ 8

/-- Harmonic basis polynomial 10 of degree 9. -/
def q9Basis10 (u : Fin 3 → ℝ) : ℝ := 8 * u 0 ^ 5*u 1 ^ 3*u 2 - 8 * u 0 ^ 5*u 1*u 2 ^ 3 - 8 * u 0 ^ 3*u 1 ^ 5*u 2 + 8 * u 0 ^ 3*u 1*u 2 ^ 5 + 1 * u 0*u 1 ^ 7*u 2 + 1 * u 0*u 1 ^ 5*u 2 ^ 3 - 1 * u 0*u 1 ^ 3*u 2 ^ 5 - 1 * u 0*u 1*u 2 ^ 7

/-- Harmonic basis polynomial 11 of degree 9. -/
def q9Basis11 (u : Fin 3 → ℝ) : ℝ := 8 * u 0 ^ 5*u 1 ^ 4 - 48 * u 0 ^ 5*u 1 ^ 2*u 2 ^ 2 + 8 * u 0 ^ 5*u 2 ^ 4 - 8 * u 0 ^ 3*u 1 ^ 6 + 40 * u 0 ^ 3*u 1 ^ 4*u 2 ^ 2 + 40 * u 0 ^ 3*u 1 ^ 2*u 2 ^ 4 - 8 * u 0 ^ 3*u 2 ^ 6 + 1 * u 0*u 1 ^ 8 - 4 * u 0*u 1 ^ 6*u 2 ^ 2 - 10 * u 0*u 1 ^ 4*u 2 ^ 4 - 4 * u 0*u 1 ^ 2*u 2 ^ 6 + 1 * u 0*u 2 ^ 8

/-- Harmonic basis polynomial 12 of degree 9. -/
def q9Basis12 (u : Fin 3 → ℝ) : ℝ := 192 * u 0 ^ 6*u 1 ^ 2*u 2 - 64 * u 0 ^ 6*u 2 ^ 3 - 360 * u 0 ^ 4*u 1 ^ 4*u 2 - 240 * u 0 ^ 4*u 1 ^ 2*u 2 ^ 3 + 120 * u 0 ^ 4*u 2 ^ 5 + 108 * u 0 ^ 2*u 1 ^ 6*u 2 + 180 * u 0 ^ 2*u 1 ^ 4*u 2 ^ 3 + 36 * u 0 ^ 2*u 1 ^ 2*u 2 ^ 5 - 36 * u 0 ^ 2*u 2 ^ 7 - 3 * u 1 ^ 8*u 2 - 8 * u 1 ^ 6*u 2 ^ 3 - 6 * u 1 ^ 4*u 2 ^ 5 + 1 * u 2 ^ 9

/-- Harmonic basis polynomial 13 of degree 9. -/
def q9Basis13 (u : Fin 3 → ℝ) : ℝ := 64 * u 0 ^ 6*u 1 ^ 3 - 192 * u 0 ^ 6*u 1*u 2 ^ 2 - 120 * u 0 ^ 4*u 1 ^ 5 + 240 * u 0 ^ 4*u 1 ^ 3*u 2 ^ 2 + 360 * u 0 ^ 4*u 1*u 2 ^ 4 + 36 * u 0 ^ 2*u 1 ^ 7 - 36 * u 0 ^ 2*u 1 ^ 5*u 2 ^ 2 - 180 * u 0 ^ 2*u 1 ^ 3*u 2 ^ 4 - 108 * u 0 ^ 2*u 1*u 2 ^ 6 - 1 * u 1 ^ 9 + 6 * u 1 ^ 5*u 2 ^ 4 + 8 * u 1 ^ 3*u 2 ^ 6 + 3 * u 1*u 2 ^ 8

/-- Harmonic basis polynomial 14 of degree 9. -/
def q9Basis14 (u : Fin 3 → ℝ) : ℝ := 32 * u 0 ^ 7*u 1*u 2 - 112 * u 0 ^ 5*u 1 ^ 3*u 2 - 112 * u 0 ^ 5*u 1*u 2 ^ 3 + 70 * u 0 ^ 3*u 1 ^ 5*u 2 + 140 * u 0 ^ 3*u 1 ^ 3*u 2 ^ 3 + 70 * u 0 ^ 3*u 1*u 2 ^ 5 - 7 * u 0*u 1 ^ 7*u 2 - 21 * u 0*u 1 ^ 5*u 2 ^ 3 - 21 * u 0*u 1 ^ 3*u 2 ^ 5 - 7 * u 0*u 1*u 2 ^ 7

/-- Harmonic basis polynomial 15 of degree 9. -/
def q9Basis15 (u : Fin 3 → ℝ) : ℝ := 32 * u 0 ^ 7*u 1 ^ 2 - 32 * u 0 ^ 7*u 2 ^ 2 - 112 * u 0 ^ 5*u 1 ^ 4 + 112 * u 0 ^ 5*u 2 ^ 4 + 70 * u 0 ^ 3*u 1 ^ 6 + 70 * u 0 ^ 3*u 1 ^ 4*u 2 ^ 2 - 70 * u 0 ^ 3*u 1 ^ 2*u 2 ^ 4 - 70 * u 0 ^ 3*u 2 ^ 6 - 7 * u 0*u 1 ^ 8 - 14 * u 0*u 1 ^ 6*u 2 ^ 2 + 14 * u 0*u 1 ^ 2*u 2 ^ 6 + 7 * u 0*u 2 ^ 8

/-- Harmonic basis polynomial 16 of degree 9. -/
def q9Basis16 (u : Fin 3 → ℝ) : ℝ := 128 * u 0 ^ 8*u 2 - 896 * u 0 ^ 6*u 1 ^ 2*u 2 - 896 * u 0 ^ 6*u 2 ^ 3 + 1120 * u 0 ^ 4*u 1 ^ 4*u 2 + 2240 * u 0 ^ 4*u 1 ^ 2*u 2 ^ 3 + 1120 * u 0 ^ 4*u 2 ^ 5 - 280 * u 0 ^ 2*u 1 ^ 6*u 2 - 840 * u 0 ^ 2*u 1 ^ 4*u 2 ^ 3 - 840 * u 0 ^ 2*u 1 ^ 2*u 2 ^ 5 - 280 * u 0 ^ 2*u 2 ^ 7 + 7 * u 1 ^ 8*u 2 + 28 * u 1 ^ 6*u 2 ^ 3 + 42 * u 1 ^ 4*u 2 ^ 5 + 28 * u 1 ^ 2*u 2 ^ 7 + 7 * u 2 ^ 9

/-- Harmonic basis polynomial 17 of degree 9. -/
def q9Basis17 (u : Fin 3 → ℝ) : ℝ := 128 * u 0 ^ 8*u 1 - 896 * u 0 ^ 6*u 1 ^ 3 - 896 * u 0 ^ 6*u 1*u 2 ^ 2 + 1120 * u 0 ^ 4*u 1 ^ 5 + 2240 * u 0 ^ 4*u 1 ^ 3*u 2 ^ 2 + 1120 * u 0 ^ 4*u 1*u 2 ^ 4 - 280 * u 0 ^ 2*u 1 ^ 7 - 840 * u 0 ^ 2*u 1 ^ 5*u 2 ^ 2 - 840 * u 0 ^ 2*u 1 ^ 3*u 2 ^ 4 - 280 * u 0 ^ 2*u 1*u 2 ^ 6 + 7 * u 1 ^ 9 + 28 * u 1 ^ 7*u 2 ^ 2 + 42 * u 1 ^ 5*u 2 ^ 4 + 28 * u 1 ^ 3*u 2 ^ 6 + 7 * u 1*u 2 ^ 8

/-- Harmonic basis polynomial 18 of degree 9. -/
def q9Basis18 (u : Fin 3 → ℝ) : ℝ := 128 * u 0 ^ 9 - 2304 * u 0 ^ 7*u 1 ^ 2 - 2304 * u 0 ^ 7*u 2 ^ 2 + 6048 * u 0 ^ 5*u 1 ^ 4 + 12096 * u 0 ^ 5*u 1 ^ 2*u 2 ^ 2 + 6048 * u 0 ^ 5*u 2 ^ 4 - 3360 * u 0 ^ 3*u 1 ^ 6 - 10080 * u 0 ^ 3*u 1 ^ 4*u 2 ^ 2 - 10080 * u 0 ^ 3*u 1 ^ 2*u 2 ^ 4 - 3360 * u 0 ^ 3*u 2 ^ 6 + 315 * u 0*u 1 ^ 8 + 1260 * u 0*u 1 ^ 6*u 2 ^ 2 + 1890 * u 0*u 1 ^ 4*u 2 ^ 4 + 1260 * u 0*u 1 ^ 2*u 2 ^ 6 + 315 * u 0*u 2 ^ 8

/-- **The addition theorem at degree 9**, in homogeneous form so that it is a plain
polynomial identity — no unit-vector side conditions. -/
theorem kernel9 (u v : Fin 3 → ℝ) :
    19 * ((12155 * (dot3 u v) ^ 9 - 25740 * (dot3 u v) ^ 7 * (dot3 u u) * (dot3 v v)
        + 18018 * (dot3 u v) ^ 5 * ((dot3 u u) * (dot3 v v)) ^ 2
        - 4620 * (dot3 u v) ^ 3 * ((dot3 u u) * (dot3 v v)) ^ 3
        + 315 * (dot3 u v) * ((dot3 u u) * (dot3 v v)) ^ 4) / 128)
      = (230945/32768) * q9Basis0 u * q9Basis0 v + (230945/32768) * q9Basis1 u * q9Basis1 v + (2078505/256) * q9Basis2 u * q9Basis2 v + (2078505/16384) * q9Basis3 u * q9Basis3 v + (122265/32768) * q9Basis4 u * q9Basis4 v + (122265/32768) * q9Basis5 u * q9Basis5 v + (40755/512) * q9Basis6 u * q9Basis6 v + (40755/2048) * q9Basis7 u * q9Basis7 v + (24453/8192) * q9Basis8 u * q9Basis8 v + (24453/8192) * q9Basis9 u * q9Basis9 v + (855855/256) * q9Basis10 u * q9Basis10 v + (855855/4096) * q9Basis11 u * q9Basis11 v + (21945/8192) * q9Basis12 u * q9Basis12 v + (21945/8192) * q9Basis13 u * q9Basis13 v + (9405/512) * q9Basis14 u * q9Basis14 v + (9405/2048) * q9Basis15 u * q9Basis15 v + (855/16384) * q9Basis16 u * q9Basis16 v + (855/16384) * q9Basis17 u * q9Basis17 v + (19/16384) * q9Basis18 u * q9Basis18 v := by
  simp only [dot3, q9Basis0, q9Basis1, q9Basis2, q9Basis3, q9Basis4, q9Basis5, q9Basis6, q9Basis7, q9Basis8, q9Basis9, q9Basis10, q9Basis11, q9Basis12, q9Basis13, q9Basis14, q9Basis15, q9Basis16, q9Basis17, q9Basis18]
  ring

/-- Pulling a weighted square out of a double sum. -/
theorem sq_expand (S : Finset (Fin 3 → ℝ)) (w : ℝ) (q : (Fin 3 → ℝ) → ℝ) :
    ∑ u ∈ S, ∑ v ∈ S, (w * q u * q v) = w * (∑ u ∈ S, q u) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- **Degree 9 positivity**: `∑∑P₉(⟨u,v⟩) ≥ 0`. SOS certificate: 19 squares, one for
each dimension of the space of degree-9 harmonics. -/
theorem pd_nine {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    25740 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 7)
        + 4620 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3)
      ≤ 12155 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 9)
        + 18018 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 5)
        + 315 * (∑ u ∈ S, ∑ v ∈ S, dot3 u v) := by
  have e0 : ∑ u ∈ S, ∑ v ∈ S, ((230945/32768) * q9Basis0 u * q9Basis0 v)
      = (230945/32768) * (∑ u ∈ S, q9Basis0 u) ^ 2 := sq_expand S _ _
  have e1 : ∑ u ∈ S, ∑ v ∈ S, ((230945/32768) * q9Basis1 u * q9Basis1 v)
      = (230945/32768) * (∑ u ∈ S, q9Basis1 u) ^ 2 := sq_expand S _ _
  have e2 : ∑ u ∈ S, ∑ v ∈ S, ((2078505/256) * q9Basis2 u * q9Basis2 v)
      = (2078505/256) * (∑ u ∈ S, q9Basis2 u) ^ 2 := sq_expand S _ _
  have e3 : ∑ u ∈ S, ∑ v ∈ S, ((2078505/16384) * q9Basis3 u * q9Basis3 v)
      = (2078505/16384) * (∑ u ∈ S, q9Basis3 u) ^ 2 := sq_expand S _ _
  have e4 : ∑ u ∈ S, ∑ v ∈ S, ((122265/32768) * q9Basis4 u * q9Basis4 v)
      = (122265/32768) * (∑ u ∈ S, q9Basis4 u) ^ 2 := sq_expand S _ _
  have e5 : ∑ u ∈ S, ∑ v ∈ S, ((122265/32768) * q9Basis5 u * q9Basis5 v)
      = (122265/32768) * (∑ u ∈ S, q9Basis5 u) ^ 2 := sq_expand S _ _
  have e6 : ∑ u ∈ S, ∑ v ∈ S, ((40755/512) * q9Basis6 u * q9Basis6 v)
      = (40755/512) * (∑ u ∈ S, q9Basis6 u) ^ 2 := sq_expand S _ _
  have e7 : ∑ u ∈ S, ∑ v ∈ S, ((40755/2048) * q9Basis7 u * q9Basis7 v)
      = (40755/2048) * (∑ u ∈ S, q9Basis7 u) ^ 2 := sq_expand S _ _
  have e8 : ∑ u ∈ S, ∑ v ∈ S, ((24453/8192) * q9Basis8 u * q9Basis8 v)
      = (24453/8192) * (∑ u ∈ S, q9Basis8 u) ^ 2 := sq_expand S _ _
  have e9 : ∑ u ∈ S, ∑ v ∈ S, ((24453/8192) * q9Basis9 u * q9Basis9 v)
      = (24453/8192) * (∑ u ∈ S, q9Basis9 u) ^ 2 := sq_expand S _ _
  have e10 : ∑ u ∈ S, ∑ v ∈ S, ((855855/256) * q9Basis10 u * q9Basis10 v)
      = (855855/256) * (∑ u ∈ S, q9Basis10 u) ^ 2 := sq_expand S _ _
  have e11 : ∑ u ∈ S, ∑ v ∈ S, ((855855/4096) * q9Basis11 u * q9Basis11 v)
      = (855855/4096) * (∑ u ∈ S, q9Basis11 u) ^ 2 := sq_expand S _ _
  have e12 : ∑ u ∈ S, ∑ v ∈ S, ((21945/8192) * q9Basis12 u * q9Basis12 v)
      = (21945/8192) * (∑ u ∈ S, q9Basis12 u) ^ 2 := sq_expand S _ _
  have e13 : ∑ u ∈ S, ∑ v ∈ S, ((21945/8192) * q9Basis13 u * q9Basis13 v)
      = (21945/8192) * (∑ u ∈ S, q9Basis13 u) ^ 2 := sq_expand S _ _
  have e14 : ∑ u ∈ S, ∑ v ∈ S, ((9405/512) * q9Basis14 u * q9Basis14 v)
      = (9405/512) * (∑ u ∈ S, q9Basis14 u) ^ 2 := sq_expand S _ _
  have e15 : ∑ u ∈ S, ∑ v ∈ S, ((9405/2048) * q9Basis15 u * q9Basis15 v)
      = (9405/2048) * (∑ u ∈ S, q9Basis15 u) ^ 2 := sq_expand S _ _
  have e16 : ∑ u ∈ S, ∑ v ∈ S, ((855/16384) * q9Basis16 u * q9Basis16 v)
      = (855/16384) * (∑ u ∈ S, q9Basis16 u) ^ 2 := sq_expand S _ _
  have e17 : ∑ u ∈ S, ∑ v ∈ S, ((855/16384) * q9Basis17 u * q9Basis17 v)
      = (855/16384) * (∑ u ∈ S, q9Basis17 u) ^ 2 := sq_expand S _ _
  have e18 : ∑ u ∈ S, ∑ v ∈ S, ((19/16384) * q9Basis18 u * q9Basis18 v)
      = (19/16384) * (∑ u ∈ S, q9Basis18 u) ^ 2 := sq_expand S _ _
  have hpt : ∀ u ∈ S, ∀ v ∈ S,
      19 * ((12155 * (dot3 u v) ^ 9 - 25740 * (dot3 u v) ^ 7
            + 18018 * (dot3 u v) ^ 5 - 4620 * (dot3 u v) ^ 3 + 315 * (dot3 u v)) / 128)
        = (230945/32768) * q9Basis0 u * q9Basis0 v + (230945/32768) * q9Basis1 u * q9Basis1 v + (2078505/256) * q9Basis2 u * q9Basis2 v + (2078505/16384) * q9Basis3 u * q9Basis3 v + (122265/32768) * q9Basis4 u * q9Basis4 v + (122265/32768) * q9Basis5 u * q9Basis5 v + (40755/512) * q9Basis6 u * q9Basis6 v + (40755/2048) * q9Basis7 u * q9Basis7 v + (24453/8192) * q9Basis8 u * q9Basis8 v + (24453/8192) * q9Basis9 u * q9Basis9 v + (855855/256) * q9Basis10 u * q9Basis10 v + (855855/4096) * q9Basis11 u * q9Basis11 v + (21945/8192) * q9Basis12 u * q9Basis12 v + (21945/8192) * q9Basis13 u * q9Basis13 v + (9405/512) * q9Basis14 u * q9Basis14 v + (9405/2048) * q9Basis15 u * q9Basis15 v + (855/16384) * q9Basis16 u * q9Basis16 v + (855/16384) * q9Basis17 u * q9Basis17 v + (19/16384) * q9Basis18 u * q9Basis18 v := by
    intro u hu v hv
    have h := kernel9 u v
    rw [hunit u hu, hunit v hv] at h
    rw [← h]; ring
  have hchain : ∑ u ∈ S, ∑ v ∈ S,
      19 * ((12155 * (dot3 u v) ^ 9 - 25740 * (dot3 u v) ^ 7
            + 18018 * (dot3 u v) ^ 5 - 4620 * (dot3 u v) ^ 3 + 315 * (dot3 u v)) / 128)
      = (230945/32768) * (∑ u ∈ S, q9Basis0 u) ^ 2 + (230945/32768) * (∑ u ∈ S, q9Basis1 u) ^ 2 + (2078505/256) * (∑ u ∈ S, q9Basis2 u) ^ 2 + (2078505/16384) * (∑ u ∈ S, q9Basis3 u) ^ 2 + (122265/32768) * (∑ u ∈ S, q9Basis4 u) ^ 2 + (122265/32768) * (∑ u ∈ S, q9Basis5 u) ^ 2 + (40755/512) * (∑ u ∈ S, q9Basis6 u) ^ 2 + (40755/2048) * (∑ u ∈ S, q9Basis7 u) ^ 2 + (24453/8192) * (∑ u ∈ S, q9Basis8 u) ^ 2 + (24453/8192) * (∑ u ∈ S, q9Basis9 u) ^ 2 + (855855/256) * (∑ u ∈ S, q9Basis10 u) ^ 2 + (855855/4096) * (∑ u ∈ S, q9Basis11 u) ^ 2 + (21945/8192) * (∑ u ∈ S, q9Basis12 u) ^ 2 + (21945/8192) * (∑ u ∈ S, q9Basis13 u) ^ 2 + (9405/512) * (∑ u ∈ S, q9Basis14 u) ^ 2 + (9405/2048) * (∑ u ∈ S, q9Basis15 u) ^ 2 + (855/16384) * (∑ u ∈ S, q9Basis16 u) ^ 2 + (855/16384) * (∑ u ∈ S, q9Basis17 u) ^ 2 + (19/16384) * (∑ u ∈ S, q9Basis18 u) ^ 2 := by
    rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hpt u hu v hv]
    simp only [Finset.sum_add_distrib, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]
  have hagg : ∑ u ∈ S, ∑ v ∈ S,
      19 * ((12155 * (dot3 u v) ^ 9 - 25740 * (dot3 u v) ^ 7
            + 18018 * (dot3 u v) ^ 5 - 4620 * (dot3 u v) ^ 3 + 315 * (dot3 u v)) / 128)
      = 19 / 128 * (12155 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 9)
          - 25740 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 7)
          + 18018 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 5)
          - 4620 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3)
          + 315 * (∑ u ∈ S, ∑ v ∈ S, dot3 u v)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hnn : (0:ℝ) ≤ (230945/32768) * (∑ u ∈ S, q9Basis0 u) ^ 2 + (230945/32768) * (∑ u ∈ S, q9Basis1 u) ^ 2 + (2078505/256) * (∑ u ∈ S, q9Basis2 u) ^ 2 + (2078505/16384) * (∑ u ∈ S, q9Basis3 u) ^ 2 + (122265/32768) * (∑ u ∈ S, q9Basis4 u) ^ 2 + (122265/32768) * (∑ u ∈ S, q9Basis5 u) ^ 2 + (40755/512) * (∑ u ∈ S, q9Basis6 u) ^ 2 + (40755/2048) * (∑ u ∈ S, q9Basis7 u) ^ 2 + (24453/8192) * (∑ u ∈ S, q9Basis8 u) ^ 2 + (24453/8192) * (∑ u ∈ S, q9Basis9 u) ^ 2 + (855855/256) * (∑ u ∈ S, q9Basis10 u) ^ 2 + (855855/4096) * (∑ u ∈ S, q9Basis11 u) ^ 2 + (21945/8192) * (∑ u ∈ S, q9Basis12 u) ^ 2 + (21945/8192) * (∑ u ∈ S, q9Basis13 u) ^ 2 + (9405/512) * (∑ u ∈ S, q9Basis14 u) ^ 2 + (9405/2048) * (∑ u ∈ S, q9Basis15 u) ^ 2 + (855/16384) * (∑ u ∈ S, q9Basis16 u) ^ 2 + (855/16384) * (∑ u ∈ S, q9Basis17 u) ^ 2 + (19/16384) * (∑ u ∈ S, q9Basis18 u) ^ 2 := by
    repeat' apply add_nonneg
    all_goals exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hfin := hagg.symm.trans hchain
  linarith [hfin, hnn]


/-- **The Delsarte bound.** If `f` is non-positive on the off-diagonal inner products and its
aggregated positivity gives `c₀N² ≤ ∑∑f`, then `N ≤ f(1)/c₀`.

The `hpos` hypothesis is what the degree-by-degree positivity facts above supply, once `f` is
written with non-negative Legendre coefficients. -/
theorem lp_bound {S : Finset (Fin 3 → ℝ)} {f : ℝ → ℝ} {c0 : ℝ} (hc0 : 0 < c0)
    (hne : S.Nonempty) (hunit : ∀ u ∈ S, dot3 u u = 1)
    (hoff : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → f (dot3 u v) ≤ 0)
    (hpos : c0 * (S.card : ℝ) ^ 2 ≤ ∑ u ∈ S, ∑ v ∈ S, f (dot3 u v)) :
    (S.card : ℝ) ≤ f 1 / c0 := by
  classical
  have hrow : ∀ u ∈ S, ∑ v ∈ S, f (dot3 u v) ≤ f 1 := by
    intro u hu
    rw [← Finset.add_sum_erase S _ hu, hunit u hu]
    have : ∑ v ∈ S.erase u, f (dot3 u v) ≤ 0 :=
      Finset.sum_nonpos fun v hv =>
        hoff u hu v (Finset.mem_of_mem_erase hv) (Ne.symm (Finset.ne_of_mem_erase hv))
    linarith
  have hle : ∑ u ∈ S, ∑ v ∈ S, f (dot3 u v) ≤ (S.card : ℝ) * f 1 := by
    calc ∑ u ∈ S, ∑ v ∈ S, f (dot3 u v) ≤ ∑ _u ∈ S, f 1 := Finset.sum_le_sum hrow
      _ = (S.card : ℝ) * f 1 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hN : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hne
  rw [le_div_iff₀ hc0]
  nlinarith [hpos, hle]


/-! ## The bound: at most thirteen

Assembling the certificate. `f(t) = (t + 15/17)²(t + 7/22)²(t − 1/2)` has all six Legendre
coefficients positive (`c₀ = 121538/524535`), so degrees 1–5 positivity gives
`c₀N² ≤ ∑∑f`; and its factored form makes `f ≤ 0` on `t ≤ 1/2` immediate. Then
`N ≤ f(1)/c₀ = 807360/60769 = 13.2857… < 14`.

The rational certificate was found by exact search near the numerical LP optimum
(`scripts/delsarte_lp.py`); the true optimum `93/7` is not attained at nice rationals but is
not needed — anything below 14 suffices. -/

/-- **At most thirteen unit vectors on `S²` can be pairwise at angle `≥ 60°`.**

This is the Newton–Gregory bound. It is *not* the kissing number, which is 12: no
linear-programming certificate can reach 12, since the LP optimum saturates near 13.16
(see `scripts/delsarte_lp.py`). Closing the last unit needs Musin's cap extension. -/
theorem card_le_thirteen {S : Finset (Fin 3 → ℝ)} (hne : S.Nonempty)
    (hunit : ∀ u ∈ S, dot3 u u = 1)
    (hcode : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dot3 u v ≤ 1 / 2) :
    S.card ≤ 13 := by
  have hcard : ∑ u ∈ S, ∑ v ∈ S, (1 : ℝ) = ((S.card : ℝ)) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  -- expand ∑∑f in the monomial basis
  have hexp : ∑ u ∈ S, ∑ v ∈ S,
        ((dot3 u v + 15/17) ^ 2 * (dot3 u v + 7/22) ^ 2 * (dot3 u v - 1/2))
      = (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 5)
        + (711/374) * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 4)
        + (112215/139876) * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3)
        + (-91561/279752) * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 2)
        + (-9030/34969) * (∑ u ∈ S, ∑ v ∈ S, dot3 u v)
        + (-11025/279752) * ((S.card : ℝ)) ^ 2 := by
    rw [← hcard]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  have key := lp_bound (f := fun t => (t + 15/17) ^ 2 * (t + 7/22) ^ 2 * (t - 1/2))
    (c0 := 121538/524535) (by norm_num) hne hunit
    (fun u hu v hv huv => by
      have h := hcode u hu v hv huv
      nlinarith [mul_nonneg (sq_nonneg (dot3 u v + 15/17)) (sq_nonneg (dot3 u v + 7/22))])
    (by
      rw [hexp]
      linarith [pd_one S, pd_two hunit, pd_three hunit, pd_four hunit, pd_five hunit])
  norm_num at key
  have h14 : (S.card : ℝ) < 14 := lt_of_le_of_lt key (by norm_num)
  have : S.card < 14 := by exact_mod_cast h14
  omega


/-! ## Musin's polynomial

`pd_nine` exists in order to run Musin's `13 → 12` argument, whose engine is the degree-9
polynomial

`f = P₀ + (8/5)P₁ + (87/25)P₂ + (33/20)P₃ + (49/25)P₄ + (1/10)P₅ + (8/25)P₉`

with every Legendre coefficient nonnegative and `c₀ = 1`. Two properties are needed of it, and
both are proved here: it is nonpositive on `[-59/100, 1/2]`, and — because of the nonnegative
coefficients — it aggregates to `S(X) ≥ N²`.

What is *not* here is Musin's Lemma 3, `S(X) < 13N`, which is where the remaining work is. -/

/-- Musin's degree-9 polynomial, cleared of denominators. `f(1) = 1011/100`. -/
noncomputable def musinF (t : ℝ) : ℝ :=
  (12155 * t ^ 9 - 25740 * t ^ 7 + 18333 * t ^ 5 + 3430 * t ^ 4 - 3320 * t ^ 3
    - 852 * t ^ 2 + 40 * t - 2) / 400

theorem musinF_one : musinF 1 = 1011 / 100 := by rw [musinF]; norm_num

/-- **Musin's polynomial is nonpositive on `[-59/100, 1/2]`.**

The certificate is Markov–Lukács: `-f = (t + 59/100)·s₁ + (1/2 - t)·s₂` with `s₁, s₂` sums of
squares, found by semidefinite programming and rounded to exact rationals (the rounding
fix-up decouples into 2×2 blocks, so the identity below holds in `ℚ` on the nose).

`f(1/2) = -37/204800`, so the bound is tight at the right endpoint; the interior margins are
about ten times larger. -/
theorem musin_f_nonpos {t : ℝ} (h1 : -59/100 ≤ t) (h2 : t ≤ 1/2) : musinF t ≤ 0 := by
  rw [musinF, div_nonpos_iff]
  refine Or.inr ⟨?_, by norm_num⟩
  have h3 : (0:ℝ) ≤ t + 59/100 := by linarith
  have h4 : (0:ℝ) ≤ 1/2 - t := by linarith
  have hs1 : (0:ℝ) ≤ (76759/54500) * ((1) + (-842134/76759) * t ^ 1 + (-464558/76759) * t ^ 2 + (3771727/76759) * t ^ 3 + (-132653/76759) * t ^ 4) ^ 2 + (2616739186267/4183365500) * ((1) * t ^ 1 + (431129169756/2616739186267) * t ^ 2 + (-22829378928093/5233478372534) * t ^ 3 + (418681567591/5233478372534) * t ^ 4) ^ 2 + (1777661204577598786/35653071412887875) * ((1) * t ^ 2 + (-4356941067553075609/14221289636620790288) * t ^ 3 + (-11789733994343664415/3555322409155197572) * t ^ 4) ^ 2 + (46353258851414245898271797/1550120570391666141392000) * ((1) * t ^ 3 + (-89878604644034594828810684/46353258851414245898271797) * t ^ 4) ^ 2 + (161868258469202893132067892075819/10105010429608305605823251746000) * ((1) * t ^ 4) ^ 2 := by positivity
  have hs2 : (0:ℝ) ≤ (6371219/2725000) * ((1) + (-56780825/6371219) * t ^ 1 + (-221468925/6371219) * t ^ 2 + (-55805275/6371219) * t ^ 3 + (214195900/6371219) * t ^ 4) ^ 2 + (3217439334398281/4340392943750) * ((1) * t ^ 1 + (19870226658908075/6434878668796562) * t ^ 2 + (360070864703775/415153462503004) * t ^ 3 + (-16272903313094925/6434878668796562) * t ^ 4) ^ 2 + (3894100270926675641793913/8767522186235315725000) * ((1) * t ^ 2 + (26386852109817979581690125/7788200541853351283587826) * t ^ 3 + (11175551424216615889376125/3894100270926675641793913) * t ^ 4) ^ 2 + (6680895412158831544502159412809751/10611423238275191123888412925000) * ((1) * t ^ 3 + (11275539445581133283917134528224150/6680895412158831544502159412809751) * t ^ 4) ^ 2 + (3866907613045866568310813169825566054/728217599925312638350735375996262859) * ((1) * t ^ 4) ^ 2 := by positivity
  nlinarith [mul_nonneg h3 hs1, mul_nonneg h4 hs2]

/-- **Musin's Lemma 2**: `S(X) ≥ N²` for any set of unit vectors.

Immediate from the Legendre positivity rungs, since every coefficient of `f` is nonnegative
and the constant one is `1`. This is the half of Musin's argument that the linear-programming
machinery supplies; the other half, `S(X) < 13N`, is the open part. -/
theorem musin_lemma2 {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1) :
    ((S.card : ℝ)) ^ 2 ≤ ∑ u ∈ S, ∑ v ∈ S, musinF (dot3 u v) := by
  have hcard : ∑ u ∈ S, ∑ v ∈ S, (1 : ℝ) = ((S.card : ℝ)) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hexp : 400 * (∑ u ∈ S, ∑ v ∈ S, musinF (dot3 u v))
      = 12155 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 9)
        - 25740 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 7)
        + 18333 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 5)
        + 3430 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 4)
        - 3320 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 3)
        - 852 * (∑ u ∈ S, ∑ v ∈ S, (dot3 u v) ^ 2)
        + 40 * (∑ u ∈ S, ∑ v ∈ S, dot3 u v)
        - 2 * ((S.card : ℝ)) ^ 2 := by
    rw [← hcard]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [musinF]; ring
  linarith [pd_one S, pd_two hunit, pd_three hunit, pd_four hunit, pd_five hunit,
    pd_nine hunit, hexp]

/-- **`f(s) ≤ f(-1) = 277/100` on `[-1, -59/100]`.**

The far half of the picture: a point deep in the cap contributes at most what the antipode
itself contributes. Markov–Lukács again, but `f(-1) = 277/100` *exactly*, so the polynomial
`1108 - 400f` has a genuine root at the left endpoint and the Gram matrix there is forced to
be singular. Dividing that root out first leaves a degree-8 problem that is strictly positive
and very well conditioned. -/
theorem musinF_le_antipode {s : ℝ} (h1 : -1 ≤ s) (h2 : s ≤ -59/100) :
    musinF s ≤ 277/100 := by
  have h3 : (0:ℝ) ≤ s + 1 := by linarith
  have h4 : (0:ℝ) ≤ -59/100 - s := by linarith
  have hs0 : (0:ℝ) ≤ (35603114833/4000000) * ((1) + (1509340609013/1780155741650) * s ^ 1 + (-10241552784/35603114833) * s ^ 2 + (10085189216/35603114833) * s ^ 3 + (15755402900/35603114833) * s ^ 4) ^ 2 + (3179788589364019615154631/356031148330000000000) * ((1) * s ^ 1 + (604008504460331379657700/1059929529788006538384877) * s ^ 2 + (-1179707744912929194870400/3179788589364019615154631) * s ^ 3 + (16363887445731573105000/1059929529788006538384877) * s ^ 4) ^ 2 + (900540702154730556505519399459272333/105992952978800653838487700000000) * ((1) * s ^ 2 + (807694259683317744885137378001063359/1801081404309461113011038798918544666) * s ^ 3 + (-444293271660575187268775948381816800/900540702154730556505519399459272333) * s ^ 4) ^ 2 + (4084651109103329394814576343442985793382100524643/360216280861892222602207759783708933200000000) * ((1) * s ^ 3 + (3855005076418804734659875742891127631865088730468/4084651109103329394814576343442985793382100524643) * s ^ 4) ^ 2 + (296950049373516718456396446358977384488424406011291626196151/306348833182749704611093225758223934503657539348225000000) * ((1) * s ^ 4) ^ 2 := by positivity
  have hs1 : (0:ℝ) ≤ (528188387/40000) * ((1) + (-4027188384/13204709675) * s ^ 1 + (72781289/2640941935) * s ^ 2 + (-517044726/2640941935) * s ^ 3) ^ 2 + (74469497772628270947/6602354837500000) * ((1) * s ^ 1 + (-918715570409667015/49646331848418847298) * s ^ 2 + (19777273403232150565/74469497772628270947) * s ^ 3) ^ 2 + (1172697552184277282706000807643/49646331848418847298000000) * ((1) * s ^ 2 + (-871746286494808151842503424670/1172697552184277282706000807643) * s ^ 3) ^ 2 + (22310367357327284425966292475722388918889/1759046328276415924059001211464500000) * ((1) * s ^ 3) ^ 2 := by positivity
  have key : (0:ℝ) ≤ (s + 1) * (((35603114833/4000000) * ((1) + (1509340609013/1780155741650) * s ^ 1 + (-10241552784/35603114833) * s ^ 2 + (10085189216/35603114833) * s ^ 3 + (15755402900/35603114833) * s ^ 4) ^ 2 + (3179788589364019615154631/356031148330000000000) * ((1) * s ^ 1 + (604008504460331379657700/1059929529788006538384877) * s ^ 2 + (-1179707744912929194870400/3179788589364019615154631) * s ^ 3 + (16363887445731573105000/1059929529788006538384877) * s ^ 4) ^ 2 + (900540702154730556505519399459272333/105992952978800653838487700000000) * ((1) * s ^ 2 + (807694259683317744885137378001063359/1801081404309461113011038798918544666) * s ^ 3 + (-444293271660575187268775948381816800/900540702154730556505519399459272333) * s ^ 4) ^ 2 + (4084651109103329394814576343442985793382100524643/360216280861892222602207759783708933200000000) * ((1) * s ^ 3 + (3855005076418804734659875742891127631865088730468/4084651109103329394814576343442985793382100524643) * s ^ 4) ^ 2 + (296950049373516718456396446358977384488424406011291626196151/306348833182749704611093225758223934503657539348225000000) * ((1) * s ^ 4) ^ 2) + (s + 1) * (-59/100 - s) * ((528188387/40000) * ((1) + (-4027188384/13204709675) * s ^ 1 + (72781289/2640941935) * s ^ 2 + (-517044726/2640941935) * s ^ 3) ^ 2 + (74469497772628270947/6602354837500000) * ((1) * s ^ 1 + (-918715570409667015/49646331848418847298) * s ^ 2 + (19777273403232150565/74469497772628270947) * s ^ 3) ^ 2 + (1172697552184277282706000807643/49646331848418847298000000) * ((1) * s ^ 2 + (-871746286494808151842503424670/1172697552184277282706000807643) * s ^ 3) ^ 2 + (22310367357327284425966292475722388918889/1759046328276415924059001211464500000) * ((1) * s ^ 3) ^ 2)) :=
    mul_nonneg h3 (add_nonneg hs0 (mul_nonneg (mul_nonneg h3 h4) hs1))
  rw [musinF, div_le_iff₀ (by norm_num : (0:ℝ) < 400)]
  nlinarith [key]

/-- **`h₀ < 13` and `h₁ < 13`**, the first two cases of Musin's Lemma 3.

`h₀ = f(1) = 1011/100`. `h₁ = f(1) + f(-1) = 1288/100 = 12.88`: a single point in the cap
contributes at most `f(-1)`. Both are comfortably under `13`; the remaining cases `h₂, h₃, h₄`
need the geometry of several points in the cap and are not proved here. -/
theorem musin_h_zero : musinF 1 < 13 := by rw [musinF]; norm_num

theorem musin_h_one {s : ℝ} (h1 : -1 ≤ s) (h2 : s ≤ -59/100) :
    musinF 1 + musinF s < 13 := by
  have h := musinF_le_antipode h1 h2
  have h0 : musinF 1 = 1011/100 := by rw [musinF]; norm_num
  rw [h0]
  linarith

/-! ## Harvesting thirteen

`card_le_thirteen` is unconditional, so the physics it implies should be too. It is stated
for `Fin 3 → ℝ` with `dot3`; the configurations live in `EuclideanSpace ℝ (Fin 3)` with its
norm. The two are the same type, and these lemmas are the dictionary. -/

theorem dot3_eq_inner (u v : E3) : dot3 u v = inner ℝ u v := by
  rw [PiLp.inner_apply]
  simp [dot3, Fin.sum_univ_three, RCLike.inner_apply]
  ring

theorem dot3_self_of_norm {u : E3} (h : ‖u‖ = 1) : dot3 u u = 1 := by
  rw [dot3_eq_inner, real_inner_self_eq_norm_sq, h]
  norm_num

theorem dot3_le_half {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : 1 ≤ dist u v) :
    dot3 u v ≤ 1 / 2 := by
  have hsq : (1 : ℝ) ≤ dist u v ^ 2 := by nlinarith [dist_nonneg (x := u) (y := v)]
  rw [dist_eq_norm, norm_sub_sq_real, hu, hv] at hsq
  rw [dot3_eq_inner]
  linarith

/-- **The Newton–Gregory bound, in the configuration's own language.**

`EuclideanSpace ℝ (Fin 3)` is `WithLp 2 (Fin 3 → ℝ)`, which is a *structure*, not a type
synonym — so the plain-function statement has to be transported across `WithLp.ofLp`. -/
theorem kissing_le_thirteen (S : Finset E3) (hunit : ∀ u ∈ S, ‖u‖ = 1)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ dist u v) : S.card ≤ 13 := by
  classical
  have hinj : Set.InjOn (fun u : E3 => WithLp.ofLp u) ↑S :=
    fun a _ b _ h => WithLp.ofLp_injective _ h
  rw [← Finset.card_image_of_injOn hinj]
  set T : Finset (Fin 3 → ℝ) := S.image (fun u : E3 => WithLp.ofLp u) with hT
  have hmem : ∀ x ∈ T, ∃ w ∈ S, WithLp.ofLp w = x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨w, hw, rfl⟩
  rcases T.eq_empty_or_nonempty with h | hne
  · simp [h]
  refine card_le_thirteen hne (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · obtain ⟨w, hw, rfl⟩ := hmem x hx
    exact dot3_self_of_norm (hunit w hw)
  · obtain ⟨w, hw, rfl⟩ := hmem x hx
    obtain ⟨w', hw', rfl⟩ := hmem y hy
    exact dot3_le_half (hunit w hw) (hunit w' hw')
      (hsep w hw w' hw' fun h => hxy (by rw [h]))

/-- **Unconditional**: no particle has more than thirteen bonds. -/
theorem card_neighbors_le_thirteen {X : Finset E3} (hX : HardCore X) (z : E3) :
    (neighbors X z).card ≤ 13 := by
  classical
  have hinj : Set.InjOn (· - z) (neighbors X z) := fun a _ b _ h => by
    simpa using sub_left_injective h
  rw [← Finset.card_image_of_injOn hinj]
  refine kissing_le_thirteen _ ?_ ?_
  · intro u hu
    simp only [Finset.mem_image, neighbors, Finset.mem_filter] at hu
    obtain ⟨w, ⟨_, hw2⟩, rfl⟩ := hu
    rw [← hw2, dist_eq_norm]
    exact norm_sub_rev w z
  · intro u hu v hv huv
    simp only [Finset.mem_image, neighbors, Finset.mem_filter] at hu hv
    obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hu
    obtain ⟨b, ⟨hb1, _⟩, rfl⟩ := hv
    have hab : a ≠ b := fun h => huv (by rw [h])
    have hd : dist (a - z) (b - z) = dist a b := by
      simp [dist_eq_norm, sub_sub_sub_cancel_right]
    rw [hd]
    exact hX a ha1 b hb1 hab

/-- **Unconditional bulk bound**, `2E ≤ 13N`. -/
theorem contactCount_le_thirteen {X : Finset E3} (hX : HardCore X) :
    contactCount X ≤ 13 * X.card := by
  calc contactCount X ≤ ∑ _z ∈ X, 13 :=
        Finset.sum_le_sum fun z _ => card_neighbors_le_thirteen hX z
    _ = 13 * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The energy of a hard-core configuration in space: `-1` per bond. -/
noncomputable def energy (X : Finset E3) : ℝ := -(contactCount X : ℝ) / 2

/-- **`E ≥ −6.5N`, unconditionally.**

The kissing bound `12` would give `−6N`, and that is the true constant; `13` is what a
linear-programming certificate can prove, and `13.158` is what the method can *ever* prove
(`scripts/delsarte_lp.py`). The gap of one half per particle is the whole thirteen-spheres
problem. -/
theorem energy_ge_thirteen {X : Finset E3} (hX : HardCore X) :
    -(13 / 2 : ℝ) * X.card ≤ energy X := by
  have h := contactCount_le_thirteen hX
  have hr : (contactCount X : ℝ) ≤ 13 * (X.card : ℝ) := by exact_mod_cast h
  rw [energy]
  linarith

/-- The conditional bound, for comparison: the kissing number `12` gives `−6N`. -/
theorem energy_ge_twelve (hk : KissingBound3) {X : Finset E3} (hX : HardCore X) :
    -6 * (X.card : ℝ) ≤ energy X := by
  have h := contactCount_le hk hX
  have hr : (contactCount X : ℝ) ≤ 12 * (X.card : ℝ) := by exact_mod_cast h
  rw [energy]
  linarith

end Kissing3D
