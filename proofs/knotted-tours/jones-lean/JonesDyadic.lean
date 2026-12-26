/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this formalization for the Hamiltonian knots manuscript.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card

/-!
# Sparse outputs of an integral matrix on binary inputs

A basis of independent parity differences between inputs in a single fiber lifts
to columns of an odd determinant. Each such column contributes a full power of
two to the determinant of the product. This avoids the need to choose Smith data.
-/

namespace JonesDyadic

open Matrix Module Finset

/-- At most `s` nonzero entries can be recorded by `s` index-value pairs with blanks. -/
theorem sparse_count {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype K] [DecidableEq K] [Zero K] (s : ℕ) :
    #{y : ι → K | #{i | y i ≠ 0} ≤ s} ≤ (1 + Fintype.card ι * Fintype.card K) ^ s := by
  induction s with
  | zero =>
    rw [pow_zero]
    apply card_le_one_iff.mpr
    intro x y hx hy
    have h (v : ι → K) (hv : #{i | v i ≠ 0} ≤ 0) : v = 0 := by
      funext i
      by_contra hi
      have : 0 < #{j | v j ≠ 0} := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      omega
    exact (h x (mem_filter.mp hx).2).trans (h y (mem_filter.mp hy).2).symm
  | succ s ih =>
    let A : Finset (ι → K) := {v | #{i | v i ≠ 0} ≤ s}
    let put : Option (ι × K) × (ι → K) → ι → K := fun (o, v) =>
      o.elim v (fun iv => Function.update v iv.1 iv.2)
    refine le_trans (b := #((univ : Finset (Option (ι × K))) ×ˢ A))
      (card_le_card_of_surjOn put ?_) ?_
    · intro v hv
      have h := (mem_filter.mp hv).2
      by_cases hzero : ∀ i, v i = 0
      · exact ⟨(none, v), mem_product.mpr ⟨mem_univ _, by simp [A, hzero]⟩, rfl⟩
      obtain ⟨i, hi⟩ := not_forall.mp hzero
      have hm : i ∈ ({j | v j ≠ 0} : Finset ι) := mem_filter.mpr ⟨mem_univ _, hi⟩
      have hsub : ({j | Function.update v i 0 j ≠ 0} : Finset ι) ⊆
          ({j | v j ≠ 0} : Finset ι).erase i := by
        intro j hj
        by_cases hji : j = i
        · simp [hji] at hj
        · simpa [mem_erase, hji] using hj
      have hc := card_le_card hsub
      rw [card_erase_of_mem hm] at hc
      refine ⟨(some (i, v i), Function.update v i 0), mem_product.mpr
        ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, ?_⟩
      · exact hc.trans (by omega)
      · simp [put]
    · rw [card_product, card_univ, Fintype.card_option, Fintype.card_prod, pow_succ',
        Nat.add_comm _ 1]
      exact Nat.mul_le_mul_left _ ih

/-- Every column divisible by `a` contributes another factor `a` to the determinant. -/
theorem column_power_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (a : ℤ) (s : Finset ι) (hs : ∀ j ∈ s, ∀ i, a ∣ A i j) :
    a ^ s.card ∣ A.det := by
  rw [Matrix.det_apply']
  apply dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [← prod_const]
  exact (prod_dvd_prod_of_dvd (fun _ => a) (fun j => A (σ j) j)
    (fun j hj => hs j hj _)).trans (prod_dvd_prod_of_subset s univ _ (subset_univ _))

/-- A lift of a binary basis has odd determinant. -/
theorem odd_basis_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Basis ι (ZMod 2) (ι → ZMod 2)) (w : ι → ι → ℤ)
    (hw : ∀ j i, (w j i : ZMod 2) = E j i) :
    ¬ (2 : ℤ) ∣ (Matrix.of w)ᵀ.det := by
  rw [det_transpose]
  have hm : (Int.castRingHom (ZMod 2)).mapMatrix (Matrix.of w) = Matrix.of E := by
    ext i j
    exact hw i j
  have h := (Pi.basisFun (ZMod 2) ι).isUnit_det E
  rw [Pi.basisFun_det_apply, ← hm, ← RingHom.map_det] at h
  intro hd
  exact h.ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by simpa using hd))


/-- Reductions modulo two of integer vectors sent to multiples of `2^h`. -/
def parityKernel {ι : Type*} [Fintype ι] (C : Matrix ι ι ℤ) (h : ℕ) :
    Set (ι → ZMod 2) :=
  {v | ∃ w : ι → ℤ, (∀ i, (w i : ZMod 2) = v i) ∧ ∀ i, (2 : ℤ) ^ h ∣ (C *ᵥ w) i}

/-- Independent liftable parities force powers of two in the determinant. -/
theorem independent_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ) (h : ℕ) (S : Set (ι → ZMod 2)) [Fintype S]
    (hs : S ⊆ parityKernel C h) (hli : LinearIndepOn (ZMod 2) id S) :
    (2 : ℤ) ^ (h * Fintype.card S) ∣ C.det := by
  classical
  let B := Basis.extend hli
  let E := B.reindex (B.indexEquiv (Pi.basisFun (ZMod 2) ι))
  have hr : S ⊆ Set.range E := by
    dsimp only [E, B]
    rw [Basis.range_reindex, Basis.range_extend]
    exact Basis.subset_extend hli
  let t := univ.filter (fun j => E j ∈ S)
  have hcard : Fintype.card S ≤ t.card := by
    rw [← Set.toFinset_card S]
    refine card_le_card_of_surjOn E ?_
    intro v hv
    have hvs : v ∈ S := by simpa using hv
    obtain ⟨j, rfl⟩ := hr hvs
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hvs⟩, rfl⟩
  have ex (j : ι) : ∃ w : ι → ℤ, (∀ i, (w i : ZMod 2) = E j i) ∧
      (j ∈ t → ∀ i, (2 : ℤ) ^ h ∣ (C *ᵥ w) i) := by
    by_cases hj : j ∈ t
    · obtain ⟨w, hw, hd⟩ := hs (mem_filter.mp hj).2
      exact ⟨w, hw, fun _ => hd⟩
    · exact ⟨fun i => ((E j i).val : ℤ), by simp, fun hh => (hj hh).elim⟩
  choose w hw hd using ex
  have hv := column_power_dvd (C * (Matrix.of w)ᵀ) ((2 : ℤ) ^ h) t
    (fun j hj i => hd j hj i)
  rw [det_mul, ← pow_mul] at hv
  exact (pow_dvd_pow _ (Nat.mul_le_mul_left h hcard)).trans
    (Int.prime_two.pow_dvd_of_dvd_mul_right _ (odd_basis_det E w hw) hv)

/-- A set of distinct kernel parities has at most `2^(d/h)` elements if
`2^(d+1)` does not divide the determinant. -/
theorem kernel_bound {α ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (C : Matrix ι ι ℤ) (h d : ℕ) (hh : 0 < h) (hdet : ¬ (2 : ℤ) ^ (d + 1) ∣ C.det)
    (f : α → ι → ZMod 2) (hf : Function.Injective f) (hk : ∀ x, f x ∈ parityKernel C h) :
    Fintype.card α ≤ 2 ^ (d / h) := by
  classical
  obtain ⟨S, hs, hspan, hli⟩ := exists_linearIndependent (ZMod 2) (Set.range f)
  have hker : S ⊆ parityKernel C h := hs.trans (Set.range_subset_iff.mpr hk)
  have hv := independent_dvd C h S hker hli
  have hsize : Fintype.card S ≤ d / h := by
    rw [Nat.le_div_iff_mul_le hh, Nat.mul_comm]
    exact le_of_not_gt (fun hlt => hdet ((pow_dvd_pow _ hlt).trans hv))
  let T := Submodule.span (ZMod 2) (Set.range ((↑) : S → ι → ZMod 2))
  have hT (x : α) : f x ∈ T := by
    have heq : Set.range ((↑) : S → ι → ZMod 2) = S := Subtype.range_coe_subtype
    dsimp only [T]
    rw [heq, hspan]
    exact Submodule.subset_span (Set.mem_range_self _)
  let g : α → T := fun x => ⟨f x, hT x⟩
  have hg : Function.Injective g := fun _ _ e => hf (congrArg Subtype.val e)
  refine (Fintype.card_le_of_injective g hg).trans ?_
  rw [Module.card_fintype (Basis.span hli), ZMod.card]
  exact Nat.pow_le_pow_right (by decide) hsize

/-- The matrix output modulo the dyadic modulus, after translation by `b`. -/
def residue {ι : Type*} [Fintype ι] (C : Matrix ι ι ℤ) (h : ℕ) (b : ι → ℤ)
    (x : ι → ZMod 2) (i : ι) : ZMod (2 ^ h) :=
  ((C *ᵥ ((fun j => ((x j).val : ℤ)) - b)) i : ℤ)

/-- A collision of translated outputs lifts the difference of the input parities. -/
theorem collision {ι : Type*} [Fintype ι] (C : Matrix ι ι ℤ) (h : ℕ) (b : ι → ℤ)
    {x y : ι → ZMod 2} (he : residue C h b x = residue C h b y) :
    x - y ∈ parityKernel C h := by
  refine ⟨(fun j => ((x j).val : ℤ)) - (fun j => ((y j).val : ℤ)), by simp, ?_⟩
  intro i
  have heq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ h)).mp
    ((Int.cast_sub _ _).trans (sub_eq_zero.mpr (congrFun he i)))
  simpa only [Nat.cast_pow, Nat.cast_ofNat, mulVec_sub, Pi.sub_apply, sub_sub_sub_cancel_right]
    using heq

/-- Each residue vector has at most `2^(d/h)` preimages, even after restricting
to an arbitrary set of Boolean inputs. -/
theorem fiber_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ) (h d : ℕ) (hh : 0 < h) (hdet : ¬ (2 : ℤ) ^ (d + 1) ∣ C.det)
    (b : ι → ℤ) (A : Finset (ι → ZMod 2)) (z : ι → ZMod (2 ^ h)) :
    #{x ∈ A | residue C h b x = z} ≤ 2 ^ (d / h) := by
  let B := A.filter (fun x => residue C h b x = z)
  by_cases hempty : B.Nonempty
  · obtain ⟨y, hy⟩ := hempty
    rw [← Fintype.card_coe]
    refine kernel_bound C h d hh hdet (fun x : B => x.val - y) ?_ ?_
    · intro x x' e
      exact Subtype.ext (sub_left_inj.mp e)
    · intro x
      exact collision C h b ((mem_filter.mp x.property).2.trans (mem_filter.mp hy).2.symm)
  · change B.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hempty, card_empty]
    exact Nat.zero_le _

/-- A sparse dyadic output occupies a small fraction of the Boolean input cube
whenever `d / h` and the cost of specifying the nonzero entries are small. -/
theorem sparse_mod_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℤ)
    (h d s : ℕ) (hh : 0 < h) (hdet : ¬ (2 : ℤ) ^ (d + 1) ∣ C.det) (b : ι → ℤ) :
    #{x : ι → ZMod 2 |
      #{i | ¬ (2 : ℤ) ^ h ∣ (C *ᵥ ((fun j => ((x j).val : ℤ)) - b)) i} ≤ s} ≤
      (1 + Fintype.card ι * 2 ^ h) ^ s * 2 ^ (d / h) := by
  let A : Finset (ι → ZMod 2) :=
    {x | #{i | ¬ (2 : ℤ) ^ h ∣ (C *ᵥ ((fun j => ((x j).val : ℤ)) - b)) i} ≤ s}
  let T : Finset (ι → ZMod (2 ^ h)) := {z | #{i | z i ≠ 0} ≤ s}
  have hmap (x : ι → ZMod 2) (hx : x ∈ A) : residue C h b x ∈ T := by
    simpa [T, residue, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] using (mem_filter.mp hx).2
  have ht : T.card ≤ (1 + Fintype.card ι * 2 ^ h) ^ s := by
    simpa only [ZMod.card] using (sparse_count (ι := ι) (K := ZMod (2 ^ h)) s)
  rw [Nat.mul_comm]
  exact (card_le_mul_card_image_of_maps_to hmap _
    (fun z _ => fiber_bound C h d hh hdet b A z)).trans (Nat.mul_le_mul_left _ ht)

/-- Section 15 with determinant budget `6mR` and modulus `2^(24m+1)`, where
`R` is the matrix size. The arbitrary offset includes a fixed second bit vector. -/
theorem sparse_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℤ)
    (m s : ℕ) (hdet : ¬ (2 : ℤ) ^ (6 * m * Fintype.card ι + 1) ∣ C.det) (b : ι → ℤ) :
    #{x : ι → ZMod 2 |
      #{i | ¬ (2 : ℤ) ^ (24 * m + 1) ∣ (C *ᵥ ((fun j => ((x j).val : ℤ)) - b)) i} ≤ s} ≤
      (1 + Fintype.card ι * 2 ^ (24 * m + 1)) ^ s * 2 ^ (Fintype.card ι / 4) := by
  refine (sparse_mod_bound C _ _ s (Nat.succ_pos (24 * m)) hdet b).trans ?_
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (24 * m))
  rw [← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right 4 (Nat.mul_div_le _ _)).trans ?_
  rw [Nat.mul_comm _ 4, ← Nat.mul_assoc 4, ← Nat.mul_assoc 4 6]
  exact Nat.mul_le_mul_right _ (Nat.le_succ (24 * m))
end JonesDyadic
