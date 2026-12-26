/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackPool

/-! # A common minor for a pair of frequencies

For two given witness pools restrict the product to a popular sum.
Differences from one representation give simultaneous short residues.
-/

namespace DyadicPack

open Finset Matrix

variable {r M T k h : ℕ}

private theorem popular {α β : Type*} [DecidableEq β] (U : Finset α) (f : α → β)
    (hu : U.Nonempty) :
    ∃ z ∈ U.image f, #U ≤ #(U.image f) * #{x ∈ U | f x = z} := by
  obtain ⟨z,hz,he⟩ := exists_max_image (U.image f) (fun y => #{x ∈ U | f x = y})
    (hu.image f)
  refine ⟨z,hz,?_⟩
  rw [mul_comm]
  exact card_le_mul_card_image_of_maps_to (f := f) (fun x hx => mem_image_of_mem _ hx) _ he

variable {p p' : ZMod (2^k)} {A : Matrix (Fin r) (Fin r) ℤ}
  {U V : Finset (Fin r → ℤ)}

/-- Sum of two witness vectors. -/
def combine (z : (Fin r → ℤ) × (Fin r → ℤ)) := z.1 + z.2

theorem sum_size (hu : Pool p A M T U) (hv : Pool p' A M T V) :
    #((U ×ˢ V).image combine) ≤ (4*M+1)^r := by
  let I := Icc (-2*(M:ℤ)) (2*(M:ℤ))
  let B := Fintype.piFinset (fun _ : Fin r => I)
  have he : #I = 4*M+1 := by rw [Int.card_Icc]; omega
  have hc : #B = (4*M+1)^r := by simp [B,Fintype.card_piFinset,he]
  refine le_trans (card_le_card ?_) hc.le
  intro x hx
  obtain ⟨⟨u,v⟩,hh,rfl⟩ := mem_image.mp hx
  obtain ⟨h₁,h₂⟩ := mem_product.mp hh
  apply Fintype.mem_piFinset.mpr
  intro i
  have h₃ := abs_le.mp (hu.bounded u h₁ i)
  have h₄ := abs_le.mp (hv.bounded v h₂ i)
  simp only [I,mem_Icc,combine,Pi.add_apply]
  omega

private theorem one_difference (hu : Pool p A M T U) {x x₀ : Fin r → ℤ}
    (hx : x ∈ U) (hx₀ : x₀ ∈ U) (i : Fin r) :
    Near p (2*T) (residue (2^k) A (x-x₀) i) := by
  simpa only [residue,mulVec_sub,Pi.sub_apply,Int.cast_sub] using
    (hu.close x hx i).sub (hu.close x₀ hx₀ i)

private theorem fibre (hd : ¬ (2:ℤ)^(h+1) ∣ A.det)
    (hu : Pool p A M T U) (hv : Pool p' A M T V)
    {z : Fin r → ℤ} (hz : z ∈ (U ×ˢ V).image combine) :
    #{x ∈ U ×ˢ V | combine x = z} ≤
      (#(joint p p' (2*T)) * (2^h * (2*(2*M)) / 2^k + 1))^r := by
  obtain ⟨⟨u,v⟩,hh,rfl⟩ := mem_image.mp hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp hh
  let F := (U ×ˢ V).filter fun x => combine x = combine (u,v)
  let f (x : (Fin r → ℤ) × (Fin r → ℤ)) := x.1 - u
  have hj : Set.InjOn f F := by
    intro x hx y hy e
    have hs := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hf : x.1 = y.1 := sub_left_inj.mp e
    change x.1 + x.2 = y.1 + y.2 at hs
    rw [hf] at hs
    exact Prod.ext hf (add_left_cancel hs)
  change #F ≤ _
  rw [← card_image_of_injOn hj]
  apply box_bound hd
  · intro w hw i
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hw
    have hu' := abs_le.mp (hu.bounded x (mem_product.mp (mem_filter.mp hx).1).1 i)
    have hu₀ := abs_le.mp (hu.bounded u h₁ i)
    simp only [f,Pi.sub_apply,abs_le]
    omega
  intro w hw i
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hw
  obtain ⟨hxy,he⟩ := mem_filter.mp hx
  obtain ⟨hx',hy'⟩ := mem_product.mp hxy
  refine mem_joint.mpr ⟨one_difference hu hx' h₁ i,?_⟩
  have hdif : f (x,y) = v-y := by
    change x-u = v-y
    rw [sub_eq_sub_iff_add_eq_add]
    rw [add_comm v u]
    exact he
  rw [hdif]
  exact one_difference hv h₂ hy' i

/-- Pigeonhole bound on the product of two witness counts. -/
theorem pair_bound (hd : ¬ (2:ℤ)^(h+1) ∣ A.det)
    (hu : Pool p A M T U) (hv : Pool p' A M T V) :
    #U * #V ≤ ((4*M+1) * #(joint p p' (2*T)) * (2^h * (2*(2*M)) / 2^k + 1))^r := by
  rw [← card_product,mul_assoc,mul_pow]
  by_cases hem : (U ×ˢ V).Nonempty
  · obtain ⟨z,hz,hc⟩ := popular _ combine hem
    exact hc.trans (Nat.mul_le_mul (sum_size hu hv) (fibre hd hu hv hz))
  rw [not_nonempty_iff_eq_empty.mp hem,card_empty]
  exact Nat.zero_le _

theorem large_bound (hd : ¬ (2:ℤ)^(h+1) ∣ A.det)
    (hu : Pool p A M T U) (hv : Pool p' A M T V) (hm : M < 2^k) :
    #U * #V ≤ ((4*M+1) * #(joint p p' (2*T)) * (4*2^h))^r := by
  refine (pair_bound hd hu hv).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ?_) _)
  have hl : 2^h * (2*(2*M)) / 2^k < 4*2^h := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc
      _ = (4*2^h)*M := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hm (by positivity)
  exact hl

end DyadicPack
