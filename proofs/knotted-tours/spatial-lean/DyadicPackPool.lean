/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackFibre

/-! # One or two small modular images -/

namespace DyadicPack

open Finset Matrix

variable {r M T q k h : ℕ}

/-- The product pz has a signed representative of size at most T. -/
def Near (p : ZMod q) (T : ℕ) (z : ZMod q) : Prop :=
  ∃ a : ℤ, |a| ≤ (T:ℤ) ∧ (a : ZMod q) = p * z

open scoped Classical in
/-- Allowed residues for one frequency. -/
noncomputable def small [NeZero q] (p : ZMod q) (T : ℕ) : Finset (ZMod q) :=
  univ.filter (Near p T)

/-- Allowed residues for two frequencies at once. -/
noncomputable def joint [NeZero q] (p p' : ZMod q) (T : ℕ) : Finset (ZMod q) :=
  small p T ∩ small p' T

variable {p p' z w : ZMod q}

theorem mem_small [NeZero q] : z ∈ small p T ↔ Near p T z := by simp [small]

theorem mem_joint [NeZero q] : z ∈ joint p p' T ↔ Near p T z ∧ Near p' T z := by
  simp [joint,mem_small]

theorem Near.sub (hz : Near p T z) (hw : Near p T w) : Near p (2*T) (z-w) := by
  obtain ⟨x,hx,he⟩ := hz
  obtain ⟨y,hy,hf⟩ := hw
  refine ⟨x-y,?_,by rw [Int.cast_sub,he,hf,mul_sub]⟩
  rw [abs_le] at hx hy ⊢
  omega

theorem small_size [NeZero q] (hp : IsUnit p) : #(small p T) ≤ 2*T+1 := by
  let s := Icc (-(T:ℤ)) (T:ℤ)
  let t := s.image (fun x : ℤ => (x : ZMod q))
  have hi : #t ≤ #s := card_image_le
  have hs : #s = 2*T+1 := by
    rw [Int.card_Icc]
    omega
  refine le_trans ?_ (hi.trans_eq hs)
  refine card_le_card_of_injOn (fun a => p*a) ?_ (fun _ _ _ _ e => hp.mul_right_inj.mp e)
  intro z hz
  obtain ⟨x,hx,he⟩ := mem_small.mp hz
  exact mem_image.mpr ⟨x, mem_Icc.mpr (abs_le.mp hx), he⟩

/-- A pool of integer Fourier witnesses for one numerator. -/
structure Pool (p : ZMod q) (A : Matrix (Fin r) (Fin r) ℤ) (M T : ℕ)
    (B : Finset (Fin r → ℤ)) : Prop where
  bounded : ∀ x ∈ B, ∀ i, |x i| ≤ M
  close : ∀ x ∈ B, ∀ i, Near p T (residue q A x i)

theorem single_bound {p : ZMod (2^k)} (hp : IsUnit p)
    {A : Matrix (Fin r) (Fin r) ℤ} (hd : ¬ (2:ℤ)^(h+1) ∣ A.det)
    {B : Finset (Fin r → ℤ)} (hb : Pool p A M T B) :
    #B ≤ ((2*T+1) * (2^h * (2*M) / 2^k + 1)) ^ r := by
  have hs : ∀ x ∈ B, ∀ i, residue (2^k) A x i ∈ small p T :=
    fun x hx i => mem_small.mpr (hb.close x hx i)
  exact (box_bound hd _ _ hb.bounded hs).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (small_size hp)) _)

end DyadicPack
