/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackNumerators

/-! # Many common small residues force a short congruence -/

namespace DyadicPack

open Finset

variable {q T b L : ℕ}

private theorem remove_floors (hb : b ≤ 2*T)
    (hs : L ≤ (4*b*T/q + 1) * (2*T/b + 1)) :
    L*b*q ≤ b*q + 2*T*q + 16*b*T^2 := by
  have h₁ : (4*b*T/q+1)*q ≤ 4*b*T+q := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have h₂ : (2*T/b+1)*b ≤ 2*T+b := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  calc
    _ ≤ ((4*b*T/q + 1) * (2*T/b + 1))*b*q :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)
    _ = ((4*b*T/q+1)*q) * ((2*T/b+1)*b) := by ring
    _ ≤ (4*b*T+q) * (2*T+b) := Nat.mul_le_mul h₁ h₂
    _ ≤ _ := by linarith [Nat.mul_le_mul_left (4*b*T) hb]

private theorem length_bound (hq : 0 < q) (hb : b ≤ 2*T)
    (hs : L ≤ (4*b*T/q + 1) * (2*T/b + 1))
    (hl : 2*(q+16*T^2) ≤ L*q) : b*L ≤ 4*T := by
  apply Nat.le_of_mul_le_mul_right _ hq
  linarith [remove_floors hb hs, Nat.mul_le_mul_left b hl]

variable [NeZero q] {p p' : ZMod q}

private theorem congruent_points (p p' : ZMod q) (T : ℕ) :
    ∃ w : ZMod q → ℤ × ℤ, ∀ z ∈ joint p p' T,
      height (w z) ≤ T ∧ ((w z).1 : ZMod q) = p*z ∧ ((w z).2 : ZMod q) = p'*z := by
  have hf (z) (hz : z ∈ joint p p' T) :
      ∃ v : ℤ × ℤ, height v ≤ T ∧ (v.1 : ZMod q) = p*z ∧ (v.2 : ZMod q) = p'*z := by
    obtain ⟨⟨x,hx,hu⟩,y,hy,hv⟩ := mem_joint.mp hz
    exact ⟨(x,y),height_le.mpr ⟨hx,hy⟩,hu,hv⟩
  choose! w hw using hf
  exact ⟨w,hw⟩

/-- Once the constant and area terms are absorbed by the common residue
count, the shortest difference has both coordinates at most 4T/L. -/
theorem short_pair (hp : IsUnit p) (hl : 2*(q+16*T^2) ≤ L*q)
    (hc : L ≤ #(joint p p' T)) : Short p p' (4*T/L) := by
  have hq := NeZero.pos q
  have ht : 2 ≤ L := by
    apply Nat.le_of_mul_le_mul_right _ hq
    omega
  obtain ⟨w,hw⟩ := congruent_points p p' T
  have hi : Set.InjOn w (joint p p' T) := by
    intro i ei j ej he
    apply hp.mul_right_inj.mp
    rw [← (hw i ei).2.1,← (hw j ej).2.1,he]
  have hd (i) (ei : i ∈ joint p p' T) (j) (ej : j ∈ joint p p' T) :
      (q:ℤ) ∣ area (w i) (w j) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,area,Int.cast_sub,Int.cast_mul,
      Int.cast_mul,(hw i ei).2.1,(hw i ei).2.2,(hw j ej).2.1,(hw j ej).2.2]
    ring
  obtain ⟨i,ei,j,ej,hn,_,hb,hs⟩ :=
    parallel_count hq (by omega) hi (fun i e => (hw i e).1) hd
  have he : height (w i - w j) ≤ 4*T/L :=
    (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr
      (length_bound hq hb (hc.trans hs) hl)
  obtain ⟨ha,hb'⟩ := height_le.mp he
  refine ⟨i-j,sub_ne_zero.mpr hn,⟨_,ha,?_⟩,⟨_,hb',?_⟩⟩
  · rw [Prod.fst_sub,Int.cast_sub,(hw i ei).2.1,(hw j ej).2.1,mul_sub]
  · rw [Prod.snd_sub,Int.cast_sub,(hw i ei).2.2,(hw j ej).2.2,mul_sub]

end DyadicPack
