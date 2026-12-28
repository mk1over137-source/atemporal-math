-- Documented the definitions for this port.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Adapted 27 December 2026 from @bigdog69-lab's proof sources.
-- Port of deprecated names. Same data and conclusions.
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

-- Credit: @bigdog69-lab
/-! A box is a list of one-byte interval identifiers packed in a natural number.
The only mutation needed in the verifier is replacing one identifier. -/
namespace RingsCheck

/-- Read the specified byte. -/
def byteAt (w i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight w (Nat.mul 8 i)) 255

/-- Replace one packed radial interval identifier. -/
def replaceAt (w i y : ℕ) : ℕ :=
  let s := Nat.mul 8 i
  Nat.add (Nat.sub w (Nat.shiftLeft (byteAt w i) s)) (Nat.shiftLeft y s)

theorem byteAt_eq (w i : ℕ) : byteAt w i = w / 256^i % 256 := by
  change ((w >>> (8*i)) &&& (2^8-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem replaceAt_eq (w i y : ℕ) :
    replaceAt w i y = w % (256^i) + (y + (w / 256^i / 256)*256) * 256^i := by
  change w - (byteAt w i <<< (8*i)) + (y <<< (8*i)) = _
  rw [byteAt_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_mul]
  change w - (w / 256^i % 256)*256^i + y*256^i = _
  have hw : w = w % 256^i + ((w / 256^i % 256) + (w / 256^i / 256)*256)*256^i := by
    rw [Nat.mod_add_div',Nat.mod_add_div']
  have he : w - (w / 256^i % 256)*256^i =
      w % 256^i + (w / 256^i / 256)*256 * 256^i := by
    rw [add_mul] at hw
    omega
  rw [he]
  ring

theorem replace_div (w i y : ℕ) :
    replaceAt w i y / 256^i = y + (w / 256^i / 256)*256 := by
  have h : 0 < 256^i := by positivity
  rw [replaceAt_eq,Nat.add_mul_div_right _ _ h,Nat.div_eq_of_lt (Nat.mod_lt _ h),zero_add]

theorem value_eq (w i y : ℕ) (hy : y < 256) :
    byteAt (replaceAt w i y) i = y := by
  rw [byteAt_eq,replace_div,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hy]

theorem value_ne (w i y j : ℕ) (hy : y < 256) (hne : j ≠ i) :
    byteAt (replaceAt w i y) j = byteAt w j := by
  rw [byteAt_eq,byteAt_eq]
  rcases lt_or_gt_of_ne hne with h|h
  · have hm : replaceAt w i y % 256^i = w % 256^i := by
      rw [replaceAt_eq,Nat.add_mul_mod_self_right,Nat.mod_mod]
    have hd : 256^j * 256 ∣ 256^i := by
      rw [← pow_succ]
      exact Nat.pow_dvd_pow _ h
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self w,
        ← Nat.mod_mod_of_dvd _ hd,hm,Nat.mod_mod_of_dvd _ hd]
  · have hm : replaceAt w i y / 256^(i+1) = w / 256^(i+1) := by
      rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul w,replace_div,
        Nat.add_mul_div_right _ _ (by decide : 0 < 256)]
      rw [Nat.div_eq_of_lt hy,zero_add]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
    rw [hk,pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul w,hm]

end RingsCheck
