/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackLine

/-! # Counting numerators with a short congruence

Normalize the fixed numerator to one. For a given positive x, write
u x = y + k q. Record k modulo x and the quotient of y+H by x. Together
these recover u modulo q without any coprimality assumption on x.
-/

namespace DyadicPack

open Finset

variable {q H x : ℕ}

private theorem recover {a b y z k l : ℤ} (hx : 0 < x)
    (hu : a*x-y = q*k) (hv : b*x-z = q*l)
    (h₁ : bin x 0 H y = bin x 0 H z)
    (h₂ : (k : ZMod x) = l) : (a : ZMod q) = b := by
  have hkl : (x:ℤ) ∣ k-l :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ x).mp
      (by rw [Int.cast_sub,h₂,sub_self])
  obtain ⟨d,hd⟩ := hkl
  have hz : y-z = (x:ℤ) * (a-b-q*d) := by
    linarith [congrArg (fun z : ℤ => (q:ℤ)*z) hd]
  have hyz : y = z := by
    apply bin_injective (q := x) (h := 0) _ h₁
    rw [pow_zero,one_mul,hz]
    exact dvd_mul_right _ _
  have hh : a-b = q*d := by
    have he : a-b-q*d = 0 :=
      (mul_eq_zero.mp (hz.symm.trans (sub_eq_zero.mpr hyz))).resolve_left (by positivity)
    exact sub_eq_zero.mp he
  apply sub_eq_zero.mp
  rw [← Int.cast_sub]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr ⟨d,hh⟩

variable [NeZero q]

private theorem lift_small (u : ZMod q) (h : Near u H (x : ZMod q)) :
    ∃ y k : ℤ, |y| ≤ H ∧ (u.val:ℤ)*x-y = q*k := by
  obtain ⟨y,hy,he⟩ := h
  have hd : (q:ℤ) ∣ (u.val:ℤ)*x-y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [he]
  obtain ⟨k,hk⟩ := hd
  exact ⟨y,k,hy,hk⟩

theorem coefficient_count (hx : 0 < x) (hl : x ≤ H)
    (P : Finset (ZMod q)) (hp : ∀ u ∈ P, Near u H (x : ZMod q)) :
    #P ≤ 3*H := by
  have : NeZero x := ⟨hx.ne'⟩
  choose y k hy he using (fun u : P => lift_small u.val (hp _ u.property))
  let I := Icc (0:ℤ) ((2*H/x : ℕ):ℤ)
  let f (u : P) : I × ZMod x :=
    (⟨bin x 0 H (y u),by simpa [I] using bin_bounds (hy u) hx 0⟩,k u)
  have hf : Function.Injective f := by
    intro u v huv
    have hh := recover hx (he u) (he v)
      (congrArg (fun t : I × ZMod x => t.1.val) huv) (congrArg Prod.snd huv)
    apply Subtype.ext
    simpa using hh
  have hc : #I = 2*H/x+1 := by
    have ha (n : ℕ) : #(Icc (0:ℤ) (n:ℤ)) = n+1 := by rw [Int.card_Icc]; omega
    exact ha _
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_coe,hc,ZMod.card,add_mul,
    one_mul] at hcard
  have hg := Nat.div_mul_le_self (2*H) x
  omega

/-- A nonzero residue has small multiples under both numerators. -/
def Short (p p' : ZMod q) (H : ℕ) : Prop :=
  ∃ z : ZMod q, z ≠ 0 ∧ Near p H z ∧ Near p' H z

omit [NeZero q] in
private theorem normalize {p' : ZMod q} (p : (ZMod q)ˣ)
    (hs : Short p p' H) :
    ∃ x ∈ Icc 1 H, Near (p' * (↑(p⁻¹) : ZMod q)) H (x : ZMod q) := by
  obtain ⟨z,hz,⟨a,ha,hp⟩,b,hb,hp'⟩ := hs
  have hn : a ≠ 0 := by
    intro h
    apply hz
    apply p.isUnit.mul_right_inj.mp
    rw [← hp,h,Int.cast_zero,mul_zero]
  have he : (p' * (↑(p⁻¹) : ZMod q)) * (a:ZMod q) = (b:ZMod q) := by
    rw [hp,hp',mul_assoc,← mul_assoc ((↑(p⁻¹) : ZMod q)),Units.inv_mul,one_mul]
  refine ⟨a.natAbs,mem_Icc.mpr ⟨by omega,?_⟩,?_⟩
  · exact Int.ofNat_le.mp ((Int.natCast_natAbs _).le.trans ha)
  rw [← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 a with h | h
  · exact ⟨b,hb,by rw [abs_of_nonneg h,he]⟩
  · exact ⟨-b,by simpa using hb,by rw [abs_of_nonpos h,Int.cast_neg,Int.cast_neg,mul_neg,he]⟩

private theorem normalized_count (P : Finset (ZMod q))
    (hp : ∀ u ∈ P, ∃ x ∈ Icc 1 H, Near u H (x : ZMod q)) : #P ≤ 3*H^2 := by
  classical
  choose! f hf he using hp
  have hh : #P ≤ (3*H) * #(Icc 1 H) := by
    apply card_le_mul_card_image_of_maps_to hf
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
    apply coefficient_count h₁ h₂
    intro a ha
    obtain ⟨hh,hx⟩ := mem_filter.mp ha
    rw [← hx]
    exact he a hh
  simpa [pow_two, mul_assoc] using hh

/-- At most 3H² exceptional numerators at one denominator. The other
numerators need not be units and the bound also holds when H ≥ q. -/
theorem numerator_count {p : ZMod q} (hp : IsUnit p) (P : Finset (ZMod q))
    (hs : ∀ p' ∈ P, Short p p' H) : #P ≤ 3*H^2 := by
  obtain ⟨u,rfl⟩ := hp
  let f (a : ZMod q) := a * (↑(u⁻¹) : ZMod q)
  have hi : Function.Injective f := fun _ _ e => (u⁻¹).isUnit.mul_left_inj.mp e
  rw [← card_image_of_injective P hi]
  apply normalized_count
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact normalize u (hs a ha)

end DyadicPack
