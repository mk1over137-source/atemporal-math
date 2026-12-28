module

public import FccInterfaces
import FccGrid

/-! P31. Translation to a fixed unit bond and exact summation over each shell. -/

public section

open Finset

noncomputable section

namespace Fcc

/-- Independent coordinate sign changes in physical space. -/
private def idealFlip (s : Fin 3 → ℤ) : OrthogonalMap :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if s i < 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private theorem idealFlip_apply (s z : Fin 3 → ℤ) :
    idealFlip s (meshPoint z) = meshPoint (fun i => if s i < 0 then -z i else z i) := by
  rw [meshPoint, meshPoint, map_smul]
  congr 1
  apply PiLp.ext
  intro i
  change (if s i < 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
    (z i : ℝ) = ((if s i < 0 then -z i else z i : ℤ) : ℝ)
  split
  · rw [Int.cast_neg]
    rfl
  · rfl

private theorem idealFlip_lattice (s : Fin 3 → ℤ) : idealFlip s '' lattice = lattice := by
  let f := fun (z : Fin 3 → ℤ) i => if s i < 0 then -z i else z i
  have even (z : Fin 3 → ℤ) (i : Fin 3) : Even (f z i) ↔ Even (z i) := by
    unfold f
    split <;> simp
  have hc (z : Fin 3 → ℤ) : Even (∑ i, f z i) ↔ Even (∑ i, z i) := by
    simp only [Fin.sum_univ_three, Int.even_add, even]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨f z, (hc z).mpr hz, idealFlip_apply s z⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨meshPoint (f z), (mesh_lattice_iff _).mpr ((hc z).mpr hz), ?_⟩
    rw [idealFlip_apply, ← meshPoint]
    congr 1
    funext i
    unfold f
    split <;> simp

private theorem idealPerm_apply (π : Equiv.Perm (Fin 3)) (z : Fin 3 → ℤ) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π (meshPoint z) = meshPoint (z ∘ π.symm) := by
  rw [meshPoint, meshPoint, map_smul]
  rfl

/-- Permuting the coordinates respects the parity condition. -/
private theorem idealPerm_lattice (π : Equiv.Perm (Fin 3)) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π '' lattice = lattice := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z ∘ π.symm, (Equiv.sum_comp π.symm z).symm ▸ hz, idealPerm_apply π z⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨meshPoint (z ∘ π), (mesh_lattice_iff _).mpr ((Equiv.sum_comp π z).symm ▸ hz), ?_⟩
    rw [idealPerm_apply, ← meshPoint]
    simp [Function.comp_def]

private theorem idealSmallInt {x : ℤ} (h : x ^ 2 ≤ 2) :
    (if x < 0 then -x else x) = x ^ 2 ∧ x ^ 2 ≤ 1 := by
  have hx := abs_lt_of_sq_lt_sq (show x ^ 2 < 2 ^ 2 by linarith) (by decide)
  obtain ⟨hl, hu⟩ := abs_lt.mp hx
  interval_cases x <;> decide

/-- A unit vector has coordinates of absolute values 1, 1, 0 in some order. -/
private theorem idealPerm_exists (z : Fin 3 → ℤ)
    (hz : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 2) :
    ∃ π : Equiv.Perm (Fin 3),
      (fun i => if z i < 0 then -z i else z i) ∘ π.symm = ![1, 1, 0] := by
  have h0 := sq_nonneg (z 0)
  have h1 := sq_nonneg (z 1)
  have h2 := sq_nonneg (z 2)
  obtain ⟨e0, b0⟩ := idealSmallInt (x := z 0) (by linarith)
  obtain ⟨e1, b1⟩ := idealSmallInt (x := z 1) (by linarith)
  obtain ⟨e2, b2⟩ := idealSmallInt (x := z 2) (by linarith)
  rcases (show z 0 ^ 2 = 0 ∨ z 1 ^ 2 = 0 ∨ z 2 ^ 2 = 0 by omega) with h | h | h
  · use Equiv.swap 0 2
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def, e0, e1, e2] <;> omega
  · use Equiv.swap 1 2
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def, e0, e1, e2] <;> omega
  · use Equiv.refl _
    funext i
    fin_cases i <;> simp [e0, e1, e2] <;> omega

private theorem idealNormalize {x : Point} (hx : x ∈ lattice) (hu : ‖x‖ = 1) :
    ∃ R : OrthogonalMap, R '' lattice = lattice ∧ R x = meshPoint ![1, 1, 0] := by
  obtain ⟨z, _, rfl⟩ := hx
  have hz := twice_norm_sq_grid z
  rw [hu, one_pow, mul_one] at hz
  obtain ⟨π, hπ⟩ := idealPerm_exists z (by exact_mod_cast hz.symm)
  refine ⟨(idealFlip z).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π), ?_, ?_⟩
  · change (fun v => LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π (idealFlip z v)) ''
      lattice = lattice
    rw [← Set.image_image, idealFlip_lattice, idealPerm_lattice]
  · rw [LinearIsometryEquiv.trans_apply, ← meshPoint, idealFlip_apply, idealPerm_apply, hπ]

/-- Orthogonal lattice symmetries act transitively on the unit shell. -/
theorem idealTransitive {x y : Point} (hx : x ∈ lattice) (hxu : ‖x‖ = 1)
    (hy : y ∈ lattice) (hyu : ‖y‖ = 1) :
    ∃ R : OrthogonalMap, R '' lattice = lattice ∧ R x = y := by
  obtain ⟨A, hA, ha⟩ := idealNormalize hx hxu
  obtain ⟨B, hB, hb⟩ := idealNormalize hy hyu
  refine ⟨A.trans B.symm, ?_, ?_⟩
  · change (fun z => B.symm (A z)) '' lattice = lattice
    rw [← Set.image_image, hA]
    calc
      _ = B.symm '' (B '' lattice) := by rw [hB]
      _ = lattice := by simp [Set.image_image]
  · rw [LinearIsometryEquiv.trans_apply, ha, ← hb, B.symm_apply_apply]

/-- Count a coefficient in each of the two oriented directions of its edge. -/
private def idealWeight (w : Point) (p : ℝ) : Edge → ℝ :=
  Sym2.lift ⟨fun i j =>
    (if j - i = w then p else 0) + (if i - j = w then p else 0), fun _ _ => add_comm _ _⟩

private theorem idealOrdered {a i : Point} (hai : a - i ∈ lattice)
    (b j : Point) (p : ℝ) :
    HasSum (fun z : lattice => if z.val + i = a ∧ z.val + j = b then p else 0)
      (if j - i = b - a then p else 0) := by
  let z₀ : lattice := ⟨a - i, hai⟩
  apply (hasSum_ite_eq z₀ _).congr_fun
  intro z
  have he : z.val + i = a ↔ z = z₀ := by
    rw [← eq_sub_iff_add_eq, Subtype.ext_iff]
  by_cases hz : z = z₀
  · subst z
    have h : z₀.val + j = b ↔ j - i = b - a := by
      change a - i + j = b ↔ _
      rw [show a - i + j = j - i + a by abel, eq_sub_iff_add_eq]
    simp [he, h]
  · simp [he, hz]

/-- The two orders of a translated pair are disjoint for a unit source edge. -/
private theorem idealTranslate {a b : Point} (ha : a ∈ lattice)
    {e : Edge} (he : unitBond e) (p : ℝ) :
    HasSum (fun z : lattice => if Sym2.map (fun x => z.val + x) e = s(a, b) then p else 0)
      (idealWeight (b - a) p e) := by
  obtain ⟨i, hi, j, hj, hn, rfl⟩ := he
  have hne : i ≠ j := by rintro rfl; simp at hn
  refine ((idealOrdered (sub_mem_lattice ha hi) b j p).add
    (idealOrdered (sub_mem_lattice ha hj) b i p)).congr_fun ?_
  intro z
  simp only [Sym2.map_mk, Sym2.eq_iff]
  have h : z.val + i ≠ z.val + j := (add_right_injective z.val).ne hne
  split_ifs <;> grind

private theorem idealWeight_invariant (R : OrthogonalMap) (w : Point) (p : ℝ) (e : Edge) :
    idealWeight (R w) p (Sym2.map R e) = idealWeight w p e := by
  induction e using Sym2.inductionOn
  simp only [idealWeight, Sym2.map_mk, Sym2.lift_mk, ← map_sub, R.injective.eq_iff]

private theorem idealWeight_zero (w : Point) (e : Edge) : idealWeight w 0 e = 0 := by
  induction e using Sym2.inductionOn
  simp [idealWeight]

/-- The sum over all twelve unit vectors counts an unoriented edge twice. -/
private theorem idealWeight_total {e : Edge} (he : unitBond e) (p : ℝ) :
    ∑ w ∈ (shell_finite 1).toFinset, idealWeight w p e = p + p := by
  obtain ⟨i, hi, j, hj, hn, rfl⟩ := he
  have hji : j - i ∈ (shell_finite 1).toFinset :=
    (shell_finite 1).mem_toFinset.mpr ⟨sub_mem_lattice hj hi, hn⟩
  have hij : i - j ∈ (shell_finite 1).toFinset :=
    (shell_finite 1).mem_toFinset.mpr ⟨sub_mem_lattice hi hj, by rwa [norm_sub_rev]⟩
  simp only [idealWeight, Sym2.lift_mk, sum_add_distrib, sum_ite_eq, hji, hij, ↓reduceIte]

/-- Compare two finite sums on different edge supports. Covariance of the
coefficients gives a bijection of nonzero terms even with redundant zeros. -/
theorem idealSupported {s t : Finset Edge} {f g : Edge → ℝ}
    (R : OrthogonalMap) (hf : ∀ e ∉ s, f e = 0) (hg : ∀ e ∉ t, g e = 0)
    (hm : ∀ e, g (Sym2.map R e) = f e) : ∑ e ∈ s, f e = ∑ e ∈ t, g e := by
  refine sum_bij_ne_zero (fun e _ _ => Sym2.map R e) ?_ ?_ ?_ ?_
  · intro e _ he
    exact by_contra fun hn => he ((hm e).symm.trans (hg _ hn))
  · intro e _ _ e' _ _ h
    exact Sym2.map.injective R.injective h
  · intro e _ he
    have hid : Sym2.map R (Sym2.map R.symm e) = e := by
      induction e using Sym2.inductionOn
      simp
    have hn : f (Sym2.map R.symm e) ≠ 0 := by rwa [← hm, hid]
    exact ⟨_, by_contra fun h => hn (hf _ h), hn, hid⟩
  · exact fun e _ _ => (hm e).symm

/-- Shell total on an oriented direction. The expression is even in w. -/
private def idealMass (S : Finset Point) (E : Point → Finset Edge)
    (c : Point → Edge → ℝ) (w : Point) : ℝ :=
  ∑ v ∈ S, ∑ e ∈ E v, idealWeight w (c v e) e

private theorem idealInvariant {S : Finset Point} {E : Point → Finset Edge}
    {c : Point → Edge → ℝ} (R : OrthogonalMap)
    (hS : ∀ v ∈ S, R v ∈ S)
    (hz : ∀ v ∈ S, ∀ e ∉ E v, c v e = 0)
    (hc : ∀ v ∈ S, ∀ e : Edge, c (R v) (Sym2.map R e) = c v e) (w : Point) :
    idealMass S E c w = idealMass S E c (R w) := by
  have hi : S.image R = S := eq_of_subset_of_card_le (image_subset_iff.mpr hS)
    (card_image_of_injective S R.injective).ge
  unfold idealMass
  refine sum_bij (fun v _ => R v) hS (fun _ _ _ _ h => R.injective h) ?_ ?_
  · intro v hv
    rw [← hi] at hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    exact ⟨u, hu, rfl⟩
  · intro v hv
    apply idealSupported R
    · intro e he
      rw [hz v hv e he, idealWeight_zero]
    · intro e he
      rw [hz (R v) (hS v hv) e he, idealWeight_zero]
    · intro e
      rw [hc v hv e, idealWeight_invariant]

/-- Summing over all directions and then over v uses the signed dilation
identity, so the result does not depend on any bound on absolute mass. -/
private theorem idealTotal {S : Finset Point} {E : Point → Finset Edge}
    {c : Point → Edge → ℝ} {r : ℝ} (hE : ∀ v ∈ S, ∀ e ∈ E v, unitBond e)
    (hc : ∀ v ∈ S, ∑ e ∈ E v, c v e = r) :
    ∑ w ∈ (shell_finite 1).toFinset, idealMass S E c w = (S.card : ℝ) * (r + r) := by
  unfold idealMass
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro v hv
  rw [sum_comm]
  calc
    _ = ∑ e ∈ E v, (c v e + c v e) :=
      sum_congr rfl (fun e he => idealWeight_total (hE v hv e he) _)
    _ = r + r := by rw [sum_add_distrib, hc v hv]

/-- Each translated template contributes one or zero terms to a fixed bond.
There are only finitely many vectors and finitely many template edges per vector. -/
private theorem idealEmitted {a b : Point} (ha : a ∈ lattice)
    {S : Finset Point} {E : Point → Finset Edge} (c : Point → Edge → ℝ)
    (hE : ∀ v ∈ S, ∀ e ∈ E v, unitBond e) :
    HasSum (fun z : lattice => ∑ v ∈ S, emitted E c (fun x => z.val + x) v s(a, b))
      (idealMass S E c (b - a)) := by
  unfold idealMass emitted
  exact hasSum_sum (fun v hv =>
    hasSum_sum (fun e he => idealTranslate ha (hE v hv e he) (c v e)))

/-- P31. The translated coefficient on every unoriented unit bond is one sixth
of the signed total for the shell, including when the shell is empty. -/
theorem idealProof : idealClaim := by
  rintro C E c hf r S hr hS _ ⟨a, ha, b, hb, hn, rfl⟩
  have hs (v : Point) : v ∈ S ↔ v ∈ lattice ∧ ‖v‖ = r := by
    change v ∈ (S : Set Point) ↔ _
    rw [hS]
    rfl
  have hl (v : Point) (hv : v ∈ S) := hf v ((hs v).mp hv).1
    (hr.trans_eq ((hs v).mp hv).2.symm)
  have hE (v : Point) (hv : v ∈ S) (e : Edge) (he : e ∈ E v) : unitBond e :=
    ((hl v hv).1 e he).1
  have hc (v : Point) (hv : v ∈ S) : ∑ e ∈ E v, c v e = r :=
    (hl v hv).2.2.2.2.1.trans ((hs v).mp hv).2
  have hd (w : Point) (hw : w ∈ (shell_finite 1).toFinset) :
      idealMass S E c w = idealMass S E c (b - a) := by
    obtain ⟨hwL, hw1⟩ := (shell_finite 1).mem_toFinset.mp hw
    obtain ⟨R, hR, hRw⟩ := idealTransitive hwL hw1 (sub_mem_lattice hb ha) hn
    have hRS (v : Point) (hv : v ∈ S) : R v ∈ S := by
      obtain ⟨hvL, hvn⟩ := (hs v).mp hv
      exact (hs _).mpr ⟨hR ▸ Set.mem_image_of_mem R hvL, (R.norm_map v).trans hvn⟩
    rw [← hRw]
    exact idealInvariant R hRS (fun v hv => (hl v hv).2.1)
      (fun v hv => (hl v hv).2.2.2.2.2 R hR) w
  have hcard : (shell_finite 1).toFinset.card = 12 := by
    rw [← Set.ncard_eq_toFinset_card _ (shell_finite 1)]
    exact shellCount.2.2.1
  have ht := idealTotal hE hc
  rw [sum_congr rfl hd, sum_const, hcard, nsmul_eq_mul] at ht
  have h : idealMass S E c (b - a) = (S.card : ℝ) * r / 6 := by
    norm_num at ht
    linarith only [ht]
  rw [← h]
  exact idealEmitted ha c hE

end Fcc
