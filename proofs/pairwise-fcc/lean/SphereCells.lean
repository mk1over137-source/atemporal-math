-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Modified for the Lean 4.37.1 port on 27 December 2026.
-- Extracted shared definitions and lemmas from Counting.lean and Covering.lean
-- at revision 14d5320024ad869589bf68b3d46ccf25826f0949. Split the two proofs.
-- Credit: @bigdog69-lab. Parent geometry and implication by @drdedge in PR 355617.
import GeometricReduction

/-!
# From spherical codes to directed integer gaps

Shared part of the H1 and H2 reductions. See Counting and Covering for
the scoring rules and finite exclusions required in each application.
-/

namespace PairCaps.Grid
open scoped RealInnerProductSpace

/-- Separation polynomial in stereographic radii p and q at scale s, with angular cosine c. -/
def sep (s p q c : ℝ) : Prop :=
  0 ≤ 3*s^2*(p^2+q^2)-s^4-p^2*q^2-8*s^2*p*q*c

theorem sep_swap {s p q c : ℝ} (h : sep s p q c) : sep s q p c := by
  unfold sep at *
  convert h using 1
  ring

/-- Test a quadratic at the two ends of a nonnegative interval. For a concave
quadratic the nonnegative intercept suffices for the left endpoint. -/
theorem endpoint {a b c l x r : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x) (hxr : x ≤ r)
    (hac : 0 ≤ a ∨ 0 ≤ c) (hx : 0 ≤ a*x^2 + b*x + c) :
    0 ≤ a*l^2 + b*l + c ∨ 0 ≤ a*r^2 + b*r + c := by
  rcases hlx.eq_or_lt with h|h
  · left
    rwa [h]
  rcases hxr.eq_or_lt with h'|h'
  · right
    rwa [← h']
  by_cases ha : 0 ≤ a
  · by_contra! hf
    have h1 := mul_neg_of_pos_of_neg (sub_pos.mpr h') hf.1
    have h2 := mul_neg_of_pos_of_neg (sub_pos.mpr h) hf.2
    have h3 := mul_nonneg (sub_nonneg.mpr (hlx.trans hxr)) hx
    have h4 := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hlx))
      (mul_nonneg (sub_nonneg.mpr hxr) (sub_nonneg.mpr (hlx.trans hxr)))
    linarith only [h1,h2,h3,h4]
  · have hc := hac.resolve_left ha
    left
    have hp := lt_of_le_of_lt hl h
    apply nonneg_of_mul_nonneg_right _ hp
    have h1 := mul_nonneg hl hx
    have h2 := mul_nonneg (sub_nonneg.mpr hlx)
      (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
        (not_le.mp ha).le (mul_nonneg hp.le hl)).trans hc))
    linarith only [h1,h2]

theorem radial {s p q c a b : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) (hpb : p ≤ b)
    (h : sep s p q c) : sep s a q c ∨ sep s b q c := by
  let A := 3*s^2-q^2
  let B := -8*s^2*q*c
  let C := s^2*(3*q^2-s^2)
  have hs (x : ℝ) : sep s x q c ↔ 0 ≤ A*x^2+B*x+C := by
    unfold sep A B C
    rw [show 3*s^2*(x^2+q^2)-s^4-x^2*q^2-8*s^2*x*q*c =
      (3*s^2-q^2)*x^2+(-8*s^2*q*c)*x+s^2*(3*q^2-s^2) by ring]
  have hAC : 0 ≤ A ∨ 0 ≤ C := by
    by_cases e : 0 ≤ A
    · exact Or.inl e
    right
    unfold C
    unfold A at e
    apply mul_nonneg (sq_nonneg _)
    linarith only [e,sq_nonneg s]
  rw [hs a,hs b]
  exact endpoint ha hap hpb hAC ((hs p).mp h)

/-- Separation anywhere in the rectangle implies separation at some corner. -/
theorem corners {s p q c a b d e : ℝ}
    (ha : 0 ≤ a) (hap : a ≤ p) (hpb : p ≤ b)
    (hd : 0 ≤ d) (hdq : d ≤ q) (hqe : q ≤ e)
    (h : sep s p q c) :
    (sep s a d c ∨ sep s a e c) ∨ (sep s b d c ∨ sep s b e c) := by
  exact (radial ha hap hpb h).imp
    (fun u => (radial hd hdq hqe (sep_swap u)).imp sep_swap sep_swap)
    (fun u => (radial hd hdq hqe (sep_swap u)).imp sep_swap sep_swap)

/-- The ambient Euclidean three-space of the spherical code. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- An orthonormal basis of the ambient space, indexed starting at zero. -/
abbrev Frame := OrthonormalBasis (Fin 3) ℝ Space

/-- Extend the prescribed unit vector to an orthonormal basis with that first entry. -/
theorem axis (w : Space) (hw : ‖w‖ = 1) : ∃ b : Frame, b 0 = w := by
  let a : Fin 3 → Space := fun _ => w
  let s : Set (Fin 3) := {0}
  have hs : Orthonormal ℝ (s.domRestrict a) :=
    orthonormal_subsingleton_iff.mpr (fun _ => hw)
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) hs
  exact ⟨b,hb 0 (by simp [s])⟩

theorem coords (b : Frame) (x y : Space) :
    ⟪x,y⟫ = ⟪x,b 0⟫*⟪y,b 0⟫ + ⟪x,b 1⟫*⟪y,b 1⟫ + ⟪x,b 2⟫*⟪y,b 2⟫ := by
  have h := b.sum_inner_mul_inner x y
  rw [Fin.sum_univ_three, real_inner_comm y (b 0), real_inner_comm y (b 1),
    real_inner_comm y (b 2)] at h
  exact h.symm

/-- Stereographic coordinates away from the excluded pole, allowing radius zero. -/
theorem chart (b : Frame) {x : Space} (hx : ⟪x,x⟫ = 1) (h : -1 < ⟪x,b 0⟫)
    {s : ℝ} (hs : 0 < s) :
    ∃ p t : ℝ, 0 ≤ p ∧ -Real.pi < t ∧ t ≤ Real.pi ∧
      (s^2+p^2)*⟪x,b 0⟫ = s^2-p^2 ∧
      (s^2+p^2)*⟪x,b 1⟫ = 2*s*p*Real.cos t ∧
      (s^2+p^2)*⟪x,b 2⟫ = 2*s*p*Real.sin t := by
  let z : ℂ := ⟨⟪x,b 1⟫, ⟪x,b 2⟫⟩
  let a := ⟪x,b 0⟫
  have hh : a^2 + ‖z‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change ⟪x,b 0⟫^2+(⟪x,b 1⟫*⟪x,b 1⟫+⟪x,b 2⟫*⟪x,b 2⟫) = 1
    linarith only [coords b x x,hx]
  have ha : 0 < 1+a := by unfold a; linarith only [h]
  let p := s*‖z‖/(1+a)
  have hp : 0 ≤ p := div_nonneg (mul_nonneg hs.le (norm_nonneg _)) ha.le
  have e : (s^2+p^2)*(1+a) = 2*s^2 := by
    unfold p
    field_simp
    linear_combination hh
  have m : (s^2+p^2)*‖z‖ = 2*s*p := by
    unfold p
    field_simp
    linear_combination ‖z‖ * hh
  refine ⟨p,z.arg,hp,Complex.neg_pi_lt_arg _,Complex.arg_le_pi _,?_,?_,?_⟩
  · change (s^2+p^2)*a = s^2-p^2
    linarith only [e]
  · change (s^2+p^2)*z.re = 2*s*p*Real.cos z.arg
    rw [← Complex.norm_mul_cos_arg z,← mul_assoc,m]
  · change (s^2+p^2)*z.im = 2*s*p*Real.sin z.arg
    rw [← Complex.norm_mul_sin_arg z,← mul_assoc,m]

/-- Translate the pairwise inner product bound into the separation polynomial. -/
theorem separation (b : Frame) {x y : Space} {s p q t u : ℝ}
    (h : 2*⟪x,y⟫ ≤ 1)
    (a : (s^2+p^2)*⟪x,b 0⟫ = s^2-p^2)
    (c : (s^2+p^2)*⟪x,b 1⟫ = 2*s*p*Real.cos t)
    (d : (s^2+p^2)*⟪x,b 2⟫ = 2*s*p*Real.sin t)
    (a' : (s^2+q^2)*⟪y,b 0⟫ = s^2-q^2)
    (c' : (s^2+q^2)*⟪y,b 1⟫ = 2*s*q*Real.cos u)
    (d' : (s^2+q^2)*⟪y,b 2⟫ = 2*s*q*Real.sin u) :
    sep s p q (Real.cos (t-u)) := by
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (s^2+p^2)*(s^2+q^2) by positivity)
  rw [coords b x y] at hh
  have t0 := congrArg₂ (fun (i j : ℝ) => i*j) a a'
  have t1 := congrArg₂ (fun (i j : ℝ) => i*j) c c'
  have t2 := congrArg₂ (fun (i j : ℝ) => i*j) d d'
  unfold sep
  rw [Real.cos_sub]
  linarith only [hh,t0,t1,t2]

theorem radial_bound {x p a : ℝ} (h : -a ≤ x)
    (hp : (1024^2+p^2)*x = 1024^2-p^2) :
    (1-a)*p^2 ≤ (1+a)*1024^2 := by
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 1024^2+p^2 by positivity)
  linarith only [hm,hp]

/-- Use a single axis and scale 1024 for every point of the spherical code. -/
theorem toChart {n : ℕ} (w : Space) (hw : ‖w‖ = 1) (u : Fin n → Space)
    (hu : ∀ i, ⟪u i,u i⟫ = 1)
    (ht : ∀ i, -1 < ⟪u i,w⟫)
    (hc : ∀ i j, i ≠ j → 2*⟪u i,u j⟫ ≤ 1) :
    ∃ p t : Fin n → ℝ,
      (∀ i, 0 ≤ p i ∧ -Real.pi < t i ∧ t i ≤ Real.pi ∧
        (1024^2+(p i)^2)*⟪u i,w⟫ = 1024^2-(p i)^2) ∧
      (∀ i j, i ≠ j → sep 1024 (p i) (p j) (Real.cos (t i-t j))) := by
  obtain ⟨b,hb⟩ := axis w hw
  have h (i) : -1 < ⟪u i,b 0⟫ := hb.symm ▸ ht i
  choose p t hp hd he h0 h1 h2 using
    fun i => chart b (hu i) (h i) (show (0:ℝ) < 1024 by norm_num)
  refine ⟨p,t,fun i => ⟨hp i,hd i,he i,?_⟩,?_⟩
  · rw [← hb]
    exact h0 i
  intro i j ij
  exact separation b (hc i j ij) (h0 i) (h1 i) (h2 i) (h0 j) (h1 j) (h2 j)

theorem norm_from_one {w : Space} (h : ⟪w,w⟫ = 1) : ‖w‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg w]

/-- One fixed-point angle doubling. Natural subtraction clips negative values to zero. -/
def step (w : ℕ) : ℕ := (2*w - 281474976710656)^2 / 281474976710656

/-- Rounded lower bound for the scaled squared half-angle cosine at k ticks divided by 1024. -/
def start (k : ℕ) : ℕ := 281474976710656 - (986961*k^2 / 6400000 + 1)

/-- After ten doublings, reserve an error allowance for the rounding of the two angles. -/
def bound (k : ℕ) : ℕ := step^[10] (start k) - 8589934592

/-- Angular width of one tick in radians. -/
noncomputable def tick : ℝ := 2 * Real.pi / 131072

theorem tick_pos : 0 < tick := by unfold tick; positivity

theorem step_correct {z : ℝ} {w : ℕ}
    (h : 2*(w:ℝ) ≤ 281474976710656*(1+Real.cos z)) :
    2*(step w : ℝ) ≤ 281474976710656*(1+Real.cos (2*z)) := by
  by_cases hw : 281474976710656 ≤ 2*w
  · have h0 : (0:ℝ) ≤ 2*(w:ℝ)-281474976710656 := by
      apply sub_nonneg.mpr
      exact_mod_cast hw
    have h1 : 2*(w:ℝ)-281474976710656 ≤ 281474976710656 * Real.cos z := by
      linarith only [h]
    have h2 := pow_le_pow_left₀ h0 h1 2
    have h3 := Nat.cast_div_le (α := ℝ) (m := (2*w-281474976710656)^2)
      (n := 281474976710656)
    unfold step
    apply le_trans (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 2))
    rw [Nat.cast_pow, Nat.cast_sub hw, Real.cos_two_mul]
    push_cast
    linarith only [h2]
  · have hz : step w = 0 := by
      simp [step,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hw)]
    rw [hz,Nat.cast_zero,mul_zero]
    exact mul_nonneg (by norm_num) (by linarith only [Real.neg_one_le_cos (2*z)])

theorem iterate_correct (i : ℕ) {z : ℝ} {w : ℕ}
    (h : 2*(w:ℝ) ≤ 281474976710656*(1+Real.cos z)) :
    2*((step^[i] w : ℕ) : ℝ) ≤ 281474976710656*(1+Real.cos (2^i*z)) := by
  induction i with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact step_correct ih

theorem start_correct (k : ℕ) :
    2*(start k : ℝ) ≤ 281474976710656*(1+Real.cos (k*tick/1024)) := by
  by_cases hw : 986961*k^2 / 6400000 + 1 ≤ 281474976710656
  · have hdiv : (986961:ℝ)*k^2 < 6400000*((↑(986961*k^2 / 6400000 : ℕ):ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ (986961*k^2) (by decide : 0<6400000)
    have hpi : Real.pi^2 ≤ 986961/100000 := by
      nlinarith only [Real.pi_lt_d6,Real.pi_pos]
    have hmul := mul_le_mul_of_nonneg_left hpi (sq_nonneg (k:ℝ))
    have hcos := Real.one_sub_sq_div_two_le_cos (x := k*tick/1024)
    unfold start
    rw [Nat.cast_sub hw,Nat.cast_add,Nat.cast_one]
    norm_num only [Nat.cast_ofNat]
    unfold tick at *
    linarith only [hcos,hmul,hdiv]
  · unfold start
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hw),Nat.cast_zero,mul_zero]
    exact mul_nonneg (by norm_num) (by linarith only [Real.neg_one_le_cos (k*tick/1024)])

theorem bound_correct {k : ℕ} {t : ℝ}
    (h : Real.cos ((k:ℝ)*tick) - Real.cos t ≤ tick) :
    2*(bound k : ℝ) ≤ 281474976710656*(1+Real.cos t) := by
  have hc := iterate_correct 10 (start_correct k)
  rw [show (2:ℝ)^10 * (k*tick/1024) = k*tick by ring] at hc
  have ht : tick ≤ (8:ℝ)/131072 := by
    unfold tick
    linarith only [Real.pi_lt_four]
  unfold bound
  by_cases hw : 8589934592 ≤ step^[10] (start k)
  · rw [Nat.cast_sub hw]
    norm_num only [Nat.cast_ofNat]
    linarith only [hc,h,ht]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hw),Nat.cast_zero,mul_zero]
    exact mul_nonneg (by norm_num) (by linarith only [Real.neg_one_le_cos t])

/-- Longitude cell measured clockwise from π, with angles in (−π, π]. -/
noncomputable def cell (u : ℝ) : ℕ := ⌊(Real.pi-u)/tick⌋₊

/-- The shorter separation in ticks around a full turn of 131072 ticks. -/
def arc (a b : ℕ) : ℕ := min ((b-a)+(a-b)) (131072-((b-a)+(a-b)))

theorem cell_mem {u : ℝ} (hu : -Real.pi < u) (hv : u ≤ Real.pi) :
    cell u < 131072 ∧ cell u * tick ≤ Real.pi-u ∧ Real.pi-u < ((cell u:ℝ)+1)*tick := by
  have hn := div_nonneg (sub_nonneg.mpr hv) tick_pos.le
  refine ⟨(Nat.floor_lt hn).mpr ?_, (le_div_iff₀ tick_pos).mp (Nat.floor_le hn),
    (div_lt_iff₀ tick_pos).mp (Nat.lt_floor_add_one _)⟩
  rw [div_lt_iff₀ tick_pos,Nat.cast_ofNat]
  unfold tick
  linarith only [hu]

theorem arc_cos {a b : ℕ} (hab : a ≤ b) (hb : b < 131072) :
    Real.cos ((arc a b : ℝ)*tick) = Real.cos (((b:ℝ)-a)*tick) := by
  unfold arc
  rw [Nat.sub_eq_zero_of_le hab,Nat.add_zero]
  rcases le_total (b-a) (131072-(b-a)) with h|h
  · rw [min_eq_left h,Nat.cast_sub hab]
  rw [min_eq_right h,Nat.cast_sub ((Nat.sub_le b a).trans hb.le),Nat.cast_sub hab,
    Nat.cast_ofNat]
  rw [show (131072-((b:ℝ)-a))*tick = 2*Real.pi-((b:ℝ)-a)*tick by unfold tick; ring,
    Real.cos_two_pi_sub]

theorem arc_dist_ordered {t u : ℝ} (ht : -Real.pi < t ∧ t ≤ Real.pi)
    (hu : -Real.pi < u ∧ u ≤ Real.pi) (h : cell t ≤ cell u) :
    Real.cos ((arc (cell t) (cell u) : ℝ)*tick) - Real.cos (t-u) ≤ tick := by
  obtain ⟨_,ht1,ht2⟩ := cell_mem ht.1 ht.2
  obtain ⟨hb,hu1,hu2⟩ := cell_mem hu.1 hu.2
  rw [arc_cos h hb]
  apply (le_abs_self _).trans
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [abs_le]
  constructor <;> linarith only [ht1,ht2,hu1,hu2]

/-- The fixed-point bound remains valid for longitudes anywhere in the given cells. -/
theorem angle_correct {t u : ℝ} (ht : -Real.pi < t ∧ t ≤ Real.pi)
    (hu : -Real.pi < u ∧ u ≤ Real.pi) :
    2*(bound (arc (cell t) (cell u)) : ℝ) ≤ 281474976710656*(1+Real.cos (t-u)) := by
  apply bound_correct
  rcases le_total (cell t) (cell u) with h|h
  · exact arc_dist_ordered ht hu h
  rw [show arc (cell t) (cell u) = arc (cell u) (cell t) by unfold arc; rw [add_comm],
    ← Real.cos_neg (t-u),neg_sub]
  exact arc_dist_ordered hu ht h

/-- Integer corner inequality for radii x and y and a lower bound c on the angular factor. -/
def allowed (x y c : ℕ) : Prop :=
  281474976710656*(1024^4+x^2*y^2)+16*1024^2*x*y*c ≤
    281474976710656*(3*1024^2*(x^2+y^2)+8*1024^2*x*y)

/-- At least one corner of the two unit radial cells meets the integer inequality. -/
def boxes (x y a b : ℕ) : Prop :=
  let c := bound (arc a b)
  (allowed x y c ∨ allowed x (y+1) c) ∨ (allowed (x+1) y c ∨ allowed (x+1) (y+1) c)

theorem allowed_of_sep {x y w : ℕ} {c : ℝ}
    (h : 2*(w:ℝ) ≤ 281474976710656*(1+c)) (hxy : sep 1024 x y c) :
    allowed x y w := by
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ (x:ℝ)*y by positivity)
  unfold sep at hxy
  unfold allowed
  have hi : (281474976710656:ℝ)*(1024^4+(x:ℝ)^2*(y:ℝ)^2)+16*1024^2*x*y*w ≤
      281474976710656*(3*1024^2*((x:ℝ)^2+(y:ℝ)^2)+8*1024^2*x*y) := by
    linarith only [hmul,hxy]
  exact_mod_cast hi

theorem boxes_of_sep {t u p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : -Real.pi < t ∧ t ≤ Real.pi) (hu : -Real.pi < u ∧ u ≤ Real.pi)
    (hs : sep 1024 p q (Real.cos (t-u))) :
    boxes ⌊p⌋₊ ⌊q⌋₊ (cell t) (cell u) := by
  have hi (x : ℝ) : x ≤ ((⌊x⌋₊+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one x).le
  have h := corners (Nat.cast_nonneg _) (Nat.floor_le hp) (hi p)
    (Nat.cast_nonneg _) (Nat.floor_le hq) (hi q) hs
  have ha := angle_correct ht hu
  exact h.imp (Or.imp (allowed_of_sep ha) (allowed_of_sep ha))
    (Or.imp (allowed_of_sep ha) (allowed_of_sep ha))

/-- All radial and longitude cells are in range and every distinct pair passes its corner test. -/
def fits {n : ℕ} (maximum : ℕ) (x a : Fin n → ℕ) : Prop :=
  (∀ i, x i < maximum ∧ a i < 131072) ∧ (∀ i j, i ≠ j → boxes (x i) (x j) (a i) (a j))

theorem round_fits {n maximum : ℕ} (p t : Fin n → ℝ)
    (h : ∀ i, 0 ≤ p i ∧ p i < maximum ∧ -Real.pi < t i ∧ t i ≤ Real.pi)
    (s : ∀ i j, i ≠ j → sep 1024 (p i) (p j) (Real.cos (t i-t j))) :
    fits maximum (fun i => ⌊p i⌋₊) (fun i => cell (t i)) :=
  ⟨fun i => ⟨(Nat.floor_lt (h i).1).mpr (h i).2.1,
    (cell_mem (h i).2.2.1 (h i).2.2.2).1⟩,fun i j hij =>
    boxes_of_sep (h i).1 (h j).1 (h i).2.2 (h j).2.2 (s i j hij)⟩

/-- Longitudes in nondecreasing order on a closed turn, allowing ties and both endpoints. -/
def ordered {n : ℕ} (a : Fin n → ℕ) : Prop :=
  Monotone a ∧ ∀ i, a i ≤ 131072

/-- Cyclic reindexing beginning at p. -/
def roll {n : ℕ} (p i : Fin n) : Fin n :=
  ⟨if p.val+i.val < n then p.val+i.val else p.val+i.val-n, by split <;> omega⟩

theorem roll_injective {n : ℕ} (p : Fin n) : Function.Injective (roll p) := by
  intro i j eq
  have e := congrArg Fin.val eq
  simp only [roll] at e
  split at e <;> split at e <;> omega

/-- Rotate the ordered longitudes so that the entry at p starts the sequence at zero. -/
def spin {n : ℕ} (p : Fin n) (a : Fin n → ℕ) (i : Fin n) : ℕ :=
  a (roll p i) + (if p.val+i.val < n then 0 else 131072) - a p

theorem spin_range {n : ℕ} {a : Fin n → ℕ} (ha : ordered a) (p i : Fin n) :
    spin p a i ≤ 131072 := by
  have h := ha.2 (roll p i)
  unfold spin
  split
  · omega
  · have h0 : roll p i ≤ p := by
      show (roll p i).val ≤ p.val
      simp only [roll]
      split <;> omega
    have h1 := ha.1 h0
    omega

theorem spin_ordered {n : ℕ} {a : Fin n → ℕ} (ha : ordered a) (p : Fin n) :
    ordered (spin p a) := by
  refine ⟨?_,spin_range ha p⟩
  intro i j h
  have h1 := ha.2 (roll p i)
  have h2 : ∀ (_ : roll p i ≤ roll p j), a (roll p i) ≤ a (roll p j) := fun he => ha.1 he
  unfold spin
  split <;> split
  · have h' : roll p i ≤ roll p j := by
      show (roll p i).val ≤ (roll p j).val
      simp only [roll]
      split_ifs
      omega
    have := h2 h'
    omega
  · omega
  · omega
  · have h' : roll p i ≤ roll p j := by
      show (roll p i).val ≤ (roll p j).val
      simp only [roll]
      split_ifs
      omega
    have := h2 h'
    omega

theorem arc_le_aux {x y : ℕ} (h : x ≤ y) :
    arc x y = min (y-x) (131072-(y-x)) := by
  unfold arc
  rw [Nat.sub_eq_zero_of_le h,Nat.add_zero]

theorem arc_symm (x y : ℕ) : arc x y = arc y x := by
  unfold arc
  rw [add_comm (y-x)]

theorem arc_diff {x y u v : ℕ} (h : u+y=v+x) : arc u v = arc x y := by
  unfold arc
  rw [show v-u=y-x by omega,show u-v=x-y by omega]

theorem arc_cross {x y z : ℕ} (hy : y ≤ z) (hz : z ≤ x) (hx : x ≤ 131072) :
    arc (x+0-z) (y+131072-z) = arc x y := by
  rw [arc_le_aux (by omega : x+0-z ≤ y+131072-z),arc_symm x y,arc_le_aux (hy.trans hz)]
  rw [show y+131072-z-(x+0-z)=131072-(x-y) by omega, min_comm, Nat.sub_sub_self (by omega)]

theorem arc_spin {n : ℕ} {a : Fin n → ℕ} (ha : ordered a) (p i j : Fin n) :
    arc (spin p a i) (spin p a j) = arc (a (roll p i)) (a (roll p j)) := by
  have hi := ha.2 (roll p i)
  have hj := ha.2 (roll p j)
  have hp := ha.2 p
  have high (k : Fin n) (h : p.val + k.val < n) : a p ≤ a (roll p k) := by
    apply ha.1
    show p.val ≤ (roll p k).val
    simp only [roll,ite_eq_left h]
    omega
  have low (k : Fin n) (h : ¬p.val + k.val < n) : a (roll p k) ≤ a p := by
    apply ha.1
    show (roll p k).val ≤ p.val
    simp only [roll,ite_eq_right h]
    omega
  unfold spin
  split <;> split
  · have := high i (by assumption)
    have := high j (by assumption)
    apply arc_diff
    omega
  · exact arc_cross (low j (by assumption)) (high i (by assumption)) hi
  · have h := arc_cross (low i (by assumption)) (high j (by assumption)) hj
    exact ((arc_symm _ _).trans h).trans (arc_symm _ _)
  · apply arc_diff
    omega

theorem reverse_ordered {n : ℕ} {a : Fin n → ℕ} (ha : ordered a) :
    ordered (fun i : Fin n => 131072 - a i.rev) := by
  refine ⟨?_,fun _ => Nat.sub_le _ _⟩
  intro i j hij
  exact Nat.sub_le_sub_left (ha.1 (Fin.rev_le_rev.mpr hij)) _

theorem arc_reverse {n : ℕ} {a : Fin n → ℕ} (ha : ordered a) (i j : Fin n) :
    arc (131072-a i.rev) (131072-a j.rev) = arc (a i.rev) (a j.rev) := by
  have := ha.2 i.rev
  have := ha.2 j.rev
  rw [arc_symm (a i.rev)]
  apply arc_diff
  omega

/-- Choose a minimum score among ordered representations preserving every cyclic distance.
Rotations and reflections give competing scores even when longitudes coincide. -/
theorem choose_order {n B : ℕ} {x a : Fin n → ℕ} (h : fits B x a)
    (score : (Fin n → ℕ) → ℕ) :
    ∃ (σ : Fin n → Fin n) (b : Fin n → ℕ), Function.Injective σ ∧ ordered b ∧
      (∀ i j, arc (b i) (b j) = arc (a (σ i)) (a (σ j))) ∧
      (∀ p : Fin n, score (x ∘ σ) ≤ score ((x ∘ σ) ∘ roll p) ∧
        score (x ∘ σ) ≤ score (fun i => (x ∘ σ) (roll p i.rev))) := by
  classical
  let P := fun v : ℕ => ∃ (σ : Fin n → Fin n) (b : Fin n → ℕ),
    Function.Injective σ ∧ ordered b ∧
    (∀ i j, arc (b i) (b j) = arc (a (σ i)) (a (σ j))) ∧ score (x ∘ σ) = v
  have init : ∃ v, P v := by
    let σ := Tuple.sort a
    exact ⟨_,σ,a ∘ σ,σ.injective,⟨Tuple.monotone_sort a,fun i => (h.1 (σ i)).2.le⟩,
      fun i j => rfl,rfl⟩
  obtain ⟨σ,b,hσ,hb,hc,hm⟩ := Nat.find_spec init
  refine ⟨σ,b,hσ,hb,hc,fun p => ?_⟩
  rw [hm]
  have hr (i j : Fin n) :
      arc (spin p b i) (spin p b j) = arc (a (σ (roll p i))) (a (σ (roll p j))) :=
    (arc_spin hb p i j).trans (hc _ _)
  constructor
  · exact Nat.find_min' init ⟨σ ∘ roll p,spin p b,hσ.comp (roll_injective p),
      spin_ordered hb p,hr,rfl⟩
  · have hrev : Function.Injective (fun i : Fin n => i.rev) := Fin.revPerm.injective
    exact Nat.find_min' init ⟨fun i => σ (roll p i.rev),fun i => 131072-spin p b i.rev,
      (hσ.comp (roll_injective p)).comp hrev,reverse_ordered (spin_ordered hb p),
      fun i j => (arc_reverse (spin_ordered hb p) i j).trans (hr _ _),rfl⟩

theorem bound_decreasing : Antitone bound := by
  have hs : Monotone step := by
    intro a b h
    exact Nat.div_le_div_right (Nat.pow_le_pow_left
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 h) _) 2)
  have h0 : Antitone start := by
    intro a b h
    apply Nat.sub_le_sub_left
    exact Nat.add_le_add_right (Nat.div_le_div_right
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))) _
  intro a b h
  exact Nat.sub_le_sub_right ((hs.iterate 10) (h0 h)) _

theorem sep_of_allowed {x y w : ℕ} (h : allowed x y w) :
    sep 1024 x y (2*(w:ℝ)/281474976710656-1) := by
  unfold allowed at h
  have hi : (281474976710656:ℝ)*(1024^4+(x:ℝ)^2*(y:ℝ)^2)+16*1024^2*x*y*w ≤
      281474976710656*(3*1024^2*((x:ℝ)^2+(y:ℝ)^2)+8*1024^2*x*y) := by
    exact_mod_cast h
  unfold sep
  linarith only [hi]

/-- Enlarge the rectangle while weakening the angular lower bound. -/
theorem window {x y l r s t w v : ℕ} (h : allowed x y w)
    (hl : l ≤ x) (hr : x ≤ r) (hs : s ≤ y) (ht : y ≤ t) (hv : v ≤ w) :
    (allowed l s v ∨ allowed l t v) ∨ (allowed r s v ∨ allowed r t v) := by
  have ha : allowed x y v := by
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _).trans h
  have h1 := corners (Nat.cast_nonneg l) (Nat.cast_le.mpr hl) (Nat.cast_le.mpr hr)
    (Nat.cast_nonneg s) (Nat.cast_le.mpr hs) (Nat.cast_le.mpr ht) (sep_of_allowed ha)
  have h2 : 2*(v:ℝ) ≤ 281474976710656*(1+(2*(v:ℝ)/281474976710656-1)) := by
    linarith
  exact h1.imp (Or.imp (allowed_of_sep h2) (allowed_of_sep h2))
    (Or.imp (allowed_of_sep h2) (allowed_of_sep h2))

/-- A positive gap k is certified if no corner is allowed at k − 1 ticks. Zero is automatic. -/
def certify (l r s t k : ℕ) : Prop :=
  k = 0 ∨ ¬ ((allowed l s (bound (k-1)) ∨ allowed l t (bound (k-1))) ∨
    (allowed r s (bound (k-1)) ∨ allowed r t (bound (k-1))))

/-- Every gap certified on the enclosing rectangle bounds the actual short arc from below. -/
theorem certified_gap {x y a b l r s t k : ℕ} (h : boxes x y a b)
    (hl : l ≤ x) (hr : x < r) (hs : s ≤ y) (ht : y < t)
    (hc : certify l r s t k) : k ≤ arc a b := by
  by_contra! halt
  have hv := bound_decreasing (Nat.le_sub_one_of_lt halt)
  apply hc.resolve_left (by omega)
  rcases h with (h|h)|(h|h)
  · exact window h hl hr.le hs ht.le hv
  · exact window h hl hr.le (by omega) ht hv
  · exact window h (by omega) hr hs ht.le hv
  · exact window h (by omega) hr (by omega) ht hv

/-- All directed longitude gaps meet their certified bounds, including the wrap at zero. -/
def directed {n : ℕ} (x b : Fin n → ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
    l ≤ x i → x i < r → s ≤ x j → x j < t → certify l r s t k →
      b i + k ≤ b j + (if j < i then 131072 else 0)

theorem arc_le {n : ℕ} {b : Fin n → ℕ} (hb : ordered b) (i j : Fin n) :
    b i + arc (b i) (b j) ≤ b j + (if j < i then 131072 else 0) := by
  unfold arc
  split
  · rename_i h
    have h1 := hb.1 h.le
    have h2 := hb.2 i
    have h3 := min_le_right ((b j - b i) + (b i - b j))
      (131072-((b j - b i) + (b i - b j)))
    omega
  · rename_i h
    have h1 := hb.1 (le_of_not_gt h)
    have h2 := min_le_left ((b j-b i)+(b i-b j)) (131072-((b j-b i)+(b i-b j)))
    omega

theorem get_directed {n B : ℕ} {x a : Fin n → ℕ} (h : fits B x a)
    {σ : Fin n → Fin n} {b : Fin n → ℕ} (hσ : Function.Injective σ) (hb : ordered b)
    (hc : ∀ i j, arc (b i) (b j) = arc (a (σ i)) (a (σ j))) :
    directed (x ∘ σ) b := by
  intro i j hij l r s t k _ _ _ hl hr hs ht hv
  have h1 := certified_gap (h.2 (σ i) (σ j) (hσ.ne hij)) hl hr hs ht hv
  rw [← hc] at h1
  exact (Nat.add_le_add_left h1 _).trans (arc_le hb i j)

/-- A sorted configuration with radial cap, quota, minimum score and certified directed gaps. -/
def root {n : ℕ} (cap quota : ℕ) (score : (Fin n → ℕ) → ℕ) (x b : Fin n → ℕ) : Prop :=
  (∀ i, x i < cap) ∧ (Finset.univ.filter (fun i => 1162 ≤ x i)).card ≤ quota ∧
  (∀ p : Fin n, score x ≤ score (x ∘ roll p) ∧
    score x ≤ score (fun i => x (roll p i.rev))) ∧
  ordered b ∧ directed x b

end PairCaps.Grid
