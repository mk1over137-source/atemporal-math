/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof for the Hamiltonian knots manuscript.
-/
import VertexMotion
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! # Extending the motion of a single polygon vertex

Interpolate the velocity on the moving edges and vanish on the stationary part.
A scalar Lipschitz extension suffices even when the velocity is vector valued.
-/

open scoped NNReal
open Set

namespace PolygonMotion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Segment from a common origin, parametrized by the unit interval. -/
def seg (a b : E) (s : ℝ) : E := a + s • (b - a)

local notation "J" => Set.Icc (0:ℝ) 1

private theorem away (x a b : E) (h : ∀ s ∈ J, x ≠ seg a b s) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ J, c ≤ dist x (seg a b s) := by
  have hc : Continuous (fun s => dist x (seg a b s)) :=
    continuous_const.dist (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  exact ⟨_, dist_pos.mpr (h s hs), fun t ht => hm ht⟩

private theorem scale (a x y : E) {s t c : ℝ} (hs : s ∈ J) (hle : s ≤ t)
    (h : ∀ u ∈ J, c ≤ dist x (seg a y u)) : c * t ≤ dist (seg a x t) (seg a y s) := by
  have ht := hs.1.trans hle
  rcases ht.eq_or_lt with ht|ht
  · rw [← ht,mul_zero]; exact dist_nonneg
  have hu : s / t ∈ J := ⟨div_nonneg hs.1 ht.le, (div_le_one ht).mpr hle⟩
  have he : seg a x t - seg a y s = t • (x - seg a y (s/t)) := by
    unfold seg
    rw [smul_sub, smul_sub t x (a + _), smul_add, smul_smul, mul_div_cancel₀ _ ht.ne']
    abel
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos ht,← dist_eq_norm,mul_comm c]
  exact mul_le_mul_of_nonneg_left (h _ hu) ht.le

/-- The endpoints of each ray stay off the other segment. -/
def Unfolded (a x y : E) : Prop :=
  (∀ t ∈ J, x ≠ seg a y t) ∧ (∀ t ∈ J, y ≠ seg a x t)

private theorem angular {a x y : E} (h : Unfolded a x y) :
    ∃ K : ℝ, 0 < K ∧ ∀ s ∈ J, ∀ t ∈ J,
      max s t ≤ K * dist (seg a x s) (seg a y t) := by
  obtain ⟨c,hc,hx⟩ := away _ _ _ h.1
  obtain ⟨d,hd,hy⟩ := away _ _ _ h.2
  have hm : 0 < min c d := lt_min hc hd
  refine ⟨_, inv_pos.mpr hm, fun s hs t ht => (le_inv_mul_iff₀ hm).mpr ?_⟩
  rcases le_total t s with u | u
  · rw [max_eq_left u]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.1).trans (scale a x y ht u hx)
  · rw [max_eq_right u, dist_comm]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.1).trans (scale a y x hs u hy)

private theorem along (a x : E) (hx : x ≠ a) :
    ∀ s t : ℝ, dist s t ≤ ‖x - a‖⁻¹ * dist (seg a x s) (seg a x t) := by
  intro s t
  apply (le_inv_mul_iff₀ (norm_sub_pos_iff.mpr hx)).mpr
  rw [seg,seg,dist_add_left,dist_eq_norm (s • (x-a)),← sub_smul,norm_smul,Real.norm_eq_abs,Real.dist_eq,
    mul_comm]

/-- A stationary subset stays at distance at least a constant times the
fractional distance from the fixed endpoint of the moving edge. -/
def Clear (v x : E) (A : Set E) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ s ∈ J, ∀ y ∈ A, 1 - s ≤ K * dist (seg v x s) y

theorem clear_adjacent {v x y : E} (h : Unfolded x v y) :
    Clear v x (seg x y '' J) := by
  obtain ⟨K,hK,hk⟩ := angular h
  refine ⟨K,hK,fun s hs _ hz => ?_⟩
  obtain ⟨t,ht,rfl⟩ := hz
  have e : seg v x s = seg x v (1-s) := by
    rw [seg,seg,sub_smul,one_smul,smul_sub,smul_sub]
    abel
  rw [e]
  exact (le_max_left _ _).trans (hk _ ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩ _ ht)

theorem clear_compact {v x : E} {A : Set E} (hc : IsCompact A)
    (h : ∀ s ∈ J, seg v x s ∉ A) : Clear v x A := by
  rcases A.eq_empty_or_nonempty with rfl|ha
  · exact ⟨1,zero_lt_one,fun _ _ _ hy => False.elim hy⟩
  have hf : Continuous (fun p : ℝ × E => dist (seg v x p.1) p.2) :=
    (continuous_const.add (continuous_fst.smul continuous_const)).dist continuous_snd
  obtain ⟨⟨t,y⟩,⟨ht,hy⟩,hm⟩ := (isCompact_Icc.prod hc).exists_isMinOn
    ((nonempty_Icc.mpr zero_le_one).prod ha) hf.continuousOn
  have hp : 0 < dist (seg v x t) y := dist_pos.mpr fun he => h t ht (he.symm ▸ hy)
  refine ⟨_,inv_pos.mpr hp,fun s hs z hz => (le_inv_mul_iff₀ hp).mpr ?_⟩
  exact (mul_le_of_le_one_right hp.le (sub_le_self _ hs.1)).trans
    (hm (show (s,z) ∈ J ×ˢ A from ⟨hs,hz⟩))

variable {ι : Type*} [Finite ι] {v : E} {p : ι → E} {A : Set E}

theorem clear_union {x : E} {S : ι → Set E} (h : ∀ i, Clear v x (S i)) :
    Clear v x (⋃ i, S i) := by
  unfold Clear at h
  choose K _ hk using h
  obtain ⟨C,hC⟩ := Finite.bddAbove_range K
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun s hs y hy => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  exact (hk i s hs y hi).trans (mul_le_mul_of_nonneg_right
    ((hC (mem_range_self i)).trans (le_max_right _ _)) dist_nonneg)

private theorem rays (hv : ∀ i, p i ≠ v)
    (hu : ∀ i j, i ≠ j → Unfolded v (p i) (p j)) :
    ∃ K : ℝ, ∀ i j, ∀ s ∈ J, ∀ t ∈ J, dist (1-s) (1-t) ≤
      K * dist (seg v (p i) s) (seg v (p j) t) := by
  have h : ∀ a : ι × ι, ∃ K : ℝ, ∀ s ∈ J, ∀ t ∈ J, dist (1-s) (1-t) ≤
      K * dist (seg v (p a.1) s) (seg v (p a.2) t) := by
    rintro ⟨i,j⟩
    dsimp only
    by_cases e : i = j
    · subst j
      refine ⟨‖p i - v‖⁻¹,fun s _ t _ => ?_⟩
      rw [dist_sub_left]
      exact along _ _ (hv i) s t
    obtain ⟨K,_,hk⟩ := angular (hu i j e)
    refine ⟨K, fun s hs t ht => le_trans ?_ (hk _ hs _ ht)⟩
    rw [dist_sub_left, Real.dist_eq]
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ ht.1).trans (le_max_left _ _),(sub_le_self _ hs.1).trans (le_max_right _ _)⟩
  choose K hk using h
  obtain ⟨C,hC⟩ := Finite.bddAbove_range K
  exact ⟨C,fun i j s hs t ht => (hk (i,j) s hs t ht).trans
    (mul_le_mul_of_nonneg_right (hC (mem_range_self _)) dist_nonneg)⟩

/-- The prescribed scalar displacement, including every stationary point. -/
def Weight (v : E) (p : ι → E) (A : Set E) (x : E) (u : ℝ) : Prop :=
  (x ∈ A ∧ u = 0) ∨ (∃ i s, s ∈ J ∧ x = seg v (p i) s ∧ u = 1-s)

private theorem controlled (hv : ∀ i, p i ≠ v)
    (hu : ∀ i j, i ≠ j → Unfolded v (p i) (p j)) (ha : ∀ i, Clear v (p i) A) :
    ∃ K : ℝ≥0, ∀ x y a b, Weight v p A x a → Weight v p A y b →
      dist a b ≤ K.val * dist x y := by
  obtain ⟨C,hC⟩ := rays hv hu
  unfold Clear at ha
  choose D _ hD using ha
  obtain ⟨B,hB⟩ := Finite.bddAbove_range D
  let K : ℝ≥0 := ⟨max 0 (max B C),le_max_left _ _⟩
  have aux (x : E) (hx : x ∈ A) (i : ι) (s : ℝ) (hs : s ∈ J) :
      dist (1-s) 0 ≤ K.val * dist (seg v (p i) s) x := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    have h : D i ≤ K.val :=
      (hB (mem_range_self _)).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact (hD i s hs x hx).trans (mul_le_mul_of_nonneg_right h dist_nonneg)
  refine ⟨K,?_⟩
  rintro x y a b (⟨hx,rfl⟩|⟨i,s,hs,rfl,rfl⟩) (⟨hy,rfl⟩|⟨j,t,ht,rfl,rfl⟩)
  · rw [dist_self]
    exact mul_nonneg K.val_nonneg dist_nonneg
  · rw [dist_comm,dist_comm x]
    exact aux x hx j t ht
  · exact aux y hy i s hs
  · exact (hC i j s hs t ht).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)

/-- A scalar velocity field on the entire ambient space. -/
theorem field (hv : ∀ i, p i ≠ v)
    (hu : ∀ i j, i ≠ j → Unfolded v (p i) (p j)) (ha : ∀ i, Clear v (p i) A) :
    ∃ (K : ℝ≥0) (g : E → ℝ), LipschitzWith K g ∧
      (∀ x ∈ A, g x = 0) ∧ ∀ i, ∀ s ∈ J, g (seg v (p i) s) = 1-s := by
  classical
  obtain ⟨K,hK⟩ := controlled hv hu ha
  let S : Set E := {x | ∃ u, Weight v p A x u}
  let f : E → ℝ := fun x => if h : ∃ u, Weight v p A x u then h.choose else 0
  have hf (x : E) (hx : x ∈ S) : Weight v p A x (f x) := by
    change ∃ u, Weight v p A x u at hx
    rw [show f x = hx.choose from dite_eq_left hx]
    exact hx.choose_spec
  have hl : LipschitzOnWith K f S :=
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => hK x y _ _ (hf x hx) (hf y hy))
  obtain ⟨g,hg,he⟩ := hl.extend_real
  have aux (x : E) (u : ℝ) (h : Weight v p A x u) : g x = u := by
    have hx : x ∈ S := ⟨u,h⟩
    rw [← he hx]
    have hh := hK x x _ _ (hf x hx) h
    rw [dist_self, mul_zero] at hh
    exact dist_le_zero.mp hh
  exact ⟨K,g,hg,fun _ hx => aux _ _ (.inl ⟨hx,rfl⟩),
    fun i s hs => aux _ _ (.inr ⟨i,s,hs,rfl,rfl⟩)⟩

private theorem small (K : ℝ≥0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, 0 ≤ z → z ≤ ε → K.val * z ≤ 1/2 := by
  have hp : 0 < K.val + 1 := add_pos_of_nonneg_of_pos K.val_nonneg one_pos
  refine ⟨(1/2)/(K.val + 1), by positivity,fun z hz hb => ?_⟩
  linarith [(le_div_iff₀ hp).mp hb]

private theorem lip {T : Type*} {D : T → E} {K : ℝ≥0} {g : E → ℝ} (hg : LipschitzWith K g)
    (h : ∀ t, K.val * ‖D t‖ ≤ 1/2) (t : T) :
    LipschitzWith (⟨1/2, by norm_num⟩ : ℝ≥0) (fun x => g x • D t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm (g x • D t), ← sub_smul, norm_smul, ← dist_eq_norm]
  refine (mul_le_mul_of_nonneg_right (hg.dist_le_mul x y) (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h t) dist_nonneg

/-- For sufficiently small continuous motions of the common vertex,
there is a time-preserving ambient homeomorphism carrying every point
of every incident edge to the point at the same parameter on the new
edge, and fixing the stationary part. -/
theorem local_move [CompleteSpace E] (hv : ∀ i, p i ≠ v)
    (hu : ∀ i j, i ≠ j → Unfolded v (p i) (p j)) (ha : ∀ i, Clear v (p i) A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {T : Type*} [TopologicalSpace T] (t₀ : T) (u : T → E),
      Continuous u → u t₀ = v → (∀ t, dist (u t) v ≤ ε) →
      ∃ Φ : (T × E) ≃ₜ (T × E), (∀ t x, (Φ (t,x)).1 = t) ∧
        (∀ x, Φ (t₀,x) = (t₀,x)) ∧ (∀ t, ∀ x ∈ A, Φ (t,x) = (t,x)) ∧
          ∀ t i, ∀ s ∈ J, Φ (t,seg v (p i) s) = (t,seg (u t) (p i) s) := by
  obtain ⟨K,g,hg,hA,hg'⟩ := field hv hu ha
  obtain ⟨ε,hε,he⟩ := small K
  refine ⟨ε,hε,?_⟩
  intro T _ t₀ u hc h₀ h
  let D : T → E := fun t => u t - v
  have hs (t : T) : K.val * ‖D t‖ ≤ 1/2 :=
    he _ (norm_nonneg _) (by rw [show D t = u t - v from rfl,← dist_eq_norm]; exact h t)
  have hf : Continuous (fun z : T × E => g z.2 • D z.1) :=
    (hg.continuous.comp continuous_snd).smul ((hc.comp continuous_fst).sub continuous_const)
  obtain ⟨Φ,hΦ,hi,hfix⟩ := VertexMotion.relative
    (by change (1:ℝ)/2 < 1; norm_num) (lip hg hs) hf t₀
    (fun x => by simp [D,h₀]) A (fun t x hx => by rw [hA x hx,zero_smul])
  refine ⟨Φ,fun t x => by rw [hΦ],hi,hfix,fun t i s hst => ?_⟩
  rw [hΦ,hg' _ _ hst]
  dsimp only [seg,D]
  rw [sub_smul,one_smul,smul_sub,smul_sub,smul_sub]
  congr 1
  abel

/-- Ambient isotopy carrying the incident edges pointwise in their
segment parameters and fixing the stationary subset throughout. -/
def Related (p : ι → E) (A : Set E) (v w : E) : Prop :=
  ∃ Φ : (unitInterval × E) ≃ₜ (unitInterval × E), (∀ t x, (Φ (t,x)).1 = t) ∧
    (∀ x, Φ (0,x) = (0,x)) ∧ (∀ t, ∀ x ∈ A, Φ (t,x) = (t,x)) ∧
      ∀ i, ∀ s ∈ J, Φ (1,seg v (p i) s) = (1,seg w (p i) s)

theorem nearby [CompleteSpace E] (hv : ∀ i, p i ≠ v)
    (hu : ∀ i j, i ≠ j → Unfolded v (p i) (p j)) (ha : ∀ i, Clear v (p i) A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w, dist w v < ε → Related p A v w := by
  obtain ⟨ε,hε,h⟩ := local_move hv hu ha
  refine ⟨ε,hε,fun w hw => ?_⟩
  let u : unitInterval → E := fun t => seg v w t.val
  have hc : Continuous u := continuous_const.add (continuous_subtypeVal.smul continuous_const)
  have hz : u 0 = v := by
    change v + (0:ℝ) • (w-v) = v
    simp
  have ho : u 1 = w := by
    change v + (1:ℝ) • (w-v) = w
    rw [one_smul, add_sub_cancel]
  have hh (t : unitInterval) : dist (u t) v ≤ ε := by
    change dist (v + t.val • (w-v)) v ≤ ε
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1,
      ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg t.2.2).trans hw.le
  obtain ⟨Φ,hΦ,h₀,hfix,hs⟩ := h 0 u hc hz hh
  exact ⟨Φ,hΦ,h₀,hfix,fun i s hst => by rw [hs 1 i s hst,ho]⟩

/-- On a connected family of regular positions an ambient isotopy
invariant has constant value. -/
theorem between [CompleteSpace E] {T Y : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {u : T → E} (hc : Continuous u) (hv : ∀ t i, p i ≠ u t)
    (hu : ∀ t i j, i ≠ j → Unfolded (u t) (p i) (p j)) (ha : ∀ t i, Clear (u t) (p i) A)
    (f : E → Y) (hf : ∀ x y, Related p A x y → f x = f y) (s t : T) :
    f (u s) = f (u t) := by
  have hl : IsLocallyConstant (f ∘ u) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    obtain ⟨ε,hε,h⟩ := nearby (hv a) (hu a) (ha a)
    exact (Metric.tendsto_nhds.mp (hc.tendsto a) ε hε).mono
      fun b hb => (hf _ _ (h _ hb)).symm
  exact hl.apply_eq_of_preconnectedSpace s t

end PolygonMotion
