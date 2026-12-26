/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkSignedCountable
import Mathlib.Topology.LocallyConstant.Basic

/-! # Integer linking along motions of disjoint polygonal loops

A good projection of each fixed drawing computes its signed linking count.
To compare along a sequence, choose one projection good simultaneously
at its limit and every term. Each pair of sides is eventually stable, so
the total is eventually constant. Connectedness gives invariance.
-/

open LinkParity PlaneNull Filter Topology

namespace LinkOriented

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Spatial chain with fixed integer multiplicities. -/
def chain (a : ι → Side) (w : ι → ℤ) : Chain :=
  ∑ i, w i • Pi.evalAddMonoidHom _ (a i)

theorem chain_apply (a : ι → Side) (w : ι → ℤ) (P : Side → ℤ) :
    chain a w P = ∑ i, w i * P (a i) := by
  simp [chain,AddMonoidHom.finsetSum_apply]

theorem chain_support (a : ι → Side) (w : ι → ℤ) : Supported (chain a w) (Set.range a) := by
  intro P Q eq
  simp only [chain_apply,fun i => eq (a i) (Set.mem_range_self _)]

/-- Any union of oriented polygonal loops has zero boundary. -/
theorem chain_closed (a : ι → Side) (σ : Equiv.Perm ι)
    (ha : ∀ i, (a i).q = (a (σ i)).p) : Cycle (chain a (fun _ => 1)) := by
  intro P
  simp only [chain_apply,one_mul,ha,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp σ (fun i => P (a i).p)).symm

/-- The set of corner points needed for a common projection. -/
def ends (a : ι → Side) (b : κ → Side) : Set Point :=
  (Set.range (Side.p ∘ a) ∪ Set.range (Side.q ∘ a)) ∪
    (Set.range (Side.p ∘ b) ∪ Set.range (Side.q ∘ b))

theorem finite_ends (a : ι → Side) (b : κ → Side) : (ends a b).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union
    ((Set.finite_range _).union (Set.finite_range _))

omit [Fintype ι] [Fintype κ] in
private theorem side_left (a : ι → Side) (b : κ → Side) (i : ι) : (a i).On (ends a b) :=
  ⟨.inl (.inl ⟨i,rfl⟩),.inl (.inr ⟨i,rfl⟩)⟩

omit [Fintype ι] [Fintype κ] in
private theorem side_right (a : ι → Side) (b : κ → Side) (j : κ) : (b j).On (ends a b) :=
  ⟨.inr (.inl ⟨j,rfl⟩),.inr (.inr ⟨j,rfl⟩)⟩

/-- Choose any good projection for the two finite families of sides. -/
def linking (a : ι → Side) (b : κ → Side) (w : ι → ℤ) (z : κ → ℤ) : ℤ :=
  pairing (Frame.exists_good _ (finite_ends a b)).choose (chain a w) (chain b z)

variable {a : ι → Side} {b : κ → Side} {w : ι → ℤ} {z : κ → ℤ}

theorem linking_eq (ha : Cycle (chain a w)) (hb : Cycle (chain b z))
    (hd : ∀ i j, Disjoint (a i).image (b j).image)
    {F : Frame} (hF : F.Good (ends a b)) :
    linking a b w z = ∑ i, w i * ∑ j, z j * weight F (a i) (b j) := by
  unfold linking
  rw [independent (finite_ends a b) (Frame.exists_good _ (finite_ends a b)).choose_spec hF
    (chain_support a w) (chain_support b z) ha hb]
  · simp only [pairing,chain_apply]
  · rintro _ ⟨i,rfl⟩
    exact side_left a b i
  · rintro _ ⟨j,rfl⟩
    exact side_right a b j
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact hd i j

private theorem corners_mono {S T : Set Point} {F : Frame} (hF : F.Good S)
    (ht : T ⊆ S) : F.Good T :=
  ⟨hF.1.mono ht, fun p hp q hq hn r hr => hF.2 p (ht hp) q (ht hq) hn r (ht hr)⟩

omit [Fintype ι] [Fintype κ] in
private theorem side_mono {S T : Set Point} {e : Side} (he : e.On T)
    (ht : T ⊆ S) : e.On S := ⟨ht he.1, ht he.2⟩

variable {X : Type*} [TopologicalSpace X] {A : X → ι → Side} {B : X → κ → Side}

/-- The two endpoints of every side move continuously. -/
def Motion (A : X → ι → Side) : Prop :=
  ∀ i, Continuous (fun t => (A t i).p) ∧ Continuous (fun t => (A t i).q)

theorem linking_seq (hA : Motion A) (hB : Motion B)
    (ha : ∀ t, Cycle (chain (A t) w)) (hb : ∀ t, Cycle (chain (B t) z))
    (hd : ∀ t i j, Disjoint (A t i).image (B t j).image) :
    SeqContinuous (fun t => linking (A t) (B t) w z) := by
  intro x p hx
  let D (t : X) := ends (A t) (B t)
  let S := D p ∪ ⋃ k, D (x k)
  have hS : S.Countable := (finite_ends _ _).countable.union
    (Set.countable_iUnion fun _ => (finite_ends _ _).countable)
  obtain ⟨F,hF⟩ := countable_frame hS
  have hp : D p ⊆ S := Set.subset_union_left
  have hk (k : ℕ) : D (x k) ⊆ S := (Set.subset_iUnion (fun m => D (x m)) k).trans Set.subset_union_right
  have hw : ∀ᶠ k in atTop, ∀ i j,
      weight F (A (x k) i) (B (x k) j) = weight F (A p i) (B p j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact weight_stable (a := fun k => A (x k) i) (b := fun k => B (x k) j) hF
      (fun k => side_mono (side_left _ _ _) (hk k)) (fun k => side_mono (side_right _ _ _) (hk k))
      (side_mono (side_left _ _ _) hp) (side_mono (side_right _ _ _) hp)
      (hd p i j) (fun k => hd (x k) i j)
      (((hA i).1.tendsto _).comp hx) (((hA i).2.tendsto _).comp hx)
      (((hB j).1.tendsto _).comp hx) (((hB j).2.tendsto _).comp hx)
  apply tendsto_const_nhds.congr'
  filter_upwards [hw] with k he
  simp only [Function.comp_apply]
  rw [linking_eq (ha p) (hb p) (hd p) (corners_mono hF hp),
    linking_eq (ha _) (hb _) (hd _) (corners_mono hF (hk k))]
  simp only [he]

/-- Integer linking is preserved along any continuous motion of two
polygonal loops with disjoint images and nondegenerate sides. -/
theorem motion_invariant [SequentialSpace X] [PreconnectedSpace X]
    (hA : Motion A) (hB : Motion B)
    (σ : Equiv.Perm ι) (τ : Equiv.Perm κ)
    (ha : ∀ t i, (A t i).q = (A t (σ i)).p) (hb : ∀ t j, (B t j).q = (B t (τ j)).p)
    (hd : ∀ t i j, Disjoint (A t i).image (B t j).image)
    (s t : X) {F G : Frame} (hF : F.Good (ends (A s) (B s)))
    (hG : G.Good (ends (A t) (B t))) :
    ∑ i, ∑ j, weight F (A s i) (B s j) = ∑ i, ∑ j, weight G (A t i) (B t j) := by
  have h₁ (r : X) := chain_closed _ σ (ha r)
  have h₂ (r : X) := chain_closed _ τ (hb r)
  have hc := (linking_seq hA hB h₁ h₂ hd).continuous
  have he := ((IsLocallyConstant.iff_continuous _).mpr hc).apply_eq_of_preconnectedSpace s t
  rw [linking_eq (h₁ s) (h₂ s) (hd s) hF,linking_eq (h₁ t) (h₂ t) (hd t) hG] at he
  simpa using he

end
end LinkOriented
