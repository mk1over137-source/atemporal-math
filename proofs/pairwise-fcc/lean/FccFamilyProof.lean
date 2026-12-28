module

public import FccSegmentProof
public import FccShellProof
public import FccSymmetry
public import FccMean
public import FccPullback

/-! P26. Average over every orthogonal lattice symmetry, including reflections. -/

public section

noncomputable section

open Finset
open scoped Classical

namespace Fcc

/-- One reconstruction before averaging. -/
private def singleBond (C : ℝ) (v : Point) (E : Finset Edge) (c : Edge → ℝ) : Prop :=
  (∀ e ∈ E, unitBond e ∧ nearSegment v e) ∧ (∀ e ∉ E, c e = 0) ∧
    represents v E c ∧ (∑ e ∈ E, |c e|) ≤ C * ‖v‖ ∧ ∀ e, |c e| ≤ C

private theorem chooseBond {K : ℝ} (hK : 0 < K) (v : Point) (hv : v ∈ lattice) (hr : 1 < ‖v‖)
    (h : ∃ n t E b u, segmented K v n t E b u) :
    ∃ E c, singleBond (max K (K * (2 * Real.sqrt 2))) v E c := by
  obtain ⟨n, t, E, b, u, hs⟩ := h
  let c := combined n (fun i => t (i + 1) - t i) b
  obtain ⟨hrep, hm, hb⟩ := integrateSegment hK.le (zero_lt_one.trans hr) hv hs
  refine ⟨E, fun e => if e ∈ E then c e else 0, hs.2.2.1, fun e he => by simp [he], ?_, ?_, ?_⟩
  · intro w
    rw [hrep w]
    exact sum_congr rfl fun e he => by simp [he, c]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
    refine le_trans (le_of_eq ?_) hm
    exact sum_congr rfl fun e he => by simp [he, c]
  · intro e
    dsimp only
    split
    · rename_i he
      exact (hb e he).trans (le_max_right _ _)
    · rw [abs_zero]
      exact hK.le.trans (le_max_left _ _)

private theorem symmEdge (R : OrthogonalMap) (e : Edge) :
    Sym2.map R.symm (Sym2.map R e) = e := by
  induction e using Sym2.inductionOn
  simp

private theorem pullSingle {C : ℝ} {v : Point} {E : Finset Edge} {c : Edge → ℝ}
    (R : OrthogonalMap) (hR : R '' lattice = lattice) (h : singleBond C (R v) E c) :
    singleBond C v (E.image (Sym2.map R.symm)) (fun e => c (Sym2.map R e)) := by
  obtain ⟨hs, hz, hr, hm, hb⟩ := h
  refine ⟨?_, ?_, pullRepresentation R v E c hr, ?_, fun e => hb _⟩
  · intro e he
    apply pullEdge R hR v e
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    rw [show Sym2.map R (Sym2.map R.symm a) = a from symmEdge R.symm a]
    exact hs a ha
  · intro e he
    apply hz
    intro ha
    exact he (mem_image.mpr ⟨_, ha, symmEdge R e⟩)
  · rw [sum_image (Sym2.map.injective R.symm.injective).injOn]
    rw [R.norm_map] at hm
    refine le_trans (le_of_eq ?_) hm
    exact sum_congr rfl fun e _ => congrArg (fun a => |c a|) (symmEdge R.symm e)

/-- All pullbacks can be summed on the union of their finite supports. -/
private theorem liftSupport {C : ℝ} {v : Point} {E F : Finset Edge} {c : Edge → ℝ}
    (h : singleBond C v E c) (hEF : E ⊆ F) :
    represents v F c ∧ (∑ e ∈ F, |c e|) ≤ C * ‖v‖ := by
  obtain ⟨_, hz, hr, hm, _⟩ := h
  constructor
  · intro w
    exact (hr w).trans (sum_subset hEF fun e _ he => by rw [hz e he, zero_mul])
  · refine le_trans (le_of_eq ?_) hm
    exact (sum_subset hEF fun e _ he => by rw [hz e he, abs_zero]).symm

/-- Right composition permutes the averaging set. -/
private theorem invariantMean (G : Finset OrthogonalMap)
    (hG : ∀ R, R ∈ G ↔ R '' lattice = lattice) (c : Point → Edge → ℝ)
    (v : Point) (e : Edge) (A : OrthogonalMap) (hA : A '' lattice = lattice) :
    (∑ R ∈ G, c (R (A v)) (Sym2.map R (Sym2.map A e))) =
      ∑ R ∈ G, c (R v) (Sym2.map R e) := by
  have hi : A.symm '' lattice = lattice := by
    calc
      _ = A.symm '' (A '' lattice) := by rw [hA]
      _ = lattice := by simp [Set.image_image]
  have hcomp (B R : OrthogonalMap) (hB : B '' lattice = lattice) (hR : R ∈ G) :
      B.trans R ∈ G := by
    apply (hG _).mpr
    change (fun z => R (B z)) '' lattice = lattice
    rw [← Set.image_image, hB, (hG R).mp hR]
  refine sum_nbij' (fun R => A.trans R) (fun R => A.symm.trans R)
    (fun R => hcomp A R hA) (fun R => hcomp A.symm R hi) ?_ ?_ ?_
  · intro R _
    ext x
    simp
  · intro R _
    ext x
    simp
  · intro R _
    rw [Sym2.map_map]
    rfl

private theorem averageBond (C : ℝ) (E : Point → Finset Edge) (c : Point → Edge → ℝ)
    (h : ∀ v ∈ lattice, 1 < ‖v‖ → singleBond C v (E v) (c v))
    (G : Finset OrthogonalMap) (hG : ∀ R, R ∈ G ↔ R '' lattice = lattice) :
    ∃ F d, family C F d := by
  let S (v : Point) (R : OrthogonalMap) := (E (R v)).image (Sym2.map R.symm)
  let F (v : Point) := G.biUnion (S v)
  let b (v : Point) (R : OrthogonalMap) (e : Edge) := c (R v) (Sym2.map R e)
  let d (v : Point) (e : Edge) := (∑ R ∈ G, b v R e) / (G.card : ℝ)
  have hne : G.Nonempty := ⟨LinearIsometryEquiv.refl ℝ Point, (hG _).mpr (by simp)⟩
  refine ⟨F, d, ?_⟩
  intro v hv hr
  have hs (R : OrthogonalMap) (hR : R ∈ G) : singleBond C v (S v R) (b v R) := by
    have hL := (hG R).mp hR
    have hRv : R v ∈ lattice := hL ▸ Set.mem_image_of_mem R hv
    exact pullSingle R hL (h (R v) hRv (by rwa [R.norm_map]))
  have hsub (R : OrthogonalMap) (hR : R ∈ G) : S v R ⊆ F v :=
    fun _ he => mem_biUnion.mpr ⟨R, hR, he⟩
  have ht (e : Edge) (he : e ∈ F v) : unitBond e ∧ nearSegment v e := by
    obtain ⟨R, hR, hmem⟩ := mem_biUnion.mp he
    exact (hs R hR).1 e hmem
  obtain ⟨rep, mass, bound⟩ := meanRepresentation G hne v (F v) (b v) C
    (fun R hR => (liftSupport (hs R hR) (hsub R hR)).1)
    (fun R hR => (liftSupport (hs R hR) (hsub R hR)).2)
    (fun R hR e _ => (hs R hR).2.2.2.2 e)
  refine ⟨fun e he => ⟨(ht e he).1, (ht e he).2, by rw [Real.norm_eq_abs]; exact bound e he⟩,
    ?_, rep, mass, (dilation v (F v) (d v) (fun e he => (ht e he).1) rep).1, ?_⟩
  · intro e he
    have hz : (∑ R ∈ G, b v R e) = 0 := sum_eq_zero fun R hR =>
      (hs R hR).2.1 e fun hmem => he (hsub R hR hmem)
    exact (congrArg (· / (G.card : ℝ)) hz).trans (zero_div _)
  · intro A hA e
    exact congrArg (· / (G.card : ℝ)) (invariantMean G hG c v e A hA)

/-- The mesh partition and its local differential estimates suffice for P26. -/
theorem reconstructionOfPartition (hp : partitionClaim) : reconstructionClaim := by
  obtain ⟨K, hK, hp⟩ := hp
  let C := max K (K * (2 * Real.sqrt 2))
  have hs : ∀ v : Point, ∃ E c, v ∈ lattice → 1 < ‖v‖ → singleBond C v E c := by
    intro v
    by_cases h : v ∈ lattice ∧ 1 < ‖v‖
    · obtain ⟨E, c, hc⟩ := chooseBond hK v h.1 h.2 (hp v h.1 h.2)
      exact ⟨E, c, fun _ _ => hc⟩
    exact ⟨∅, 0, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
  choose E c hc using hs
  have hf := finiteSymmetries (shell_finite (Real.sqrt 2))
  exact ⟨C, hK.trans_le (le_max_left _ _), averageBond C E c hc hf.toFinset
    (fun _ => hf.mem_toFinset)⟩

end Fcc
