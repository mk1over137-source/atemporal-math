module

public import FccSite
public import FccTransport
import FccWord
import FccGrid

/-! P19. A short word for each site and one more step for each incident bond. -/

public section

open Finset Metric
open scoped Classical

namespace Fcc

/-- The centre belongs to every positive-radius patch. -/
theorem centre_mem {t : ℝ} (ht : 0 < t) : 0 ∈ latticePatch t := by
  have h := boxPoint_mem 0
  exact ⟨by simpa using sub_mem_lattice h h, mem_ball_self ht⟩

private theorem short_label {T : ℝ} (ht : 10 ≤ T) (z : Point)
    (hz : z ∈ latticePatch (6 * T + 2)) :
    ∃ p : List Point, (∀ v ∈ p, v ∈ star lattice 0) ∧ p.sum = z ∧
      p.length < ⌈20 * T⌉₊ := by
  obtain ⟨p, hp, hs, hl⟩ := lattice_word hz.1
  refine ⟨p, hp, hs, ?_⟩
  have h₁ : Real.sqrt 6 ≤ 3 := (Real.sqrt_le_iff).mpr (by norm_num)
  have h₂ := hl.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  have h₃ := mem_ball.mp hz.2
  rw [dist_zero_right] at h₃
  have h : (p.length : ℝ) < ↑⌈20 * T⌉₊ := by linarith [Nat.le_ceil (20 * T)]
  exact_mod_cast h

private theorem valid_fold {X B : Finset Point} {A : Point → OrthogonalMap}
    {α C : ℝ} {step : FramedSite → Point → FramedSite}
    (hf : frameSystem α C X (X \ B) A step) (ha : α ≤ 1 / 10)
    (p : List Point) (hp : ∀ v ∈ p, v ∈ star lattice 0)
    {s : FramedSite} (hs : ready X B A p.length s) :
    (p.foldl step s).1 ∈ X \ B ∧ (p.foldl step s).2 ∈ orbit (A (p.foldl step s).1) := by
  induction p generalizing s with
  | nil =>
    refine ⟨mem_sdiff.mpr ⟨hs.1, fun hb => ?_⟩, hs.2.1⟩
    simpa using hs.2.2 s.1 hb
  | cons v p ih =>
    rw [List.foldl_cons]
    exact ih (fun z hz => hp z (List.mem_cons_of_mem _ hz))
      (ready_step hf ha hs (hp v List.mem_cons_self)).1

private theorem wordSafe {T : ℝ} {x : Point} {X B : Finset Point} {A : Point → OrthogonalMap}
    (hx : x ∈ X) (ht : 10 ≤ T) (hfar : ∀ y ∈ B, 100 * T ≤ dist x y)
    {n : ℕ} (hn : n < ⌈20 * T⌉₊) :
    ready X B A n (x, A x) := by
  refine ⟨hx, orbit_self _, fun y hy => ?_⟩
  have hn' : (n : ℝ) < ↑⌈20 * T⌉₊ := by exact_mod_cast hn
  change 11 / 10 * n < dist x y
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 20 * T), hfar y hy]

private theorem liftPatch {X B : Finset Point} {A : Point → OrthogonalMap} {x : Point}
    {α C T : ℝ} {step : FramedSite → Point → FramedSite}
    (hf : frameSystem α C X (X \ B) A step) (ha : α ≤ 1 / 10)
    (hx : x ∈ X) (ht : 10 ≤ T) (hfar : ∀ y ∈ B, 100 * T ≤ dist x y)
    (hind : ∀ p q : List Point, (∀ z ∈ p, z ∈ star lattice 0) → (∀ z ∈ q, z ∈ star lattice 0) →
      p.length ≤ ⌈20 * T⌉₊ → q.length ≤ ⌈20 * T⌉₊ → p.sum = q.sum →
      p.foldl step (x, A x) = q.foldl step (x, A x)) :
    ∃ U, (U 0).1 = x ∧ siteLift α T C X U := by
  choose! p hp hs hl using short_label ht
  let U := fun z => (p z).foldl step (x, A x)
  have hU (z : Point) (hz : z ∈ latticePatch (6 * T + 2)) :
      (U z).1 ∈ X \ B ∧ (U z).2 ∈ orbit (A (U z).1) :=
    valid_fold hf ha _ (hp z hz) (wordSafe hx ht hfar (hl z hz))
  refine ⟨U, ?_, ?_⟩
  · have hz := centre_mem (by linarith : 0 < 6 * T + 2)
    exact congrArg Prod.fst (hind (p 0) [] (hp 0 hz) (by simp) (hl 0 hz).le
      (Nat.zero_le _) (hs 0 hz))
  intro z hz
  obtain ⟨hg, ho⟩ := hU z hz
  obtain ⟨hr, hh⟩ := hf _ hg
  refine ⟨(mem_sdiff.mp hg).1, orbit_rotation hr ho, ?_⟩
  rintro y ⟨⟨hy, hd⟩, hy'⟩
  have hv : y - z ∈ star lattice 0 :=
    ⟨sub_mem_lattice hy hz.1, by rw [dist_zero_right, ← dist_eq_norm, hd]⟩
  have he : U y = step (U z) (y - z) := by
    have hb := hl z hz
    have he := hind (p y) (p z ++ [y - z]) (hp _ hy') (by
      intro v hv'
      rcases List.mem_append.mp hv' with h | h
      · exact hp _ hz v h
      simpa only [List.mem_singleton.mp h]) (hl _ hy').le (by simpa using hb)
        (by simp only [List.sum_append, List.sum_singleton, hs _ hz, hs _ hy', add_sub_cancel])
    simpa [U] using he
  have hys := (hU _ hy').1
  rw [he] at hys ⊢
  exact ⟨(hh _ ho).1.mapsTo hv, ((hh _ ho).2 _ hv).1, (((hh _ ho).2 _ hv).2 hys).2.1⟩

/-- P18 supplies the site and frame data on the larger construction patch. -/
theorem sitesOfTransport (h : transportClaim) :
    ∃ L a C : ℝ, 16 < L ∧ 0 < a ∧ 0 < C ∧
      ∀ α : ℝ, 0 < α → α < a → ∀ X : Finset Point, separated α X →
      ∀ x ∈ X, ∀ T : ℝ, 10 ≤ T → (∀ y ∈ bad α L X, 100 * T ≤ dist y x) →
        ∃ U, (U 0).1 = x ∧ siteLift α T C X U := by
  obtain ⟨L, a, C, hL, ha, hC, -, hm⟩ := h
  refine ⟨L, min a (1 / 10), C, hL, by positivity, hC, ?_⟩
  intro α hα hs X hsep x hx T ht hfar
  obtain ⟨ha', ht'⟩ := lt_min_iff.mp hs
  obtain ⟨A, step, hf, hi⟩ := hm α hα ha' X hsep
  have hx' : x ∈ X \ bad α L X := by
    refine mem_sdiff.mpr ⟨hx, fun h => ?_⟩
    have := hfar x h
    rw [dist_self] at this
    linarith
  have hfar' (y : Point) (hy : y ∈ bad α L X) : 100 * T ≤ dist x y :=
    (hfar y hy).trans_eq (dist_comm _ _)
  exact liftPatch hf ht'.le hx ht hfar' (hi x hx' _ (orbit_self _) T ht hfar')

end Fcc
