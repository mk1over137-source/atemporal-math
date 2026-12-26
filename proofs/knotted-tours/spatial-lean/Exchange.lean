/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib

/-! # Passage algebra for the exchange lemma

A sweep lists the signed passages of one moving alternative. The inputs
are first differences, the values after one more singularity, and the
intersection sum for each stationary position. The mixed differences
and the complete matching formula are conclusions.
-/

open Finset

namespace Exchange

variable {ι : Type*} [DecidableEq ι]

/-- Real-valued observables of the free choices. -/
abbrev Cube (ι : Type*) := (ι → Bool) → ℝ

/-- Evaluation at plus minus evaluation at minus. -/
def delta (i : ι) : Cube ι →ₗ[ℝ] Cube ι where
  toFun f x := f (Function.update x i true) - f (Function.update x i false)
  map_add' f g := by ext; simp; abel
  map_smul' r f := by ext; simp [mul_sub]

/-- Mixed difference in traversal order. -/
def diff : List ι → Cube ι →ₗ[ℝ] Cube ι
  | [] => LinearMap.id
  | i::l => (diff l).comp (delta i)

theorem commute {i j : ι} (h : i ≠ j) (f : Cube ι) :
    delta j (delta i f) = delta i (delta j f) := by
  ext x
  change f _ - f _ - (f _ - f _) = f _ - f _ - (f _ - f _)
  simp only [Function.update_comm h]
  abel

theorem extract (l : List ι) (j : ι) (hj : j ∈ l) (f : Cube ι) :
    diff l f = diff (l.erase j) (delta j f) := by
  induction l generalizing f with
  | nil => simp at hj
  | cons i l ih =>
    by_cases e : i = j
    · subst i; simp [diff]
    rw [List.erase_cons_tail (by simp [e])]
    simp only [diff, LinearMap.comp_apply]
    rw [ih (by simpa [Ne.symm e] using hj), commute e]

/-- Match the first label to a chosen partner and remove both.
The input list in the application has no repeated positions. -/
def matchings : ℕ → List ι → Finset (List (ι × ι))
  | 0, [] => {[]}
  | 0, _::_ => ∅
  | _+1, [] => ∅
  | a+1, i::l => l.toFinset.biUnion fun j =>
      (matchings a (l.erase j)).image (List.cons (i,j))

variable (L : ι → ι → ℝ) (W : List (ι × ι) → ℝ)

/-- The symbol sum with one factor of the linking number for each chord. -/
def total (a : ℕ) (l : List ι) :=
  ∑ P ∈ matchings a l, W P * (P.map (fun z => L z.1 z.2)).prod

theorem expand (a : ℕ) (i : ι) (l : List ι) :
    total L W (a+1) (i::l) = ∑ j ∈ l.toFinset,
      L i j * total L (fun P => W ((i,j)::P)) a (l.erase j) := by
  rw [total,matchings,sum_biUnion]
  · refine sum_congr rfl fun j _ => ?_
    rw [sum_image, total,mul_sum]
    · refine sum_congr rfl fun P _ => ?_
      simp only [List.map_cons,List.prod_cons]
      ac_rfl
    · intro x _ y _ he
      exact (List.cons.inj he).2
  · intro j _ k _ h
    apply disjoint_left.mpr
    rintro P hj hk
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    obtain ⟨v,_,he⟩ := mem_image.mp hk
    exact h (Prod.mk.inj (List.cons.inj he).1).2.symm

theorem excess {a : ℕ} {l : List ι} (h : 2*a < l.length) : total L W a l = 0 := by
  induction a generalizing W l with
  | zero =>
    cases l with
    | nil => simp at h
    | cons => simp [total,matchings]
  | succ a ih =>
    cases l with
    | nil => simp at h
    | cons i l =>
      rw [expand]
      refine sum_eq_zero fun j hj => ?_
      rw [ih,mul_zero]
      rw [List.length_erase_of_mem (List.mem_toFinset.mp hj)]
      simp only [List.length_cons] at h
      omega

/-- The stationary alternative gates a passage. The sign of the negative
alternative is already included in the coefficient after taking its difference. -/
def gate (j : ι) (b : Bool) (f : Cube ι) : Cube ι :=
  fun x => if x j = b then (if b then f x else -f x) else 0

private theorem gate_delta (j : ι) (b : Bool) (f : Cube ι) :
    delta j (gate j b f) = fun x => f (Function.update x j b) := by
  ext x
  cases b <;> simp [delta,gate]

/-- Data supplied by a succession of geometric sweeps. At order zero
the value is the symbol. At positive order the first difference
telescopes into isolated and paired passages. Only first differences
are prescribed, with one smaller order at each resulting singularity. -/
def Sweep (L : ι → ι → ℝ) : ℕ → List ι → (List (ι × ι) → ℝ) → Cube ι → Prop
  | 0, _, w, f => ∀ x, f x = w []
  | _+1, [], _, _ => True
  | a+1, i::l, w, f =>
    ∃ (k : ℕ) (single : Fin k → Cube ι) (sign : Fin k → ℝ)
      (n : ι → ℕ) (pair : ∀ j, Fin (n j) → Cube ι)
      (b : ∀ j, Fin (n j) → Bool) (c : ∀ j, Fin (n j) → ℝ),
      delta i f = (∑ t, sign t • single t) +
        ∑ j ∈ l.toFinset, ∑ t, c j t • gate j (b j t) (pair j t) ∧
      (∀ t, ∃ v, Sweep L a l v (single t)) ∧
      (∀ j ∈ l, ∑ t, c j t = L i j) ∧
      ∀ j ∈ l, ∀ t, Sweep L a (l.erase j) (fun P => w ((i,j)::P))
        (fun x => pair j t (Function.update x j (b j t)))

/-- The leading coefficient including signs, and all higher differences,
under the first-passage and symbol assumptions. -/
theorem exchange {a : ℕ} {l : List ι} {f : Cube ι}
    (h : Sweep L a l W f) (hs : 2*a ≤ l.length) (x : ι → Bool) :
    diff l f x = total L W a l := by
  induction a generalizing W l f with
  | zero =>
    rw [Sweep] at h
    cases l with
    | nil => simp [diff,total,matchings,h]
    | cons i l =>
      have he : delta i f = 0 := by ext; simp [delta,h]
      simp [diff,he,total,matchings]
  | succ a ih =>
    cases l with
    | nil => simp at hs
    | cons i l =>
      rw [List.length_cons] at hs
      rw [Sweep] at h
      obtain ⟨k,single,sign,n,pair,b,c,e,one,link,two⟩ := h
      simp only [Cube] at *
      rw [diff,LinearMap.comp_apply,e,map_add,map_sum,map_sum,Pi.add_apply,Finset.sum_apply,Finset.sum_apply,
        expand]
      have h0 : (∑ t, diff l (sign t • single t) x) = 0 := by
        refine sum_eq_zero fun t _ => ?_
        obtain ⟨v,hv⟩ := one t
        rw [map_smul,Pi.smul_apply,ih v hv (by omega),excess _ _ (by omega),smul_zero]
      rw [h0,zero_add]
      refine sum_congr rfl fun j hj => ?_
      have hm := List.mem_toFinset.mp hj
      have hn : 2*a ≤ (l.erase j).length := by
        rw [List.length_erase_of_mem hm]
        omega
      rw [map_sum,Finset.sum_apply,← link _ hm,sum_mul]
      refine sum_congr rfl fun t _ => ?_
      rw [map_smul,Pi.smul_apply,extract l j hm,gate_delta,ih _ (two j hm t) hn,smul_eq_mul]

/-- Vanishing above twice the remaining order. -/
theorem vanish {a : ℕ} {l : List ι} {f : Cube ι}
    (h : Sweep L a l W f) (hs : 2*a < l.length) : diff l f = 0 := by
  ext x
  exact (exchange L W h hs.le x).trans (excess L W hs)

/-- For a finite sequence of resolutions it suffices to record the
increment at each passage. Regular steps may have increment zero. -/
theorem telescope (i : ι) (f : Cube ι) (n : ℕ) (path inc : ℕ → Cube ι)
    (first : ∀ x, path 0 x = f (Function.update x i false))
    (last : ∀ x, path n x = f (Function.update x i true))
    (step : ∀ k < n, path (k+1) - path k = inc k) :
    delta i f = ∑ k ∈ range n, inc k := by
  have e : delta i f = path n - path 0 := by ext x; simp [delta,first,last]
  rw [e,← sum_range_sub path]
  exact sum_congr rfl fun k hk => step k (mem_range.mp hk)

end Exchange
