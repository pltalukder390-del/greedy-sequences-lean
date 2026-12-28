module

public import Conjectures.Unit.Theorem

/-!
# A permutation of the compositions of a positive integer H

For at least two parts, remove x,y and append x+1 followed by y-1 ones.
The exceptional state [H] moves to the list of H ones. The trailing
run of ones recovers y and the preceding part recovers x. This proves
injectivity on compositions, so the orbit has no preperiod.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Orbit

abbrev Parts := List ℕ

def Valid (H : ℕ) (w : Parts) := w.sum = H ∧ ∀ x ∈ w, 0 < x

def ones (H : ℕ) : Parts := List.replicate H 1

@[simp] theorem ones_sum (H : ℕ) : (ones H).sum = H := by simp [ones]

theorem ones_valid (H : ℕ) : Valid H (ones H) := by
  refine ⟨ones_sum _,fun x hx => ?_⟩
  have := (List.mem_replicate.mp hx).2
  omega

def advance : Parts → Parts
  | [] => []
  | [x] => ones x
  | x::y::w => w ++ ((x+1)::ones (y-1))

variable {H : ℕ} {u v : Parts}

theorem advance_valid (hu : Valid H u) : Valid H (advance u) := by
  match u with
  | [] => exact hu
  | [x] =>
    have he : x = H := by simpa using hu.1
    rw [advance,he]
    exact ones_valid H
  | x::y::w =>
    have hy := hu.2 y (by simp)
    have hm := hu.1
    rw [advance]
    constructor
    · simp only [List.sum_append,List.sum_cons,ones_sum] at hm ⊢
      omega
    · intro a ha
      rw [List.mem_append,List.mem_cons] at ha
      rcases ha with hw|rfl|ho
      · exact hu.2 _ (by simp [hw])
      · omega
      · exact (ones_valid _).2 _ ho

private theorem suffix_unique {m n x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : ones m ++ (x+1)::u = ones n ++ (y+1)::v) :
    m = n ∧ x = y ∧ u = v := by
  unfold ones at he
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simpa using he
    | succ n =>
      simp only [List.replicate_zero,List.nil_append,List.replicate_succ,List.cons_append,
        List.cons.injEq] at he
      omega
  | succ m ih =>
    cases n with
    | zero =>
      simp only [List.replicate_zero,List.nil_append,List.replicate_succ,List.cons_append,
        List.cons.injEq] at he
      omega
    | succ n =>
      rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append] at he
      obtain ⟨rfl,he'⟩ := ih (List.cons.inj he).2
      exact ⟨rfl,he'⟩

private theorem not_ones (w : Parts) (x n m : ℕ) (hx : 0 < x) :
    w ++ (x+1)::ones n ≠ ones m := by
  intro he
  have h : x+1 ∈ w ++ (x+1)::ones n := by simp
  rw [he] at h
  have := (List.mem_replicate.mp h).2
  omega

theorem returns_iff (hH : 0 < H) (hu : Valid H u) :
    advance u = ones H ↔ u = [H] := by
  match u with
  | [] => have := hu.1; simp at this; omega
  | [x] =>
    have he : x = H := by simpa using hu.1
    simp [he,advance]
  | x::y::w =>
    rw [advance]
    have := not_ones w x (y-1) H (hu.2 x (by simp))
    simp [this]

theorem advance_injective (hH : 0 < H) (hu : Valid H u) (hv : Valid H v)
    (he : advance u = advance v) : u = v := by
  match u, v with
  | [], _ => have := hu.1; simp at this; omega
  | _, [] => have := hv.1; simp at this; omega
  | [x], v =>
    have ht : x = H := by simpa using hu.1
    rw [advance,ht] at he
    rw [ht,(returns_iff hH hv).mp he.symm]
  | u, [x] =>
    have ht : x = H := by simpa using hv.1
    rw [advance,ht] at he
    rw [ht,(returns_iff hH hu).mp he]
  | x::y::w, a::b::z =>
    have hx := hu.2 x (by simp)
    have hy := hu.2 y (by simp)
    have ha := hv.2 a (by simp)
    have hb := hv.2 b (by simp)
    have hr := congrArg List.reverse he
    simp only [advance,List.reverse_append,List.reverse_cons,ones,List.reverse_replicate,
      List.append_assoc,List.singleton_append] at hr
    obtain ⟨hm,rfl,hw⟩ := suffix_unique hx ha hr
    rw [List.reverse_inj.mp hw,show y = b by omega]

def atTime (H j : ℕ) : Parts := advance^[j] (ones H)

@[simp] theorem time_zero (H : ℕ) : atTime H 0 = ones H := rfl

theorem time_succ (H j : ℕ) : atTime H (j+1) = advance (atTime H j) :=
  Function.iterate_succ_apply' advance j _

theorem time_valid (H j : ℕ) : Valid H (atTime H j) := by
  induction j with
  | zero => exact ones_valid _
  | succ j ih => rw [time_succ]; exact advance_valid ih

end Greedy.Orbit
