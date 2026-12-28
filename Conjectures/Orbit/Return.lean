module

public import Conjectures.Orbit.Compositions

/-!
# First return to the list of ones

A composition of n+2 arises by prefixing a 1 to, or increasing the first
part of, a composition of n+1. The resulting cover gives the return bound
without enumerating any states in the computation of the orbit.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Orbit

def bump : Parts → Parts
  | [] => []
  | x::xs => (x+1)::xs

def covers : ℕ → Finset Parts
  | 0 => {[1]}
  | n+1 => (covers n).image (1 :: ·) ∪ (covers n).image bump

private theorem cover_card (n : ℕ) : (covers n).card ≤ 2^n := by
  induction n with
  | zero => simp [covers]
  | succ n ih =>
    rw [covers,pow_succ]
    refine le_trans (card_union_le _ _) ?_
    refine le_trans (Nat.add_le_add card_image_le card_image_le) ?_
    omega

theorem in_cover {w : Parts} {n : ℕ} (hw : Valid (n+1) w) : w ∈ covers n := by
  induction n generalizing w with
  | zero =>
    have h := w.length_le_sum_of_one_le hw.2
    rw [hw.1] at h
    have hs := hw.1
    match w with
    | [] => simp at hs
    | [x] => simpa [covers] using hs
    | x::y::w => simp at h
  | succ n ih =>
    match w with
    | [] => have := hw.1; simp at this
    | x::xs =>
      have hp := hw.2 x (by simp)
      have hs := hw.1
      rw [List.sum_cons] at hs
      have ht : ∀ a ∈ xs, 0 < a := fun a ha => hw.2 a (by simp [ha])
      rw [covers,mem_union]
      by_cases hx : x = 1
      · subst x
        exact Or.inl (mem_image.mpr ⟨xs,ih ⟨by omega,ht⟩,rfl⟩)
      · have hu : Valid (n+1) ((x-1)::xs) := by
          refine ⟨by rw [List.sum_cons]; omega,fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl|ha
          · omega
          · exact ht _ ha
        exact Or.inr (mem_image.mpr ⟨_,ih hu,by rw [bump,Nat.sub_add_cancel hp]⟩)

variable {H i j : ℕ}

theorem cancel_time (hH : 0 < H) (h : atTime H (i+j) = atTime H i) :
    atTime H j = ones H := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Nat.succ_add,time_succ,time_succ] at h
    exact ih (advance_injective hH (time_valid _ _) (time_valid _ _) h)

private theorem short_return (hH : 0 < H) :
    ∃ j, (0 < j ∧ atTime H j = ones H) ∧ j ≤ 2^(H-1) := by
  have hc : (covers (H-1)).card < (range (2^(H-1)+1)).card := by
    rw [card_range]
    exact Nat.lt_succ_of_le (cover_card _)
  have hm : Set.MapsTo (atTime H) ↑(range (2^(H-1)+1)) ↑(covers (H-1)) := by
    intro t _
    apply in_cover
    rw [Nat.sub_add_cancel hH]
    exact time_valid _ _
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  rw [mem_range] at hx hy
  have go : ∀ a b, a < b → b ≤ 2^(H-1) → atTime H a = atTime H b →
      ∃ j, (0 < j ∧ atTime H j = ones H) ∧ j ≤ 2^(H-1) := by
    intro a b hlt hb hab
    refine ⟨b-a,⟨by omega,cancel_time (i := a) hH ?_⟩,by omega⟩
    rwa [Nat.add_sub_of_le hlt.le,eq_comm]
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact go x y hl (by omega) he
  · exact go y x hl (by omega) he.symm

theorem has_return (hH : 0 < H) : ∃ j, 0 < j ∧ atTime H j = ones H := by
  obtain ⟨j,hj,_⟩ := short_return hH
  exact ⟨j,hj⟩

noncomputable def firstReturn (H : ℕ) (hH : 0 < H) := Nat.find (has_return hH)

theorem return_spec (hH : 0 < H) :
    0 < firstReturn H hH ∧ atTime H (firstReturn H hH) = ones H :=
  Nat.find_spec (has_return hH)

theorem return_min (hH : 0 < H) (hj : 0 < j) (he : atTime H j = ones H) :
    firstReturn H hH ≤ j :=
  Nat.find_min' (has_return hH) ⟨hj,he⟩

theorem return_bound (hH : 0 < H) : firstReturn H hH ≤ 2^(H-1) := by
  obtain ⟨_,⟨hj,he⟩,hb⟩ := short_return hH
  exact (return_min hH hj he).trans hb

theorem time_cycle (hH : 0 < H) (t : ℕ) :
    atTime H (t + firstReturn H hH) = atTime H t := by
  unfold atTime
  rw [Function.iterate_add_apply]
  exact congrArg (advance^[t]) (return_spec hH).2

theorem last_singleton (hH : 0 < H) (hj : j < firstReturn H hH) :
    atTime H j = [H] ↔ j+1 = firstReturn H hH := by
  rw [← returns_iff hH (time_valid _ _),← time_succ]
  constructor
  · intro he
    have := return_min hH (Nat.succ_pos j) he
    omega
  · intro he
    rw [he]
    exact (return_spec hH).2

end Greedy.Orbit
