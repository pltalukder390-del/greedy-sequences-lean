module

public import Conjectures.Orbit.Span

/-!
# Gap counts at the two parities

For any k ≥ 1 the count of even-indexed gaps equal to k is the count
of odd-indexed gaps larger than k. The proof telescopes the number of
parts strictly above k. The singleton update satisfies the same identity.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Orbit

def above (k : ℕ) : Parts → ℕ
  | [] => 0
  | x::w => (if k < x then 1 else 0) + above k w

theorem above_append (k : ℕ) (u v : Parts) :
    above k (u++v) = above k u + above k v := by
  induction u with
  | nil => simp [above]
  | cons x u ih => simp [above,ih,Nat.add_assoc]

variable {k H : ℕ}

theorem above_ones (hk : 1 ≤ k) (m : ℕ) : above k (ones m) = 0 := by
  unfold ones
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ,above,ih,not_lt.mpr hk]

private theorem indicator (x k : ℕ) :
    (if k < x+1 then 1 else 0 : ℕ) =
     (if k < x then 1 else 0) + (if x = k then 1 else 0) := by
  split_ifs <;> omega

theorem above_step (hH : 0 < H) (hk : 1 ≤ k) {w : Parts} (hw : Valid H w) :
    above k w + (if fstGap w = k then 1 else 0) =
      above k (advance w) + (if k < sndGap w then 1 else 0) := by
  match w with
  | [] => have := hw.1; simp at this; omega
  | [x] =>
    change above k [x] + (if x = k then 1 else 0) =
      above k (ones x) + (if k < x+1 then 1 else 0)
    rw [above_ones hk,above,above,indicator]
    omega
  | x::y::u =>
    change above k (x::y::u) + (if x = k then 1 else 0) =
      above k (u ++ (x+1)::ones (y-1)) + (if k < y then 1 else 0)
    rw [above,above,above_append,above,above_ones hk,indicator]
    omega

theorem frequencies (hH : 0 < H) (hk : 1 ≤ k) :
    let E := firstReturn H hH
    (∑ j ∈ range E, if fstGap (atTime H j) = k then 1 else 0) =
      ∑ j ∈ range E, if k < sndGap (atTime H j) then 1 else 0 := by
  intro E
  have total (t : ℕ) :
      (∑ j ∈ range t, if fstGap (atTime H j) = k then 1 else 0) =
      above k (atTime H t) + ∑ j ∈ range t, if k < sndGap (atTime H j) then 1 else 0 := by
    induction t with
    | zero => simp [above_ones hk]
    | succ t ih =>
      rw [sum_range_succ,sum_range_succ,time_succ]
      have := above_step hH hk (time_valid H t)
      omega
  have he := total E
  rw [show atTime H E = ones H from (return_spec hH).2,above_ones hk,zero_add] at he
  exact he

theorem gap_frequencies {hH : 0 < H} {a : ℕ → ℤ} (h : (form H hH).Run a) (hk : 1 ≤ k) :
    let E := firstReturn H hH
    (∑ j ∈ range E, if a (2*j+1)-a (2*j) = (k:ℤ) then 1 else 0) =
      ∑ j ∈ range E, if (k:ℤ) < a (2*j+1+1)-a (2*j+1) then 1 else 0 := by
  intro E
  simp only [(gap_pair h _).1,(gap_pair h _).2,Nat.cast_inj,Nat.cast_lt]
  exact frequencies hH hk

end Greedy.Orbit
