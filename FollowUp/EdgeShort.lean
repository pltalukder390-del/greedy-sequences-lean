module

public import FollowUp.ShapeSpectrum

/-!
# Closed evaluations with adjacent terms or a coefficient equal to one
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Edge
open Finset

open Below

theorem unit_size {u v : ℕ} (hu : 0<u) (hv : 0<v) :
    size u v 1 = if u=v then 3 else 4 := by
  have w := eval_size (s:=u+v) (v:=v) (d:=1) (a:=0) (r:=v)
    (by omega) (by omega) (by omega) (by simp)
  rw [show u+v-v=u by omega] at w
  rw [w]
  simp only [count,Nat.cast_one,Nat.cast_add,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not,ite_true,true_and]
  repeat' first | omega | split

theorem right_size {u d : ℕ} (hu : 2≤u) (hd : 0<d) (l : d≤u) : size u 1 d=4 := by
  have w := eval_size (s:=u+1) (v:=1) (d:=d) (a:=0) (r:=d)
    (by omega) (by omega) (by omega) (by simp)
  rw [show u+1-1=u by omega] at w
  rw [w]
  simp only [count,Nat.cast_one,Nat.cast_add,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not,ite_true,true_and]
  repeat' first | omega | split

theorem left_size {v d : ℕ} (h : 2≤d) (l : d≤v) :
    size 1 v d = if d<v then 5 else if d=2 then 6 else 7 := by
  have w := eval_size (s:=1+v) (v:=v) (d:=d) (a:=(d:ℤ)-1) (r:=v)
    (by omega) (by omega) (by omega) (by push_cast; ring)
  rw [show 1+v-v=1 by omega] at w
  rw [w]
  simp only [count,Nat.cast_one,Nat.cast_add,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not]
  repeat' first | omega | split

end Greedy.Lag.Edge
