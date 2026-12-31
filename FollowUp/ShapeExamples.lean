module

public import FollowUp.ShapeThreeIff

/-!
# Uniform witnesses at every admissible base
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

def Present (s k : ℕ) := ∃ v d : ℕ, 0<v ∧ v<s ∧ 0<d ∧ d<s ∧ size (s-v) v d=k

theorem present3 {s : ℕ} (lo : 2≤s) : Present s 3 ↔ s%2=0 := by
  constructor
  · rintro ⟨v,d,hv,vs,_,_,w⟩
    have := (three_iff (by omega : 0<s-v) hv).mp w
    omega
  intro eq
  exact ⟨s/2,1,by omega,by omega,by omega,by omega,
    (three_iff (by omega) (by omega)).mpr ⟨rfl,by omega⟩⟩

theorem present4 {s : ℕ} (lo : 3≤s) : Present s 4 := by
  refine ⟨1,1,by omega,by omega,by omega,by omega,?_⟩
  rw [eval_size (a:=0) (r:=1) (by omega) (by omega) (by omega) (by simp)]
  simp only [count,ite_true,true_and,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  repeat' first | omega | split

theorem present5 {s : ℕ} (lo : 4≤s) : Present s 5 := by
  refine ⟨s-1,2,by omega,by omega,by omega,by omega,?_⟩
  rw [eval_size (a:=1) (r:=s-1) (by omega) (by omega) (by omega) (by push_cast [show 1≤s by omega]; ring)]
  simp only [count,ite_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  repeat' first | omega | split

theorem present6 {s : ℕ} (lo : 3≤s) : Present s 6 := by
  refine ⟨2,(s+1)/2,by omega,by omega,by omega,by omega,?_⟩
  rw [eval_size (a:=1) (r:=2*(((s+1)/2:ℕ):ℤ)-s+1) (by omega) (by omega) (by omega) (by push_cast; ring)]
  simp only [count,ite_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  repeat' first | omega | split

theorem present7 {s : ℕ} (lo : 4≤s) : Present s 7 := by
  refine ⟨2,s-1,by omega,by omega,by omega,by omega,?_⟩
  rw [eval_size (a:=1) (r:=s-1) (by omega) (by omega) (by omega) (by push_cast [show 1≤s by omega]; ring)]
  simp only [count,ite_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  repeat' first | omega | split

theorem present8 {s : ℕ} (lo : 8≤s) : Present s 8 := by
  refine ⟨3,s-3,by omega,by omega,by omega,by omega,?_⟩
  rw [eval_size (a:=2) (r:=s-7) (by omega) (by omega) (by omega) (by push_cast [show 3≤s by omega]; ring)]
  simp only [count,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  repeat' first | omega | split

theorem present9 {s : ℕ} (lo : 6≤s) : Present s 9 := by
  refine ⟨s-2,(s+1)/2,by omega,by omega,by omega,by omega,?_⟩
  rw [eval_size (a:=(((s+1)/2:ℕ):ℤ)-1) (r:=s-1-(((s+1)/2:ℕ):ℤ)) (by omega) (by omega) (by omega) (by push_cast [show 2≤s by omega]; ring)]
  simp only [count,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  repeat' first | omega | split

end Greedy.Lag.Below
