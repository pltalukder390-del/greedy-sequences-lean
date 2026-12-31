module

public import FollowUp.MixedSweep

/-!
# Induction from short paths to all terms
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Exact
open Finset Several

namespace Board

variable {B : Board} {a : ℕ → ℤ} {i p : ℕ}

structure Seed (B : Board) (a : ℕ → ℤ) : Prop where
  second : a 1=2
  third : a 2=4
  known : B.Walk a 25 25

theorem At.start (r : Pathway a) (v : B.Valid) (seed : B.Seed a) :
    B.At a (markP a 0) (B.node 0) := by
  have one := r.first
  have two := seed.second
  have four := seed.third
  have pen := (initial a).next (k:=1) (by decide) (by change a 1=a 0+↑(1:ℕ); omega)
  rw [At,v.base.2.2.2.2,show (16*B.start+1)/16=B.start by omega,
    show (16*B.start+1)%16=1 by omega,v.base.2.2.2.1]
  exact ⟨1,.base,pen,by change a 1+↑(1:ℕ)=a 0+a 1; omega,by change a 0+a 1<a 2; omega⟩

/-- A path up to a parent term certifies a path up to the corresponding
sum of two consecutive terms, which lies considerably farther out. -/
theorem extend (h : B.Walk a i p) (r : Pathway a) (v : B.Valid) (seed : B.Seed a) :
    ∃ j<B.size, B.parent j=p ∧ B.At a (markP a (i-1)) (B.node j) := by
  induction h with
  | base => exact ⟨0,v.base.1,v.base.2.1,At.start r v seed⟩
  | @step i p k q prev eq edge ih =>
    obtain ⟨j,hj,par,cur⟩ := ih
    obtain ⟨_,small,old⟩ := prev.last r v seed.second
    have pos := prev.positive
    rw [← par] at edge small old
    have step : markP a (i-1+1)=markP a (i-1)+↑(B.len (B.parent j)+k) := by
      unfold markP
      rw [Nat.sub_add_cancel pos]
      omega
    have done := cross v r hj cur edge step small
    rw [Nat.sub_add_cancel pos] at done
    exact done

/-- No infinite compatibility assumption on the finite graph is needed.
The coarse upper bound makes the parent sum cover the next term. -/
theorem all (r : Pathway a) (v : B.Valid) (seed : B.Seed a) (i : ℕ) (hi : 0<i) :
    ∃ p, B.Walk a i p := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases short : i+1≤25
    · exact seed.known.earlier hi short
    obtain ⟨p,path⟩ := ih (by omega)
    obtain ⟨j,_,_,q,h,_,_,upper⟩ := extend path r v seed
    have gap := first_row.2 a r i
    have growth := r.growth (i-1)
    have cover : a (i+1)≤markP a (i-1) := by
      unfold markP
      rw [Nat.sub_add_cancel (by omega)]
      omega
    have le := r.inc.lt_iff_lt.mp (cover.trans_lt upper)
    exact h.earlier hi (by omega)

theorem bounded (r : Pathway a) (v : B.Valid) (seed : B.Seed a) (i : ℕ) :
    a (i+1)-a i≤9 := by
  obtain ⟨p,h⟩ := all r v seed (i+1) (by omega)
  obtain ⟨_,hi,eq⟩ := h.last r v seed.second
  rw [Nat.add_sub_cancel] at eq
  omega

end Board

end Greedy.Mixed.Exact
