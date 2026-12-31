module

public import FollowUp.MixedSum

/-!
# Outward sum-one rules give an infinite greedy sequence
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed
open Finset Several

structure Outward (Q : Form) : Prop where
  wide : 0<Q.d
  unit : Q.slope=1
  first : Q.c 0<0
  nonpos : ∀ j<Q.d, pref Q j≤0

variable {F Q : Form} {a : ℕ → ℤ} {x : ℤ} {n k : ℕ}

theorem Outward.above (q : Outward Q) (inc : StrictMono a)
    (eq : k+Q.d=n+1) (lo : a n<x) : x<Q.trial a k x := by
  rw [trial q.unit q.wide eq]
  have hd := q.wide
  have id : pref Q (Q.d-1)+Q.last=1 := by
    unfold pref
    rw [Nat.sub_add_cancel hd]
    exact q.unit
  have z := q.nonpos (Q.d-1) (by omega)
  have pos (j : ℕ) : 0<diff a (k+j) :=
    sub_pos.mpr (inc (by omega))
  by_cases short : Q.d=1
  · have cf := q.first
    rw [short,Nat.sub_self,pref,show (0:ℕ)+1=1 by rfl,sum_range_one] at id
    have := mul_lt_mul_of_pos_right (show 1<Q.last by omega) (sub_pos.mpr lo)
    simp only [loadSum,short,Nat.sub_self,range_zero,sum_empty]
    linarith
  have neg : loadSum Q a k (Q.d-1)<0 := by
    refine sum_neg' (fun j hj => mul_nonpos_of_nonpos_of_nonneg
      (q.nonpos j (by have := mem_range.mp hj; omega)) (pos j).le) ?_
    refine ⟨0,mem_range.mpr (by omega),mul_neg_of_neg_of_pos ?_ (pos 0)⟩
    simpa [pref] using q.first
  have := mul_le_mul_of_nonneg_right (show 1≤Q.last by omega) (sub_nonneg.mpr lo.le)
  linarith

theorem Outward.allowed (q : Outward Q) (inc : StrictMono a) (lo : a n<x) :
    Allowed Q a (n+1) x ↔ Fresh Q a (n+1) x := by
  constructor
  · intro ok j hj
    exact (ok (n+1-Q.d) (by omega)).1 j (by omega)
  intro ok k eq
  have hi := q.above inc eq lo
  refine ⟨fun j hj => ok j (by omega),hi.ne',?_⟩
  intro j hj
  exact ((inc.monotone (show j≤n by omega)).trans_lt (lo.trans hi)).ne'

theorem exists_run (p : Forward F) (q : Outward Q) :
    Run F Q (Several.sequence F Q) := by
  let a := Several.sequence F Q
  have first : a 0=1 := by unfold a Several.sequence; rw [Nat.strongRec_eq]; rfl
  have inc : StrictMono a := strictMono_nat_of_lt_succ fun i => (sequence_step F Q i).1
  have pos (i : ℕ) : 0<a i := (show 0<a 0 by omega).trans_le (inc.monotone (Nat.zero_le i))
  refine ⟨first,inc,?_,?_⟩
  · intro n hn
    obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
    have s := sequence_step F Q i
    exact ⟨(p.allowed inc pos s.1).mpr s.2.1,(q.allowed inc s.1).mpr s.2.2.1⟩
  intro i x lo u v
  exact (sequence_step F Q i).2.2.2 x lo ((p.allowed inc pos lo).mp u)
    ((q.allowed inc lo).mp v)

end Greedy.Mixed
