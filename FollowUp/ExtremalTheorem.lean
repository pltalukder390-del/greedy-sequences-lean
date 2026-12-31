module

public import FollowUp.ExtremalGreedy

/-!
# Greedy choice attains the extremal count on every prefix
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Extremal
open Finset

variable {w : Window} {a b : ℕ → ℤ} {x N : ℕ}

theorem GreedyRun.complete (p : GreedyRun w a) : Complete w a := by
  refine ⟨p.toOrdered,fun z pos => ?_⟩
  constructor
  · intro missing
    by_contra no
    let k := rank a z.toNat
    have gt : z < a k := by
      have := p.toOrdered.at_rank z.toNat
      unfold k
      omega
    have start : a 0 < z := lt_of_le_of_ne (by rw [p.first]; omega)
      (fun e => missing ⟨0,e⟩)
    have h : 0 < k := p.inc.lt_iff_lt.mp (start.trans gt)
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have low : a i ≤ z := by
      have := p.toOrdered.lt_rank.mp (show i < rank a z.toNat by change i < k; omega)
      omega
    have t := p.least i z (low.lt_of_ne (fun e => missing ⟨i,e⟩))
      (fun j _ e => no ⟨j,e⟩)
    rw [hi] at gt
    exact gt.not_ge t
  rintro ⟨j,rfl⟩ ⟨i,e⟩
  have gt := p.inc.lt_iff_lt.mp ((w.later p.toOrdered j).trans_eq e.symm)
  cases i with
  | zero => omega
  | succ i => exact p.avoids i j (by omega) e.symm

theorem Window.complete (w : Window) : Complete w w.seq := w.greedy.complete

theorem Window.unique (w : Window) : ∃! a, GreedyRun w a :=
  ⟨w.seq,w.greedy,fun _ q => q.complete.unique w.complete⟩

theorem Window.maximum (w : Window) (N : ℕ) :
    IsGreatest {m : ℕ | ∃ a, Valid w a N ∧ rank a N=m} (rank w.seq N) := by
  refine ⟨⟨w.seq,w.complete.valid N,rfl⟩,?_⟩
  rintro _ ⟨a,p,rfl⟩
  exact (optimal p w.complete le_rfl).1

theorem Window.interlace (w : Window) (p : Valid w a N) {n : ℕ} (le : a n ≤ N) :
    w.seq n ≤ a n ∧ a n ≤ w.seq (n+(exceptions w a (a n).toNat).card) :=
  interlacing p w.complete le

theorem Window.rank_bound (w : Window) (p : Valid w a N) (le : x ≤ N) :
    rank a x ≤ rank w.seq x ∧
    rank w.seq x - rank a x ≤ (exceptions w a x).card := by
  have := optimal p w.complete le
  omega

end Greedy.Extremal
