module

public import FollowUp.BilateralContinuation
public import FollowUp.CenterExclusions

/-!
# Five more exclusions

If either half of the periodic extension is the modulo-three pattern,
periodicity propagates it throughout the run's tail. The distance-three
first form is then ruled out by the earlier rigidity theorem.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral
open Several Thirds Columns

variable {a : ℕ → ℤ} {b : ℤ → ℤ} {d e j : ℕ}

theorem fixed_half (s : Start e j b) (i : ℤ) (lo : 0 ≤ i) :
    b (i+2) = b i+3 := by
  have u := s.continue_right i.toNat
  have v := s.continue_right (i.toNat+2)
  rw [seq_two,← u,Nat.cast_add,Int.toNat_of_nonneg lo] at v
  exact v

namespace Extension

variable (p : Extension a b)
include p

theorem propagate (s : Start e j b) : ThirdStep b := by
  intro i
  obtain ⟨k,lo⟩ := p.large i
  have v := fixed_half s _ lo
  rw [add_right_comm i,p.move,p.move] at v
  omega

theorem propagate_back (s : Start e j (reflect b)) : ThirdStep b := by
  apply reverse_thirds
  intro i
  obtain ⟨k,lo⟩ := p.large i
  have v := fixed_half s _ lo
  unfold reflect at v ⊢
  rw [show -1-(i+p.h*(k:ℤ)+2)= -1-(i+2)-p.h*k by omega,
    show -1-(i+p.h*(k:ℤ))= -1-i-p.h*k by omega,p.back,p.back] at v
  omega

theorem periodic (h : Pair d e j a) (s : ThirdStep b) : PeriodThree a := by
  have law (i : ℕ) (le : p.u ≤ i) : a (i+2)=a i+3 := by
    have t := s (↑(i-p.u:ℕ))
    rw [show (↑(i-p.u:ℕ):ℤ)+2=↑(i-p.u+2:ℕ) by omega,p.later,p.later,
        show p.u+(i-p.u+2)=i+2 by omega,Nat.add_sub_of_le le] at t
    omega
  refine ⟨a (p.u+2),?_⟩
  intro x high
  constructor
  · rintro ⟨i,rfl⟩
    have := h.run.inc.le_iff_le.mp high
    exact ⟨i+2,law i (by omega)⟩
  rintro ⟨i,eq⟩
  have v : p.u+2 ≤ i := h.run.inc.le_iff_le.mp (by omega)
  have t := law (i-2) (by omega)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ i)] at t
  exact ⟨i-2,by omega⟩

end Extension

def extra : List Triple :=
  [(3,2,0),(3,2,2),(3,4,0),(3,4,2),(3,4,4)]

theorem force (p : Extension a b) (h : Pair 3 e j a) (r : (3,e,j) ∈ extra) :
    ThirdStep b := by
  have u := p.pattern h
  simp [extra] at r
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p.propagate (start_two u)
  · exact p.propagate_back (start_two (u.reverse (by decide)))
  · exact p.propagate (start_four u (by decide))
  · exact p.propagate (start_four u (by decide))
  exact p.propagate (start_four u (by decide))

theorem extra_nonperiodic (r : (d,e,j) ∈ extra) (h : Run (marks d []) (marks e [j]) a) :
    ¬ Trap.Eventual (fun n => Occurs a n) := by
  have l : d=3 ∧ 0 < e ∧ j ≤ e := by simp [extra] at r; omega
  obtain ⟨rfl,he,hj⟩ := l
  have q : Pair 3 e j a := ⟨by decide,he,hj,h⟩
  intro ev
  obtain ⟨b,⟨p⟩⟩ := q.extension ev
  have v := p.periodic q (force p q r)
  have u := (period_test h q.f q.g (marked_head ..) (marked_head ..) q.fs (by decide)
    q.gs.ge (Or.inl (by rw [q.gs]; decide))).mp v
  have no : (marks 3 []).d ≠ 1 := by decide
  exact no u.1.1

def exclusions := rejected ++ extra

set_option maxRecDepth 4096 in
theorem size : exclusions.length = 39 ∧ exclusions.Nodup ∧
    ∀ u ∈ exclusions, u ∈ grid23 ∧ keep23 u=false := by decide +kernel

theorem nonperiodic (r : (d,e,j) ∈ exclusions) (h : Run (marks d []) (marks e [j]) a) :
    ¬ Trap.Eventual (fun n => Occurs a n) := by
  rcases List.mem_append.mp r with t|t
  · exact Columns.nonperiodic t h
  exact extra_nonperiodic t h

end Greedy.Bilateral
