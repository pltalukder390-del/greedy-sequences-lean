module

public import FollowUp.AscentHead

/-!
# An isolated top offset on the putative bounded branch
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

structure Lead (s d h : ℕ) (b a : ℕ → ℕ) (I r t : ℕ) : Prop where
  run : Run s d h b a
  size : 3 ≤ s
  origin : a 0 = h
  pos : 0 < h
  top : r < s
  high : b r = d
  next : t < s
  other : t ≠ r
  second : ∀ v < s, v ≠ r → visit s b I t ≤ visit s b I v
  lower : b t < d
  height : d+b t+(s-2) ≤ I
  first : holes s b a 0 = h+I+1
  beginRun : Block a 0 I

variable {s d h r t I : ℕ} {a b : ℕ → ℕ}

theorem Run.get_lead (p : Run s d h b a) (o : a 0 = h) (pos : 0 < h)
    (sz : 3 ≤ s) (top : r < s) (high : b r = d) (bd : Bounded a) :
    ∃ I t, Lead s d h b a I r t := by
  obtain ⟨I,lo,eq,bl⟩ := p.first_index o pos
  obtain ⟨t,m,n,v⟩ := other_min p.size r (visit s b I)
  have w := two_weight top m n b
  have ht : d+b t+(s-2) ≤ I := by omega
  refine ⟨I,t,p,sz,o,pos,top,high,m,n,v,?_,ht,eq,bl⟩
  by_contra! bad
  have := critical_upper p.size d
  exact p.unbounded (p.initial_escape o (by omega)) bd

theorem Lead.early (u : Lead s d h b a I r t) :
    visit s b I r < visit s b I t := by
  have := u.height
  have := u.lower
  have := u.high
  exact visit_order u.top (by omega) (by omega)

theorem Lead.left (u : Lead s d h b a I r t) : d < I := by
  have := u.height
  have := u.size
  omega

theorem Lead.head_end (u : Lead s d h b a I r t) :
    holes s b a 0 = a I+1 := by
  have t0 := u.beginRun I le_rfl
  rw [Nat.zero_add,u.origin] at t0
  rw [t0,u.first]

theorem Lead.bound (u : Lead s d h b a I r t) (bd : Bounded a)
    {k : ℕ} (l : I ≤ k) : gap a k ≤ critical s d := by
  have := u.run.inc (show 0 < k by have := u.left; omega)
  exact u.run.bounded_iff.mp bd k (by rwa [← u.origin])

end Greedy.Stair
