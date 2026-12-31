module

public import FollowUp.InterlaceSums
public import FollowUp.WeightedLengths
public import FollowUp.SuccessiveCrossing

/-!
# An adjacent pair and a second consecutive sum

Write the longer length as r+1. At an oriented crossing the r shared
terms have positive sum. Between the two outermost inputs there is
exactly one output of the long rule.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.LongPair
open Several Successive Weighted

def adjacent (b : ℤ → ℤ) (i : ℤ) := b i+b (i+1)

structure Plane (r : ℕ) (b : ℤ → ℤ) : Prop where
  size : 2 ≤ r
  inc : StrictMono b
  avoid : ∀ i j, adjacent b i ≠ b j
  avoid' : ∀ i j, win (r+1) b i ≠ b j
  cover : ∀ x, ¬ Selected b x → (∃ i, adjacent b i=x) ∨ Generated (r+1) b x

structure Ridge (r : ℕ) (b : ℤ → ℤ) (k : ℤ) : Prop extends Plane r b where
  low : win (r+1) b k ≤ 0
  pos : 0 < win r b (k+1)

variable {b : ℤ → ℤ} {a : ℕ → ℤ} {r : ℕ} {k t x : ℤ}

theorem short_at (b : ℤ → ℤ) (i : ℤ) : At (consecutive 2) b i = adjacent b i := by
  simp [At,consecutive,Thirds.score,adjacent]

theorem long_at (r : ℕ) (b : ℤ → ℤ) (i : ℤ) :
    At (consecutive (r+1)) b i = win (r+1) b i :=
  full_score (Nat.succ_pos r) _

theorem of_eventual (hr : 2 ≤ r) (h : Run (consecutive 2) (consecutive (r+1)) a)
    (ev : Trap.Eventual (fun n => Occurs a n)) : ∃ b, Plane r b := by
  obtain ⟨b,⟨p⟩⟩ := lift_tail h ev
  have q := p.line (is_rule (by decide)) (is_rule (by omega)) h
  refine ⟨b,hr,q.inc,?_,?_,?_⟩
  · intro i j
    rw [← short_at]
    exact q.avoid i j
  · intro i j
    rw [← long_at]
    exact q.avoid' i j
  intro x no
  rcases q.cover x no with ⟨i,v⟩|⟨i,v⟩
  · exact Or.inl ⟨i,by rwa [← short_at]⟩
  exact Or.inr ⟨i,by rwa [← long_at]⟩

theorem adj_mirror (b : ℤ → ℤ) (k : ℤ) : adjacent (rev b) k = -adjacent b (-k-1) := by
  simp only [adjacent,rev,sub_add_cancel,show -(k+1)= -k-1 by omega]
  omega

namespace Plane
variable (p : Plane r b)
include p

theorem zero : ¬ Selected b 0 := by
  rintro ⟨i,v⟩
  exact p.avoid i (i+1) (by rw [adjacent,v,zero_add])

theorem origin : ∃ t, b t < 0 ∧ 0 < b (t+1) := by
  obtain ⟨i,l,h⟩ := straddle p.inc 0
  exact ⟨i,lt_of_le_of_ne l (fun eq => p.zero ⟨i,eq⟩),h⟩

theorem reverse : Plane r (rev b) := by
  refine ⟨p.size,fun i j lt => neg_lt_neg (p.inc (by omega)),?_,?_,?_⟩
  · intro i j
    rw [adj_mirror,rev,Ne,neg_inj]
    exact p.avoid _ _
  · intro i j
    rw [mirror,rev,Ne,neg_inj]
    exact p.avoid' _ _
  intro y no
  have miss : ¬ Selected b (-y) := by
    rintro ⟨i,h⟩
    exact no ⟨-i,by simp [rev,h]⟩
  rcases p.cover _ miss with ⟨i,h⟩|⟨i,h⟩
  · exact Or.inl ⟨-i-1,by rw [adj_mirror,show -(-i-1)-1=i by omega,h,neg_neg]⟩
  exact Or.inr ⟨-i-r,by rw [mirror,show 1-(-i-r)-↑(r+1:ℕ)=i by omega,h,neg_neg]⟩

theorem orient : ∃ c k, Ridge r c k := by
  obtain ⟨i,l,h⟩ := straddle (ordered p.inc (show 0 < r+1 by omega)) 0
  have nz : win r b (i+1) ≠ 0 := by
    intro v
    exact p.avoid' i i (by rw [win_first,v,add_zero])
  rcases lt_or_gt_of_ne nz with u|u
  · refine ⟨rev b,-i-r-1,p.reverse,?_,?_⟩
    · rw [mirror,show 1-(-i-r-1)-↑(r+1:ℕ)=i+1 by omega]
      omega
    rw [mirror,show 1-(-i-r-1+1)-r=i+1 by omega]
    omega
  exact ⟨b,i,p,l,u⟩

end Plane

namespace Ridge
variable (p : Ridge r b k)
include p

theorem left : b k < 0 := by
  have h := p.low
  rw [win_first] at h
  have := p.pos
  omega

theorem right : 0 < b (k+r) := by
  have h := last_pos p.inc p.pos
  rwa [show k+1+r-1=k+r by omega] at h

theorem preceding : win (r+1) b (k-1) < b k := by
  have h := slide (r+1) b (k-1)
  rw [sub_add_cancel,show k-1+↑(r+1:ℕ)=k+r by omega] at h
  have := p.inc (show k-1 < k by omega)
  have := p.low
  have := p.right
  omega

theorem next : b (k+r+1) < win (r+1) b (k+1) := by
  rw [win_last,show k+1+r=k+r+1 by omega]
  have := p.pos
  omega

theorem inside (lo : b k < x) (hi : x ≤ b (k+r+1)) (src : Generated (r+1) b x) :
    x=win (r+1) b k := by
  obtain ⟨i,h⟩ := src
  have up := ordered p.inc (show 0 < r+1 by omega)
  have v := up.lt_iff_lt.mp (p.preceding.trans (lo.trans_eq h.symm))
  have w := up.lt_iff_lt.mp ((h.trans_le hi).trans_lt p.next)
  rw [show k=i by omega,h]

end Ridge
end Greedy.LongPair
