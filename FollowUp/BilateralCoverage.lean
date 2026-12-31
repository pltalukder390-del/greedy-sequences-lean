module

public import FollowUp.BilateralRules

/-!
# Every missing integer in the extension is covered

For an omitted x, move to x+6(n+1)C in the original run. An output
there can be moved back under either rule, because both slopes divide six.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral
open Several Thirds
namespace Extension

variable {a : ℕ → ℤ} {b : ℤ → ℤ} {d e j : ℕ} {x : ℤ} (p : Extension a b)
include p

theorem back (i : ℤ) (k : ℕ) : b (i-p.h*(k:ℤ)) = b i-p.c*k := by
  have q := p.move (i-p.h*(k:ℤ)) k
  rw [sub_add_cancel] at q
  omega

theorem high_miss (h : Pair d e j a) (miss : ¬ Appears b x)
    (k : ℕ) (hi : a p.u < x+p.c*((k:ℤ)+1)) : ¬ Occurs a (x+p.c*((k:ℤ)+1)) := by
  rintro ⟨i,eq⟩
  have late := h.run.inc.lt_iff_lt.mp (hi.trans_eq eq.symm)
  apply miss
  refine ⟨(↑(i-p.u:ℕ):ℤ)-p.h*k,?_⟩
  rw [p.back,p.later,Nat.add_sub_of_le late.le,eq]
  ring

theorem pullF (h : Pair d e j a) (k : ℕ)
    (hi : (marks d []).value a p.u < x+2*p.c*((k:ℤ)+1))
    (out : Output (marks d []) a (x+2*p.c*((k:ℤ)+1))) :
    ∃ i, leftSum d b i=x := by
  obtain ⟨i,eq⟩ := out
  have late := (h.f.ordered h.run.inc).lt_iff_lt.mp (hi.trans_eq eq.symm)
  let t : ℤ := (i-p.u:ℕ)
  have v := p.matchF h t (by unfold t; omega)
  rw [show p.u+t.toNat=i by unfold t; omega,eq] at v
  refine ⟨t-p.h*k,?_⟩
  have w := p.moveF d (t-p.h*k) k
  rw [sub_add_cancel] at w
  linarith only [v,w]

theorem pullG (h : Pair d e j a) (k : ℕ)
    (hi : (marks e [j]).value a p.u < x+3*p.c*((k:ℤ)+1))
    (out : Output (marks e [j]) a (x+3*p.c*((k:ℤ)+1))) :
    ∃ i, rightSum e j b i=x := by
  obtain ⟨i,eq⟩ := out
  have late := (h.g.ordered h.run.inc).lt_iff_lt.mp (hi.trans_eq eq.symm)
  let t : ℤ := (i-p.u:ℕ)
  have v := p.matchG h t (by unfold t; omega)
  rw [show p.u+t.toNat=i by unfold t; omega,eq] at v
  refine ⟨t-p.h*k,?_⟩
  have w := p.moveG e j (t-p.h*k) k
  rw [sub_add_cancel] at w
  linarith only [v,w]

theorem pattern (h : Pair d e j a) : Pattern d e j b := by
  refine ⟨p.up h.run,p.left,p.right,p.gap (h.run.gap_four h.f h.g h.gs.ge),
    p.avoidF h,p.avoidG h,?_⟩
  intro x miss
  let B := max (a p.u) (max ((marks d []).value a p.u) ((marks e [j]).value a p.u))
  obtain ⟨n,ln⟩ := p.long (B-x)
  let y := x+6*p.c*((n:ℤ)+1)
  have high : B < y := by
    unfold y
    have := p.cp
    have := mul_nonneg this.le (Int.natCast_nonneg n)
    linarith
  have u : a p.u < y := (le_max_left ..).trans_lt high
  have no : ¬ Occurs a y := by
    have r : y=x+p.c*(↑(6*n+5:ℕ)+1:ℤ) := by unfold y; push_cast; ring
    rw [r] at u ⊢
    exact p.high_miss h miss _ u
  rcases h.run.cover h.f h.g ((h.run.pos _).trans u) no with f|g
  · have t : (marks d []).value a p.u < y :=
      ((le_max_left ..).trans (le_max_right ..)).trans_lt high
    have r : y=x+2*p.c*(↑(3*n+2:ℕ)+1:ℤ) := by unfold y; push_cast; ring
    rw [r] at t f
    exact Or.inl (p.pullF h (3*n+2) t f)
  have t : (marks e [j]).value a p.u < y :=
    ((le_max_right ..).trans (le_max_right ..)).trans_lt high
  have r : y=x+3*p.c*(↑(2*n+1:ℕ)+1:ℤ) := by unfold y; push_cast; ring
  rw [r] at t g
  exact Or.inr (p.pullG h (2*n+1) t g)

end Extension
end Greedy.Bilateral
