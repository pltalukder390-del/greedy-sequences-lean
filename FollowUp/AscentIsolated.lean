module

public import FollowUp.AscentMiddle

/-!
# An isolated gap forces the final contradiction for three offsets
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {d h r t I k m j v l : ℕ} {a b : ℕ → ℕ}

theorem Isolated.unit (w : Isolated a j m) (u : Lead 3 d h b a I r t)
    (sv : v < 3) (vr : v ≠ r) (vt : v ≠ t)
    (lo : d ≤ j) (ord : visit 3 b j t < visit 3 b j v)
    (far : visit 3 b j v < visit 3 b j r+3*m)
    (e : visit 3 b j r < l) (g : l < visit 3 b j t) :
    gap (holes 3 b a) l = 1 := by
  obtain ⟨i,x,sx,bi,eq,src⟩ := u.run.visit_back l
  have f := visit_three x ((u.run.bound x sx).trans lo) bi
  rw [src]
  apply w.2.2
  all_goals rcases u.cover_three sv vr vt sx with h0|h0|h0 <;> subst x <;> omega

theorem Lead.short_wall (u : Lead 3 d h b a I r t) (bd : Bounded a)
    (x : Block (holes 3 b a) l m) : m+2 ≤ critical 3 d := by
  have q := u.left
  have a1 : a 1 = h+1 := by simpa [u.origin] using u.beginRun 1 (by omega)
  have a0 := u.origin
  have first := u.first
  have h0 := u.run.partition.rise.monotone (Nat.zero_le l)
  obtain ⟨i,_,hi,sz⟩ := u.run.partition.swap.around x (by omega) (by omega)
  have hi' := u.run.inc.lt_iff_lt.mp (show a 1 < a (i+1) by omega)
  have wi := u.run.inc.monotone (show 1 ≤ i by omega)
  exact sz.trans (u.run.bounded_iff.mp bd _ (by omega))

theorem Run.three (p : Run 3 d h b a) (o : a 0 = h) (pos : 0 < h)
    (top : r < 3) (high : b r = d) : ¬Bounded a := by
  intro bd
  obtain ⟨I,t,u⟩ := p.get_lead o pos (by decide) top high bd
  obtain ⟨k,m,y⟩ := u.last_top
  obtain ⟨j,w⟩ := y.isolate u bd
  obtain ⟨sz,wide⟩ := y.size_three u bd
  obtain ⟨v,sv,vr,vt,z,lt⟩ := u.third
  have big := w.1
  have low : d ≤ j := by omega
  obtain ⟨room,ord,far,_⟩ := u.three_order sv z lt sz wide low
  have bl : Block (holes 3 b a) (visit 3 b j r+1) (visit 3 b j t-(visit 3 b j r+1)) := by
    apply Block.of_steps p.partition.rise
    intro i e
    exact w.unit u sv vr vt low ord far (by omega) (by omega)
  have f := u.short_wall bd bl
  omega

end Greedy.Stair
