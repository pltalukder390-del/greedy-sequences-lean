module

public import FollowUp.AscentBridge

/-!
# The middle and last copies create an isolated gap
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {d h r t I k m j v : ℕ} {a b : ℕ → ℕ}

theorem visit_three (v : ℕ) (l : b v ≤ k) (w : b v ≤ j) :
    visit 3 b j v+3*k = visit 3 b k v+3*j := by
  unfold visit
  omega

theorem Lead.cover_three (u : Lead 3 d h b a I r t) (sv : v < 3) (vr : v ≠ r)
    (vt : v ≠ t) (sj : j < 3) : j = r ∨ j = t ∨ j = v := by
  have := u.other
  have := u.top
  have := u.next
  omega

theorem Climb.secondary (w : Climb 3 b a I r t k m) (u : Lead 3 d h b a I r t)
    (sv : v < 3) (vr : v ≠ r) (vt : v ≠ t)
    (ord : visit 3 b k r < visit 3 b k t)
    (far : visit 3 b k v < visit 3 b k r+3*m)
    (near : visit 3 b k v < visit 3 b k t+3*(b t+1))
    (l : visit 3 b k t < j) (g : j < visit 3 b k v) :
    gap (holes 3 b a) j = 1 := by
  obtain ⟨i,x,sx,bi,eq,src⟩ := u.run.visit_back j
  have f := visit_three x ((u.run.bound x sx).trans (w.above u).le) bi
  rw [src]
  have right := (w.after u).2
  rcases u.cover_three sv vr vt sx with h0|h0|h0 <;> subst x
  · exact right i (by omega) (by omega)
  · exact right i (by omega) (by omega)
  exact w.preceding i (by omega) (by omega)

theorem LastTop.isolate (w : LastTop 3 b a I r t k m) (u : Lead 3 d h b a I r t)
    (bd : Bounded a) : ∃ j, Isolated a j m := by
  obtain ⟨v,sv,vr,vt,z,l⟩ := u.third
  obtain ⟨sz,wide⟩ := w.size_three u bd
  have above := w.1.above u
  obtain ⟨ll,g,far,near⟩ := u.three_order sv z l sz wide above.le
  have pos := critical_le (by decide : 2 ≤ 3) (d := d)
  have first := u.first
  have q := u.run.partition.rise.monotone (Nat.zero_le (visit 3 b k t))
  have gt : visit 3 b k r < visit 3 b k t := by omega
  apply u.run.partition.bridge (by omega) (by omega) g
  · exact (u.run.visit_gap u.next ((u.run.bound _ u.next).trans above.le)).trans w.1.value
  · exact (u.run.visit_gap sv ((u.run.bound _ sv).trans above.le)).trans w.1.value
  exact fun _ e f => w.1.secondary u sv vr vt gt far near e f

end Greedy.Stair
