module

public import FollowUp.ShapeThree
public import FollowUp.LagMinimal

/-!
# Prefix collisions persist throughout every suffix block
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

variable {p : Shape} {a : ℕ → ℤ} {x y r i : ℤ} {b : ℕ} {σ : Type} {D : DFA (Fin b) σ}

/-- Some choices of representations take the automaton to the same state. -/
def Meet (D : DFA (Fin b) σ) (x y : ℤ) :=
  ∃ u v, (readDigits u : ℤ)=x ∧ (readDigits v : ℤ)=y ∧ D.eval u = D.eval v

theorem Meet.holes (h : Meet D x y) (v : Reads D a) : Hole a x ↔ Hole a y := by
  obtain ⟨u,w,rfl,rfl,e⟩ := h
  unfold Hole
  rw [←v,←v,DFA.mem_accepts,DFA.mem_accepts,e]

theorem Meet.step (h : Meet D x y) (l : 0≤i) (r : i<b) :
    Meet D (b*x+i) (b*y+i) := by
  obtain ⟨u,w,rfl,rfl,e⟩ := h
  let z : Fin b := ⟨i.toNat,by omega⟩
  have Z : (z.val : ℤ)=i := Int.toNat_of_nonneg l
  refine ⟨u++[z],w++[z],?_,?_,by rw [DFA.eval_append_singleton,DFA.eval_append_singleton,e]⟩
  all_goals rw [readDigits_append,Nat.cast_add,Nat.cast_mul,Z]

def Block (D : DFA (Fin b) σ) (x y r : ℤ) :=
  ∀ i : ℤ, 0≤i → i<r → Meet D (x+i) (y+i)

theorem Block.obs (g : Block D x y r) (v : Reads D a) : Same a x y 0 r :=
  fun i l u => (g i l u).holes v

theorem Block.down (g : Block D x y r) (l : (b:ℤ)=p.s) :
    Block D (p.s*x) (p.s*y) (p.s*r) := by
  intro j lo hi
  have ps : 0 < p.s := by have := p.base; omega
  have m := Int.emod_nonneg j ps.ne'
  have n := Int.emod_lt_of_pos j ps
  have u := Int.emod_add_mul_ediv j p.s
  rw [add_comm] at u
  have t : j/p.s<r := by
    by_contra! bad
    have := mul_le_mul_of_nonneg_left bad ps.le
    omega
  have e := (g (j/p.s) (Int.ediv_nonneg lo ps.le) t).step m (by omega)
  rw [l,mul_add,mul_add,add_assoc,add_assoc,u] at e
  exact e

theorem Meet.see (g : Meet D x y) (l : (b:ℤ)=p.s) (v : Reads D a) : See p a x y := by
  have f : Block D (p.s*x) (p.s*y) p.s := by
    intro j lo hi
    have := g.step lo (show j<b by omega)
    rwa [l] at this
  exact ⟨g.holes v,f.obs v,(f.down l).obs v,((f.down l).down l).obs v⟩

end Greedy.Lag.Below
