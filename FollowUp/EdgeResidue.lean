module

public import FollowUp.EdgePoint

/-!
# Three distinct residue classes furnished by consecutive progressions
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Edge
open Finset

namespace Params
variable (p : Params)

def residue (e : ℤ) := (p.v*(p.d+e))%p.s
def parent (x e : ℤ) := x + (p.v*(p.d+e))/p.s

theorem pieces (x e : ℤ) : p.mark x e=p.s*p.parent x e+p.residue e := by
  unfold mark parent residue
  have h := Int.emod_add_mul_ediv (p.v*(p.d+e)) p.s
  rw [mul_add p.s]
  omega

theorem separate {i j : ℤ} (edge : p.v=1 ∨ p.v=p.s-1) (l : i<j) (r : j<i+p.s) :
    p.residue i≠p.residue j := by
  intro e
  have z : p.s ∣ j-i := by
    have di := Int.emod_add_mul_ediv (p.v*(p.d+i)) p.s
    have dj := Int.emod_add_mul_ediv (p.v*(p.d+j)) p.s
    unfold residue at e
    rw [e] at di
    have g : p.s ∣ p.v*(j-i) := by
      refine ⟨p.v*(p.d+j)/p.s-p.v*(p.d+i)/p.s,?_⟩
      linarith
    rcases edge with f|f
    · simpa [f] using g
    rw [f,sub_mul,one_mul] at g
    exact (dvd_sub_right (dvd_mul_right p.s (j-i))).mp g
  have := Int.le_of_dvd (by omega : 0<j-i) z
  omega

theorem three (edge : p.v=1 ∨ p.v=p.s-1) (w : 3≤p.s) :
    p.residue 0≠p.residue 1 ∧ p.residue 0≠p.residue 2 ∧ p.residue 1≠p.residue 2 :=
  ⟨p.separate edge (by omega) (by omega),p.separate edge (by omega) (by omega),
    p.separate edge (by omega) (by omega)⟩

end Params

variable {p : Params} {a : ℕ → ℤ} {e x : ℤ}

theorem spot_of_mark (l : 0<x) (u : 0≤e) (m : Hole a (p.mark x e)) :
    Spot p a (p.parent x e) (p.residue e) := by
  have := p.base
  have := p.long
  have s : 0<p.s := by omega
  have t := Int.ediv_nonneg (mul_nonneg p.pos.le (show 0≤p.d+e by omega)) s.le
  rw [p.pieces] at m
  exact ⟨by unfold Params.parent; omega,Int.emod_nonneg _ s.ne',Int.emod_lt_of_pos _ s,m⟩

theorem Data.pair (h : Data p a) (l : 0<x) (u : 0≤e) (m : Hole a (p.mark x e))
    (n : Hole a (p.mark (x+1) e)) : Point p a (p.residue e) := by
  have b := p.base
  have g := spot_of_mark l u m
  have v := spot_of_mark (by omega : 0<x+1) u n
  by_cases f : Hole a (p.parent x e)
  · refine ⟨_,v,fun w => ?_⟩
    have eq : p.parent (x+1) e=p.parent x e+1 := by unfold Params.parent; omega
    have := h.far g.pos (by omega) f w
    omega
  exact ⟨_,g,f⟩

theorem Data.two (h : Data p a) (w : 3≤p.s) :
    Point p a (p.residue 0) ∧ Point p a (p.residue 1) := by
  have := p.first_bound
  have := p.long
  refine ⟨h.pair (x:=1) (by omega) (by omega) (h.line (by omega) (by omega))
    (h.line (by omega) (by omega)),?_⟩
  apply h.pair (x:=p.H-p.d) (by omega) (by omega)
  · simpa using h.first_shift (t:=0) le_rfl (by omega)
  exact h.first_shift (by omega) (by omega)

theorem Data.third (h : Data p a) (w : 3≤p.s) (t : p.s<p.d) : Point p a (p.residue 2) := by
  have := p.first_bound
  apply h.pair (x:=p.H-p.d+p.s-1) (by omega) (by omega)
  · simpa using h.second_shift w (t:=0) le_rfl (by omega) (by omega)
  exact h.second_shift w (by omega) (by omega) (by omega)

end Greedy.Lag.Edge
