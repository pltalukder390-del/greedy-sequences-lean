module

public import FollowUp.ShapeMinimal

/-!
# The patterns before the first window and inside an empty window
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

namespace Shape
variable (p : Shape)

def span : ℤ := p.d+p.E

theorem width : p.d ≤ p.span ∧ p.span ≤ p.d+1 ∧ p.span < p.s := by
  have := p.extent
  unfold B at this
  unfold span
  unfold E at *
  split <;> omega

theorem next_width : (p.gateQ ∨ p.gateN) → p.span=p.d+1 := by
  have := p.vpos
  unfold gateQ gateN span E
  split <;> omega

theorem last_left : p.gateN → ¬p.gateP := by
  have := p.dsmall
  unfold gateP gateN
  omega

end Shape

def blank : Code := ⟨false,false,false,false,false,false,false⟩

noncomputable def early (p : Shape) : Code :=
  ⟨false,false,false,false,false,yes p.gateQ,false⟩

noncomputable def calm (p : Shape) : Code :=
  ⟨false,false,false,true,false,yes p.gateQ,false⟩

noncomputable def pulse (p : Shape) (g : ℤ) : Code :=
  ⟨false,yes (g=p.A),yes (p.gateP ∧ g<p.d),yes (g=p.d+1),
    yes (p.gateM ∧ 1≤g ∧ g≤p.d),yes (p.gateQ ∧ g=0),yes (p.gateN ∧ 2≤g)⟩

variable {p : Shape} {a : ℕ → ℤ} {n x g : ℤ}

theorem Realizes.small (h : Realizes p a) (pn : 0<n) (e : n≤p.A) :
    raw p a n=if n=p.A then early p else blank := by
  have := p.tight
  have := p.dsmall
  have := p.first_lower
  have g := p.base
  have nh := h.before pn (by omega)
  have pr : ¬ Shifted p a (n-p.A-1) := fun l => by have := l.1; omega
  have c : ¬ Clear p a (n-p.A) := fun l => by have := l.1; omega
  have m : ¬ Shifted p a (n-p.A) := fun l => by have := l.1; omega
  have r : ¬ Shifted p a (n-p.A+1) := by
    rintro ⟨_,y,l,u,b⟩
    exact h.before (by omega) (by omega) b
  split
  next eq =>
    have nc : Clear p a (n-p.A+1) := by
      refine ⟨by omega,?_⟩
      rintro ⟨y,l,u,b⟩
      exact h.before (by omega) (by omega) b
    simp [raw,early,nh,pr,c,m,r,nc]
  next eq =>
    have nc : ¬ Clear p a (n-p.A+1) := fun l => by have := l.1; omega
    simp [raw,blank,nh,pr,c,m,r,nc]

theorem dry (pos : 0<n-p.A) (e : ¬Any a (n-p.A) (n-p.A+p.span)) :
    raw p a n=calm p := by
  let x := n-p.A
  have eq : x=n-p.A := rfl
  have := p.width
  have := p.first
  have := p.tight
  have nh : ¬ Hole a n := fun b => e ⟨_,by omega,by omega,b⟩
  have pr : ¬ Shifted p a (x-1) := by
    rintro ⟨_,y,l,u,b⟩
    exact e ⟨_,by omega,by omega,b⟩
  have c : Clear p a x := by
    refine ⟨pos,?_⟩
    rintro ⟨y,l,u,b⟩
    exact e ⟨_,by omega,by omega,b⟩
  have m : ¬ Shifted p a x := by
    rintro ⟨_,y,l,u,b⟩
    exact e ⟨_,by omega,by omega,b⟩
  have nc : p.gateQ → Clear p a (x+1) := by
    intro q
    have := p.next_width (Or.inl q)
    refine ⟨by omega,?_⟩
    rintro ⟨y,l,u,b⟩
    exact e ⟨_,by omega,by omega,b⟩
  have r : ¬ (p.gateN ∧ Shifted p a (x+1)) := by
    rintro ⟨q,_,y,l,u,b⟩
    have := p.next_width (Or.inr q)
    exact e ⟨_,by omega,by omega,b⟩
  have t : (p.gateQ ∧ Clear p a (x+1)) ↔ p.gateQ := ⟨And.left,fun q => ⟨q,nc q⟩⟩
  simp [raw,calm,← eq,nh,pr,c,m,r,t]

end Greedy.Lag.Below
