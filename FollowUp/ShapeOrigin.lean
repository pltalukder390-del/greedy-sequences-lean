module

public import FollowUp.ShapeStep

/-!
# When the state of a missing number can absorb the initial state
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

def quiet : Code := ⟨false,false,false,true,false,false,false⟩

variable {p : Shape} {a : ℕ → ℤ} {n m j : ℤ}

theorem Shape.gates (p : Shape) (g : p.shared) :
    p.gateP ∧ p.gateM ∧ ¬p.gateQ ∧ ¬p.gateN ∧ p.E=0 ∧ p.B=p.d := by
  obtain ⟨x,y⟩ := g
  have hi : ¬ p.R<p.d := fun h => by have := p.carry h; omega
  have := p.vpos
  have := p.dpos
  have := p.dsmall
  unfold L W at y
  simp only [gateP,gateM,gateQ,gateN,B,E,ite_eq_right hi,true_and]
  omega

theorem raw_miss (p : Shape) (a : ℕ → ℤ) (n : ℤ) :
    (raw p a n).miss=true ↔ Hole a n := yes_true

theorem Realizes.is_first (h : Realizes p a) (pn : 0<n) (g : p.shared)
    (z : Hole a n) : raw p a n = merged := by
  obtain ⟨p₀,_,q,r,_⟩ := p.gates g
  have big : p.firstHole ≤ n := le_of_not_gt fun l => h.before pn l z
  have := p.first_lower
  have := p.dpos
  have := p.dsmall
  have prev : Shifted p a (n-1) :=
    ⟨by omega,n,by omega,by omega,z⟩
  have nc : ¬ Clear p a n := fun c => c.2 ⟨n,le_rfl,by omega,z⟩
  have nm : ¬ Shifted p a n := by
    rintro ⟨_,w,l,u,b⟩
    have := h.far pn (by omega) z b
    omega
  simp [raw,merged,g.1,p₀,prev,nc,nm,q,r]
  exact z

theorem Realizes.first_iff (h : Realizes p a) (pn : 0<n) :
    start p=raw p a n ↔ p.shared ∧ Hole a n := by
  unfold start
  split
  next e =>
    have g := yes_true.mp e
    exact ⟨fun u => ⟨g,(raw_miss p a n).mp (by rw [← u]; rfl)⟩,
      fun u => (h.is_first pn g u.2).symm⟩
  next e =>
    have g := mt yes_true.mpr e
    simp [origin,raw,g]

theorem quiet_key (g : p.shared) (pn : 0<n) (c : ¬Any a n (n+p.d)) :
    raw p a n=quiet := by
  obtain ⟨_,_,q,r,_⟩ := p.gates g
  have := p.dpos
  have no : ¬ Hole a n := fun b => c ⟨_,le_rfl,by omega,b⟩
  have first : ¬ Shifted p a (n-1) := by
    rintro ⟨_,w,l,u,b⟩
    exact c ⟨w,by omega,by omega,b⟩
  have cl : Clear p a n := ⟨pn,c⟩
  have next : ¬ Shifted p a n := by
    rintro ⟨_,w,l,u,b⟩
    exact c ⟨w,by omega,u,b⟩
  simp [raw,quiet,g.1,no,first,cl,next,q,r]

theorem Realizes.shared_block (h : Realizes p a) (pn : 0<n) (g : p.shared) (z : Hole a n)
    (lo : 0≤j) (hi : j<p.s+p.d) : Hole a (p.s*n+j) ↔ j=0 := by
  obtain ⟨_,_,_,_,_,B⟩ := p.gates g
  have l : p.within j := ⟨by have := p.first; omega,by omega⟩
  have w := h.is_first pn g z
  simp only [raw,merged,Code.mk.injEq,yes_true,yes_false,true_and] at w
  obtain ⟨_,⟨_,f⟩,c,m,q,r⟩ := w
  obtain ⟨_,_,x,y,u⟩ := p.slots
  rw [h.exact pn l]
  constructor
  · rintro (⟨e,_⟩|⟨_,b⟩|⟨e,b⟩|⟨e,b⟩|⟨e,b⟩)
    · exact e.trans g.2
    · exact (c b).elim
    · exact (m ⟨x.mp (e ▸ l),b⟩).elim
    · exact (q ⟨y.mp (e ▸ l),b⟩).elim
    · exact (r ⟨u.mp (e ▸ l),b⟩).elim
  exact fun e => Or.inl ⟨e.trans g.2.symm,f⟩

theorem Realizes.merge (h : Realizes p a) (pn : 0<n) (w : start p=raw p a n)
    (lo : 0≤j) (hi : j<p.s) : state p a j=state p a (p.s*n+j) := by
  obtain ⟨g,z⟩ := (h.first_iff pn).mp w
  have f := p.first_lower
  have b := p.base
  have := p.dpos
  have l : 0 < p.s*n+j := by have := mul_pos (show 0<p.s by omega) pn; omega
  rw [state,state,ite_eq_right l.ne']
  split
  next e =>
    exact (h.first_iff l).mpr ⟨g,(h.shared_block pn g z lo (by omega)).mpr e⟩
  next e =>
    have v : ¬Any a j (j+p.d) := by
      rintro ⟨r,u,m,no⟩
      exact h.before (by omega) (by omega) no
    rw [quiet_key g (by omega) v]
    symm
    apply quiet_key g l
    rintro ⟨r,u,m,no⟩
    have k := h.shared_block pn g z (j:=r-p.s*n) (by omega) (by omega)
    rw [show p.s*n+(r-p.s*n)=r by omega] at k
    have := k.mp no
    omega

theorem Realizes.child (h : Realizes p a) (pn : 0≤n) (pm : 0≤m)
    (e : state p a n=state p a m) (lo : 0≤j) (hi : j<p.s) :
    state p a (p.s*n+j)=state p a (p.s*m+j) := by
  by_cases g : n=0
  · subst n
    by_cases f : m=0
    · rw [f]
    simp only [state,ite_true,ite_eq_right f] at e
    rw [mul_zero,zero_add]
    exact h.merge (by omega) e lo hi
  by_cases f : m=0
  · subst m
    simp only [state,ite_true,ite_eq_right g] at e
    rw [mul_zero,zero_add]
    exact (h.merge (by omega) e.symm lo hi).symm
  have l := p.high (show 0<n by omega) lo
  have r := p.high (show 0<m by omega) lo
  have := p.first
  simp only [state,ite_eq_right g,ite_eq_right f] at e
  rw [state,state,ite_eq_right (show p.s*n+j≠0 by omega),ite_eq_right (show p.s*m+j≠0 by omega)]
  exact h.raw_step (by omega) (by omega) e lo hi

end Greedy.Lag.Below
