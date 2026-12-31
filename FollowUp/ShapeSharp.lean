module

public import FollowUp.ShapeSpectrum

/-!
# A third appended digit is sometimes indispensable
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

namespace Sharp
def p : Shape := shape 7 5 4 (by decide) (by decide) (by decide) (by decide)

variable {a : ℕ → ℤ} {i n : ℤ}

theorem pattern (h : Realizes p a) (pn : 0<n) (l : -3≤i) (u : i≤8) :
    Hole a (7*n+i) ↔
    (i= -3 ∧ Shifted p a (n-3-1)) ∨ (i= -1 ∧ Clear p a (n-3)) ∨
    (i=4 ∧ Shifted p a (n-3)) ∨ (i=6 ∧ Clear p a (n-3+1)) := by
  have g : p.within i := by
    change -3≤i ∧ i<9
    omega
  have e := h.exact pn g
  unfold Pattern at e
  have k : i≠p.L+2*p.s := by change i≠11; omega
  simp only [k,false_and,or_false] at e
  exact e

theorem first_band (h : Realizes p a) :
    ¬Hole a 3 ∧ ¬Hole a 30 ∧ Same a 21 210 (-2) 9 ∧ Hole a 207 := by
  have m : Hole a 27 := h.first
  have gap {z : ℤ} (l : 27<z) (u : z≤32) : ¬Hole a z := by
    intro f
    have r := h.far (by omega) l m f
    change 27+7≤z at r
    omega
  have e : ¬Clear p a (3-3) := fun z => by have := z.1; omega
  have f : ¬Clear p a (30-3) := fun z => z.2 ⟨27,by decide,by decide,m⟩
  have u : ¬Shifted p a (3-3) := fun z => by have := z.1; omega
  have v : ¬Shifted p a (30-3) := by
    rintro ⟨_,x,l,r,k⟩
    change x≤30-3+4 at r
    exact gap (by omega) (by omega) k
  have g : Clear p a (3-3+1) := by
    refine ⟨by omega,?_⟩
    rintro ⟨y,l,r,t⟩
    change y≤3-3+1+4 at r
    exact h.before (by omega) (by change y<27; omega) t
  have w : Clear p a (30-3+1) := by
    refine ⟨by omega,?_⟩
    rintro ⟨y,l,r,t⟩
    change y≤30-3+1+4 at r
    exact gap (by omega) (by omega) t
  refine ⟨h.before (by decide) (by decide),gap (by decide) (by decide),?_,?_⟩
  · intro i li ri
    change Hole a (7*3+i) ↔ Hole a (7*30+i)
    rw [pattern h (by omega) (by omega) (by omega),pattern h (by omega) (by omega) (by omega)]
    simp only [show i≠ -3 by omega,e,f,u,v,g,w,false_and]
  · apply (pattern h (n:=30) (i:=-3) (by omega) (by omega) (by omega)).mpr
    exact Or.inl ⟨rfl,by decide,27,by decide,by decide,m⟩

theorem second_band (h : Realizes p a) : Same a 147 1470 0 49 := by
  have same := (first_band h).2.2.1
  intro r l u
  let x := r/7
  let j := r%7
  have t : 0≤x ∧ x≤6 ∧ 0≤j ∧ j≤6 ∧ r=7*x+j := by unfold x j; omega
  have m := same.shift (p:=p) (b:=x-3) (by omega) (by omega) (by omega)
    (by change x-3+4<9; omega)
  have c := same.clear (p:=p) (b:=x-3+1) (by omega) (by omega) (by omega)
    (by change x-3+1+4<9; omega)
  rw [show 147+r=7*(21+x)+j by omega,show 1470+r=7*(210+x)+j by omega,
      pattern h (by omega) (by omega) (by omega),pattern h (by omega) (by omega) (by omega)]
  rw [show 21+x-3=21+(x-3) by omega,show 210+x-3=210+(x-3) by omega,
      add_assoc 21 _ 1,add_assoc 210 _ 1]
  simp [show j≠ -3 by omega,show j≠ -1 by omega,m,c]


theorem third_band (h : Realizes p a) : Hole a 1033 ∧ ¬Hole a 10294 := by
  have M : Hole a 146 := by
    apply (pattern h (n:=21) (i:=-1) (by decide) (by decide) (by decide)).mpr
    refine Or.inr (Or.inl ⟨rfl,by decide,?_⟩)
    rintro ⟨z,l,r,t⟩
    change z≤21-3+4 at r
    exact h.before (by omega) (by change z<27; omega) t
  constructor
  · apply (pattern h (n:=147) (i:=4) (by decide) (by decide) (by decide)).mpr
    exact Or.inr (Or.inr (Or.inl ⟨rfl,by decide,146,by decide,by decide,M⟩))
  · intro u
    have g := (pattern h (n:=1470) (i:=4) (by decide) (by decide) (by decide)).mp u
    have e : Shifted p a (1470-3) := by grind
    obtain ⟨_,x,l,r,z⟩ := e
    change x≤1470-3+4 at r
    have f := (pattern h (n:=210) (i:=x-1470) (by omega) (by omega) (by omega)).mp
      (by rwa [show 7*210+(x-1470)=x by omega])
    have c : Clear p a (210-3) := by grind
    exact c.2 ⟨207,by decide,by decide,(first_band h).2.2.2⟩

theorem sharp {a : ℕ → ℤ} (g : (form 2 5 4 (by decide)).Run a) :
    (Hole a 3 ↔ Hole a 30) ∧ Same a 21 210 0 7 ∧ Same a 147 1470 0 49 ∧
     Hole a 1033 ∧ ¬Hole a 10294 := by
  have h : Realizes p a := realize (rule (by decide) (by decide) (by decide) g) (by decide)
  obtain ⟨x,y,s,_⟩ := first_band h
  exact ⟨iff_of_false x y,fun i l u => s i (by omega) (by omega),second_band h,third_band h⟩

end Sharp

end Greedy.Lag.Below
