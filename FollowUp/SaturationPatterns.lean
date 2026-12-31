module

public import FollowUp.SaturationFour
public import FollowUp.SpacingTriple

/-!
# Three applicable patterns of critical coefficient sums
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

def Verified (L : List Form) (M N : ℤ) : Prop := Critical L M ∧ Uniform L N

variable {F P Q R T : Form} {L : List Form} {M N z : ℤ}

theorem Verified.bounds (v : Verified L M N) :
    ∃! a, Generates {F | F ∈ L} a ∧ ∀ i, a (i+1)-a i ≤ N := by
  have p := fun F f => (v.1.rules F f).1
  have r := terms_valid p
  exact ⟨_,⟨r,v.2.gap p r⟩,fun _ t => t.1.unique r⟩

theorem checked236 (p : Positive P) (q : Positive Q) (r : Positive R)
    (e : P.slope = 2) (u : Q.slope = 3) (v : R.slope = 6) :
    Verified [R,Q,P] 6 8 := by
  refine ⟨⟨by decide,?_,?_⟩,?_⟩
  · simp only [Common,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,e,u,v,p,q,r,true_and,and_true]
    decide
  · simp only [load,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,portion,e,u,v]
    decide
  intro a inc x y w
  have h := triple p q r (by omega) (by omega)
  have full : Filled [R,Q,P] a (x-1) y := fun t l b => w t (by omega) b
  have b : y-(x-1) ≤ 8 := width h inc full
  omega

theorem checked244 (p : Positive P) (q : Positive Q) (r : Positive R)
    (e : P.slope = 2) (u : Q.slope = 4) (v : R.slope = 4)
    (s : P.d ≤ 3) (t : Q.d = 1) (cf : Class P z) (cg : Class Q z) :
    Verified [P,Q,R] 4 8 := by
  have c : Critical [P,Q,R] 4 := by
    refine ⟨by decide,?_,?_⟩
    · simp only [Common,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
        implies_true,e,u,v,p,q,r,true_and,and_true]
      decide
    simp only [load,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,portion,e,u,v]
    decide
  refine ⟨c,c.conflict (by simp) (by decide) ?_ ?_ cf cg⟩
  · exact ⟨by omega,P.d,bridge_all p,by rw [e]; omega⟩
  exact ⟨by omega,Q.d,bridge_all q,by rw [t,u]; decide⟩

theorem checked3446 (p : Positive P) (q : Positive Q) (r : Positive R) (t : Positive T)
    (e : P.slope = 3) (u : Q.slope = 4) (v : R.slope = 4) (g : T.slope = 6) :
    Verified [P,Q,R,T] 12 9 := by
  refine ⟨⟨by decide,?_,?_⟩,(show Four P Q R T from ⟨p,q,r,t,e.ge,u.ge,v.ge,g.ge⟩).uniform⟩
  · simp only [Common,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,e,u,v,g,p,q,r,t,true_and,and_true]
    decide
  simp only [load,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,portion,e,u,v,g]
  decide

end Greedy.Saturation
