module

public import FollowUp.ShapeThree

/-!
# Separating the initial record by a second-digit clean test
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

variable {p : Shape} {a : ℕ → ℤ} {n m : ℤ}

theorem Realizes.first_only (h : Realizes p a) (pn : 0<n) (w : See p a 0 n) :
    start p=raw p a n := by
  have b := p.base
  have v := p.vpos
  have d := p.dpos
  have ds := p.dsmall
  have t := p.tight
  have f := p.first
  have u := p.extent
  have g := p.locations
  have hn := w.1.mp h.zero
  have f₀ := p.first_lower
  have big : p.firstHole ≤ n := le_of_not_gt fun l => h.before pn l hn
  have e := w.2.1 0 le_rfl (by omega)
  rw [mul_zero,zero_add,add_zero] at e
  have H := e.mp h.zero
  have h₀ : p.L=0 := by
    have c : ¬ Clear p a (n-p.A) := fun r => r.2 ⟨n,by omega,by omega,hn⟩
    have L : p.within 0 := ⟨by omega,by omega⟩
    have G := (h.exact pn L).mp (by simpa using H)
    unfold Pattern at G
    grind
  refine (h.first_iff pn).mpr ⟨⟨?_,h₀⟩,hn⟩
  by_contra A
  have m : Shifted p a (n-p.A) := ⟨by omega,n,by omega,by omega,hn⟩
  have z : Hole a (p.s*n+p.s) := by
    apply (h.exact pn (show p.within p.s from ⟨by omega,by omega⟩)).mpr
    exact Or.inr (Or.inr (Or.inl ⟨by omega,m⟩))
  have lo : 0 < p.s-p.d := by omega
  have nn := mul_pos (show 0<p.s by omega) pn
  have hi := mul_lt_mul_of_pos_right p.vsmall d
  have z₁ := mul_pos (show 0<p.s by omega) lo
  have z₂ := mul_pos v d
  have T := w.2.2.1 (p.s*(p.s-p.d)+p.v*p.d) (by omega) (by rw [mul_sub]; omega)
  rw [mul_zero,mul_zero,zero_add,show p.s*(p.s*n)+(p.s*(p.s-p.d)+p.v*p.d)
      =p.s*(p.s*n+(p.s-p.d))+p.v*p.d by ring,h.clean_test lo,
      h.clean_test (by omega)] at T
  have cl : Clear p a (p.s-p.d) := by
    refine ⟨lo,?_⟩
    rintro ⟨j,l,r,bad⟩
    exact h.before (by omega) (by omega) bad
  exact (T.mp cl).2 ⟨_,by omega,by omega,z⟩

theorem Realizes.separate (h : Realizes p a) (pn : 0≤n) (pm : 0≤m) (w : See p a n m) :
    state p a n=state p a m := by
  unfold state
  split <;> split
  · rfl
  · subst n
    exact h.first_only (by omega) w
  · subst m
    exact (h.first_only (by omega) w.symm).symm
  · exact h.recover (by omega) (by omega) w

end Greedy.Lag.Below
