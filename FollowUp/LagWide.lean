module

public import FollowUp.LagBorder

/-!
# The complete transition at the critical lag
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

def firstWide (t j : ℕ) : Frame :=
  if j=0 then initial else core false (decide (t<j)) false (decide (t≤j))

def wideStep (t : ℕ) (f : Frame) (side : Bool) (j : ℕ) : Frame :=
  if f.start then firstWide t (shift t side+j) else borderStep t j (f.half side)

variable {t d j : ℕ} {a : ℕ → ℤ} {y : ℤ} {q : Box}

theorem Band.border (b : Band t a y q) (p : Law t t d a) (dk : d=2*t) (r : j<t) :
    view a t true (y+j) = borderStep t j q := by
  simp only [view,borderStep,edge,Bool.true_and,Frame.mk.injEq,true_and]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Bool.eq_iff_iff.mpr <;> rw [bit_eq]
  · rw [b.site (by omega) (by omega)]
    simp
  · exact b.at_prev p dk r
  · exact b.at_low p dk r
  · exact b.at_mid p dk r
  · exact b.at_high p dk r
  · exact b.at_next p dk r

theorem Law.wide_origin (p : Law t t d a) (pt : 2 ≤ t) (dk : d=2*t)
    (r : j<2*t) : key a t true j = firstWide t j := by
  by_cases z : j=0
  · simp [key,firstWide,z]
  have ek : (d:ℤ)=2*t := by omega
  have low : 2 ≤ d := by omega
  have m : Occurs a j := p.start pt low (by omega) (by omega)
  have start (x : ℤ) (l : 0 < x) (u : x ≤ 2*(t:ℤ)+1) :=
    p.at_origin pt low dk.le l u (Or.inl ek)
  obtain ⟨c,s,f,v⟩ := start j (by omega) (by omega)
  obtain ⟨g,w,_,u⟩ := start (j+1) (by omega) (by omega)
  simp only [key,firstWide,ite_eq_right z,view,core,Bool.true_and,Frame.mk.injEq,true_and]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Bool.eq_iff_iff.mpr <;> rw [bit_eq]
  · simp [Hole,m]
  · rw [show 2*(j:ℤ)-1=2*((j:ℤ)-1)+1 by omega,p.even1 dk.le ek (by omega),
        show (j:ℤ)-1-t=j-(t:ℤ)-1 by omega]
    simp [f]
  · rw [p.even0 dk.le ek (by omega),c]
    simp [v]
  · rw [p.even1 dk.le ek (by omega)]
    simp [s]
  · rw [p.even0 dk.le ek (by omega),g]
    simp [u]
    omega
  · rw [show 2*(j:ℤ)+3=2*((j:ℤ)+1)+1 by omega,p.even1 dk.le ek (by omega)]
    simp [w]

theorem Law.wide_trans (p : Law t t d a) (pt : 2 ≤ t) (dk : d=2*t)
    (n : ℕ) (side : Bool) (r : j<t) :
    key a t true (2*t*n+(shift t side+j)) = wideStep t (key a t true n) side j := by
  by_cases z : n=0
  · subst n
    have h := p.wide_origin pt dk (j := shift t side+j) (by have := shift_le t side; omega)
    simpa [wideStep,key,Lag.initial] using h
  have big : 0 < 2*t*n := Nat.mul_pos (by omega) (by omega)
  have b := p.half_band pt (show 0 < n by omega) side
  simp only [wideStep,key,ite_eq_right z,ite_eq_right (show 2*t*n+(shift t side+j) ≠ 0 by omega)]
  rw [child_cast,half_wide]
  exact b.border p dk r

end Greedy.Lag
