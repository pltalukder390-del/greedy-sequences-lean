module

public import FollowUp.LagCuts
public import FollowUp.LagWide
public import FollowUp.LagShort

/-!
# Preservation of all transitions after shrinking the cuts
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

theorem boolean_eq {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using h)

theorem short_similar {a b c d : ℕ} (fit : Fits a b c d) (e : Bool) :
    Similar (a+b+1) (c+d+1) (shortStep e (a+b+1) a) (shortStep e (c+d+1) c) := by
  apply fit.similar
  intro j hj r hr h f s
  obtain ⟨z,w,x,y,u,v⟩ := h
  let m := shift (a+b+1) s+j
  let n := shift (c+d+1) s+r
  have z₀ : m=0 ↔ n=0 := by cases s <;> simp [m,n,shift,z]
  have l₀ : a<m ↔ c<n := by cases s <;> simp [m,n,shift] <;> omega
  have r₀ : a≤m ↔ c≤n := by cases s <;> simp [m,n,shift] <;> omega
  have f₀ : firstCore e a m = firstCore e c n := by
    unfold firstCore
    simp only [z₀,l₀,r₀]
  have y₀ : a+b+1 ≤ j+a+parity e ↔ c+d+1 ≤ r+c+parity e := by
    cases e <;> simp only [parity,ite_true,Bool.false_eq_true,ite_false] <;> omega
  have y₁ : j < a+parity e ↔ r<c+parity e := by
    cases e <;> simp only [parity,ite_true,Bool.false_eq_true,ite_false] <;> omega
  simp only [shortStep]
  rw [f₀]
  unfold coreStep
  rw [boolean_eq (show j ≤ a ↔ r ≤ c by omega),boolean_eq y₀,boolean_eq y₁,
    boolean_eq (show a+b+1 ≤ j+a ↔ c+d+1 ≤ r+c by omega),boolean_eq x,
    boolean_eq (show a+b+1 ≤ j+a+1 ↔ c+d+1 ≤ r+c+1 by omega),boolean_eq z]

theorem wide_similar {b d : ℕ} (fit : Fits 1 b 1 d) :
    Similar (1+b+1) (1+d+1) (wideStep (1+b+1)) (wideStep (1+d+1)) := by
  apply fit.similar
  intro j hj r hr h f s
  obtain ⟨z,w,_,y,_,v⟩ := h
  let m := shift (1+b+1) s+j
  let n := shift (1+d+1) s+r
  have z₀ : m=0 ↔ n=0 := by cases s <;> simp [m,n,shift,z]
  have l₀ : 1+b+1<m ↔ 1+d+1<n := by cases s <;> simp [m,n,shift] <;> omega
  have r₀ : 1+b+1≤m ↔ 1+d+1≤n := by
    cases s <;> simp [m,n,shift]
    omega
  have f₀ : firstWide (1+b+1) m = firstWide (1+d+1) n := by
    unfold firstWide
    simp only [z₀,l₀,r₀]
  have y₀ : j+1=1+b+1 ↔ r+1=1+d+1 := by omega
  have y₁ : j+2=1+b+1 ↔ r+2=1+d+1 := by omega
  unfold wideStep
  rw [f₀]
  unfold borderStep onLeft atLow atMid atHigh onRight
  rw [boolean_eq z,boolean_eq y,boolean_eq y₀,boolean_eq y₁]
  simp only [z,y₀]
  rfl

end Greedy.Lag
