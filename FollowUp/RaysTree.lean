module

public import FollowUp.RaysChild

/-!
# Descendant intervals and arithmetic progressions of heights
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

def Within (L : ℕ) (a : ℕ → ℤ) (i t j : ℕ) : Prop :=
  (10*(L:ℤ))^t*a i≤a j ∧ a j+6≤(10*(L:ℤ))^t*(a i+6)

def Progression (L : ℕ) (a : ℕ → ℤ) (i t : ℕ) (step : ℤ) (m : ℕ) : Prop :=
  ∃ base : ℤ, ∀ u : ℕ, u≤m → ∃ j,
    Within L a i t j ∧ Endpoint a j ∧ height L a j=base-step*u

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ} {m t u v w : ℕ}

theorem decompose (le : w≤3*k) :
    ∃ u v : ℕ, u≤k ∧ v<3 ∧ w+2=3*u+2*v := by
  rcases (show w%3=0 ∨ w%3=1 ∨ w%3=2 by omega) with e|e|e
  · exact ⟨w/3,1,by omega,by decide,by omega⟩
  · exact ⟨w/3+1,0,by omega,by decide,by omega⟩
  exact ⟨w/3,2,by omega,by decide,by omega⟩

theorem every_other (p : Progression L a i t 3 m) :
    Progression L a i t 6 (m/2) := by
  obtain ⟨b,f⟩ := p
  refine ⟨b,fun u l => ?_⟩
  obtain ⟨j,e,x,y⟩ := f (2*u) (by omega)
  exact ⟨j,e,x,by omega⟩

theorem inherit_interval (h : 5≤L) (p : Within L a i t j)
    (lo : 10*(L:ℤ)*a j≤a k) (hi : a k+5≤10*(L:ℤ)*(a j+5)) :
    Within L a i (t+1) k := by
  have s : (0:ℤ)≤10*L := by omega
  have x := mul_le_mul_of_nonneg_left p.1 s
  have y := mul_le_mul_of_nonneg_left p.2 s
  unfold Within
  rw [pow_succ']
  constructor <;> linarith only [x,y,lo,hi,h]

variable (r : Run (P L h) Q a)
include r

theorem six (i : ℕ) : Progression L a i 1 6 2 := by
  refine ⟨(3*height L a i+Jump L (height L a i))/2,fun v l => ?_⟩
  obtain ⟨j,p,x,y,d⟩ := triple r i (show v<3 by omega)
  exact ⟨j,inherit_interval h (i:=i) (j:=i) (t:=0) (by simp [Within]) x y,p,by omega⟩

theorem spread (p : Progression L a i t 6 k) :
    Progression L a i (t+1) 3 (3*k) := by
  obtain ⟨b,f⟩ := p
  refine ⟨(3*b+Jump L b)/2-6,fun w l => ?_⟩
  obtain ⟨u,v,ul,vl,rep⟩ := decompose l
  obtain ⟨j,p,_,e⟩ := f u ul
  obtain ⟨k',q,x,y,d⟩ := triple r j vl
  have eq : Jump L (height L a j)=Jump L b := by
    unfold Jump
    rw [show height L a j%2=b%2 by omega]
  rw [eq] at d
  exact ⟨k',inherit_interval h p x y,q,by omega⟩

theorem levels (i t : ℕ) :
    ∃ m : ℕ, 3^t*3≤2^t*(m-3) ∧ Progression L a i (t+2) 3 m := by
  induction t with
  | zero => exact ⟨6,by decide,spread r (six r i)⟩
  | succ t ih =>
    obtain ⟨m,le,p⟩ := ih
    refine ⟨3*(m/2),?_,spread r (every_other p)⟩
    have sm : 3≤m := by
      by_contra! sm
      rw [Nat.sub_eq_zero_of_le sm.le,mul_zero] at le
      have : 0<3^t*3 := by positivity
      omega
    have g := Nat.mul_le_mul_left (2^t) (show 3*(m-3)≤2*(3*(m/2)-3) by omega)
    rw [pow_succ,pow_succ]
    nlinarith only [le,g]

end Greedy.Switch.Rays
