module

public import FollowUp.SuccessiveZero

/-!
# Comparing two tails that agree from a specified pair of indices

No assumption on a period is needed to pass from a shared suffix
to the comparison of the two preceding long-window outputs.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Successive
open Several Finset

def Aligned (a : ℕ → ℤ) (b : ℤ → ℤ) (u : ℕ) (k : ℤ) :=
  ∀ n : ℕ, a (u+n)=b (k+n)

variable {a : ℕ → ℤ} {b : ℤ → ℤ} {r i u : ℕ} {k x y : ℤ}

theorem head (hr : 2 ≤ r) (a : ℕ → ℤ) (i : ℕ) :
    (consecutive (r+1)).value a i=a i+(consecutive r).value a (i+1) := by
  rw [eval (by omega),eval (by omega),sum_range_succ',Nat.add_zero,add_comm]
  congr 1
  exact sum_congr rfl fun t _ => by rw [show i+(t+1)=i+1+t by omega]

theorem tail (hr : 2 ≤ r) (a : ℕ → ℤ) (i : ℕ) :
    (consecutive (r+1)).value a i=(consecutive r).value a i+a (i+r) := by
  rw [eval (by omega),eval (by omega),sum_range_succ]

theorem close_nat (inc : StrictMono a) (hr : 3 ≤ r)
    (u : Output (consecutive r) a x) (v : Output (consecutive r) a y)
    (l : x ≤ y+2) (h : y ≤ x+2) : x=y := by
  have q : 2 ≤ r := by omega
  rcases lt_trichotomy x y with t|t|t
  · have z := (is_rule q).distance inc u v t
    rw [slope q] at z
    omega
  · exact t
  have z := (is_rule q).distance inc v u t
  rw [slope q] at z
  omega

namespace Aligned

variable (v : Aligned a b u k)
include v

theorem here : a u=b k := by simpa using v 0

theorem window (pr : 0 < r) (n : ℕ) :
    (consecutive r).value a (u+n)=win r b (k+n) := by
  rw [eval pr,win]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_assoc,v,Nat.cast_add,add_assoc]

theorem move_nat (pr : 0 < r) (hi : u ≤ i) :
    (consecutive r).value a i=win r b (k+↑(i-u:ℕ)) := by
  simpa only [Nat.add_sub_of_le hi] using v.window pr (i-u)

theorem move_int (pr : 0 < r) {t : ℤ} (hi : k ≤ t) :
    (consecutive r).value a (u+(t-k).toNat)=win r b t := by
  have h := v.window pr (t-k).toNat
  rwa [Int.toNat_of_nonneg (by omega),add_sub_cancel] at h

theorem back (u0 : ℕ) (i0 : ℤ) (eu : u=u0+1) (ei : k=i0+1)
    (eq : a u0=b i0) : Aligned a b u0 i0 := by
  intro n
  cases n with
  | zero => simpa
  | succ n =>
    rw [show u0+n.succ=u+n by omega,show i0+↑n.succ=k+n by omega,v]

theorem occurs (hi : u ≤ i) : Selected b (a i) := by
  exact ⟨k+↑(i-u:ℕ),by rw [← v,Nat.add_sub_of_le hi]⟩

theorem selected {t : ℤ} (hi : k ≤ t) : Occurs a (b t) :=
  ⟨u+(t-k).toNat,by rw [v,Int.toNat_of_nonneg (by omega),add_sub_cancel]⟩

end Aligned

structure Junction (r : ℕ) (a : ℕ → ℤ) (b : ℤ → ℤ) (u : ℕ) (k : ℤ) : Prop where
  big : 3 ≤ r
  run : Run (consecutive r) (consecutive (r+1)) a
  system : System r b
  common : Aligned a b (u+1) (k+1)

namespace Junction
variable (p : Junction r a b u k)
include p

theorem near : a u ≤ b k+2 ∧ b k ≤ a u+2 := by
  have hr := p.big
  have v := p.run.gap_three (is_rule (show 2 ≤ r by omega)) (is_rule (show 2 ≤ r+1 by omega))
    (by rw [slope (by omega)]; omega) (by rw [slope (by omega)]; omega) u
  have := p.system.gap hr k
  have := p.run.inc (show u < u+1 by omega)
  have := p.system.inc (show k < k+1 by omega)
  have := p.common.here
  omega

theorem last : a (u+r) = b (k+r) ∧ 3 < a (u+r) := by
  have hr := p.big
  have v := p.common (r-1)
  rw [show u+1+(r-1)=u+r by omega,show k+1+↑(r-1:ℕ)=k+r by omega] at v
  have := p.run.growth (u+r)
  exact ⟨v,by omega⟩

theorem compare_long :
    (consecutive (r+1)).value a u - win (r+1) b k = a u - b k := by
  have hr := p.big
  have h := p.common.window (show 0 < r by omega) 0
  rw [Nat.add_zero,Nat.cast_zero,add_zero] at h
  rw [head (by omega),win_first,h]
  omega

end Junction
end Greedy.Successive
