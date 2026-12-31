module

public import FollowUp.SaturationReplay

/-!
# Natural-number evaluation of the four rules in row 691
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

def pairBit (v w : ℕ) : ℕ := 1 <<< (2*v+4*w)

def fourBits (u v w : ℕ) : ℕ :=
  (1 <<< (u+2*w)) ||| ((1 <<< (u+v+2*w)) ||| ((1 <<< (3*u+w)) ||| pairBit v w))

def compact (b : ℕ → ℕ) (n i : ℕ) : ℕ :=
  if i < n then
    if i = 0 then 0 else
      if i = 1 then pairBit (b 0) (b 1) else fourBits (b (i-2)) (b (i-1)) (b i)
  else 0

theorem bit_pow (x : ℕ) : 1 <<< x = 2^x := by simp [Nat.shiftLeft_eq]

theorem compact_eq (b : ℕ → ℕ) (n : ℕ) :
    compact b n = marksBefore case691 (fun i => (b i:ℤ)) n := by
  funext i
  rw [compact,marksBefore]
  split
  · cases i with
    | zero => simp [case691,update,two,three,weights]
    | succ i =>
      cases i with
      | zero =>
        simp [pairBit,bit_pow,case691,update,two_value,show ∀ u v w p,
          (three u v w p).d = 2 from fun _ _ _ _ => rfl,
          show ∀ u v p, (two u v p).d = 1 from fun _ _ _ => rfl]
        norm_cast
      | succ i =>
        simp [case691,update,two_value,three_value,show ∀ u v w p,
          (three u v w p).d = 2 from fun _ _ _ _ => rfl,
          show ∀ u v p, (two u v p).d = 1 from fun _ _ _ => rfl,
          fourBits,pairBit,bit_pow]
        norm_cast
  rfl

end Greedy.Saturation
