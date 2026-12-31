module

public import FollowUp.WideRegular

/-!
# Two constant phases on each residue class modulo thirteen
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

namespace Irregular

def residue (b j : ℕ) := (b+13-(11614*2^j)%13)%13

theorem choices : ∀ (b : Fin 13) (c : Bool), ∃ j : Fin 12,
    pattern (residue b.val j.val)=c ∧ pattern (residue b.val j.val+13)=c := by
  decide +kernel

theorem lift (t j : ℕ) : (11614*2^(12*t+j))%13=(11614*2^j)%13 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 12*(t+1)+j=(12*t+j)+12 by omega,pow_add,←mul_assoc,
      Nat.mul_mod,ih,show 2^12%13=1 by decide,mul_one,Nat.mod_mod]

theorem phase_choice (b : ℕ) (c : Bool) (L : ℕ) :
    ∃ k, L≤2^k ∧ ∀ i<2^k, (11614*2^k+i)%13=b%13 → Binary.bits (11614*2^k+i)=c := by
  obtain ⟨j,e,f⟩ := choices ⟨b%13,by omega⟩ c
  let k := 12*L+j.val
  have s : L≤2^k := le_trans (show L≤k by unfold k; omega) (Nat.lt_two_pow_self).le
  refine ⟨k,s,fun i l q => ?_⟩
  rw [Binary.phase_zero k i l]
  have u : (11614*2^k)%13=(11614*2^j.val)%13 := lift _ _
  let r := residue (b%13) j.val
  have w : i%26=r ∨ i%26=r+13 := by unfold r residue; omega
  change pattern r=c at e
  change pattern (r+13)=c at f
  have same : pattern (i%26)=pattern i := by simp [pattern]
  rw [←same]
  rcases w with m|m
  · rwa [m]
  · rwa [m]

end Irregular

end Greedy.DyadicPair
