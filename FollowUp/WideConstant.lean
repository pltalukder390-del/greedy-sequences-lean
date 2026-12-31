module

public import FollowUp.WideChoice

/-!
# Constant strings of length comparable to their starting index
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

namespace Irregular

/-- The starting index is at most 50,000 times the length of the run.
Mere unboundedness of run lengths would not rule out a mean. -/
def Plateaux (g : ℕ → Bool) :=
  ∀ c : Bool, ∀ N : ℕ, ∃ A L, N≤A ∧ N≤L ∧ A≤50000*L ∧ ∀ i<L, g (A+i)=c

theorem fit {m d b N : ℕ} (p : 0<d) (u : 4*d*(N+1)+b≤m) :
    ∃ A L, N≤A ∧ N≤L ∧ A≤50000*L ∧
    ∀ i<L, 11614*m≤b+d*(A+i) ∧ b+d*(A+i)<11615*m := by
  let A := (11614*m-b)/d+1
  let L := m/d/2
  have s : d*A=d*((11614*m-b)/d)+d := Nat.mul_succ ..
  have t := Nat.div_add_mod (11614*m-b) d
  have r := Nat.mod_lt (11614*m-b) p
  have g := Nat.div_add_mod m d
  have e := Nat.mod_lt m p
  have l := Nat.mul_le_mul_left d (show 2*L≤m/d by unfold L; omega)
  have q := Nat.mul_le_mul_left d (show m/d≤2*L+1 by unfold L; omega)
  rw [mul_left_comm d 2] at l
  rw [mul_add,mul_one,mul_left_comm d 2] at q
  rw [mul_assoc 4 d, Nat.mul_succ d] at u
  have low : d*(N+1)≤d*L := by rw [Nat.mul_succ]; omega
  have pos := (Nat.le_of_mul_le_mul_left low p)
  have part := Nat.mul_le_mul_left d (show 1≤L by omega)
  rw [mul_one] at part
  refine ⟨A,L,Nat.le_of_mul_le_mul_left (by omega) p,by omega,?_,fun i b' => ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ p
    rw [mul_left_comm d 50000]
    omega
  have lt := Nat.mul_lt_mul_of_pos_left b' p
  rw [mul_add]
  omega

theorem plateaux {d : ℕ} (p : 0<d) (h : d%13=0) (b : ℕ) :
    Plateaux (sample Binary.bits b d) := by
  intro c N
  obtain ⟨k,t,g⟩ := phase_choice b c (4*d*(N+1)+b)
  obtain ⟨A,L,x,y,z,q⟩ := fit p t
  refine ⟨A,L,x,y,z,fun i l => ?_⟩
  obtain ⟨u,v⟩ := q i l
  let j := b+d*(A+i)-11614*2^k
  have eq : 11614*2^k+j=b+d*(A+i) := Nat.add_sub_of_le u
  have test := g j (by unfold j; omega) (by
    rw [eq,Nat.add_mod,Nat.mul_mod d _ _,h,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod])
  rw [eq] at test
  exact test

end Irregular

end Greedy.DyadicPair
