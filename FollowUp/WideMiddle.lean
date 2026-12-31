module

public import FollowUp.WidePatches

/-!
# Periodic pieces of positive relative length inside arbitrary intervals
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

namespace Patches
variable {f w : ℕ → Bool} {H : ℕ}

theorem scale {n h : ℕ} (p : 0<h) (l : h≤n) :
    ∃ k : ℕ, h*2^k≤n ∧ n<2*(h*2^k) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases b : n<2*h
    · exact ⟨0,by simpa using l,by simpa using b⟩
    obtain ⟨k,u,v⟩ := ih (n/2) (by omega) (by omega)
    exact ⟨k+1,by rw [pow_succ,←mul_assoc h]; omega,by rw [pow_succ,←mul_assoc h]; omega⟩

/-- Inside any sufficiently long interval there is a translated copy of
a prefix of a rotation of w. Both remaining intervals can be required
to be long, uniformly in the starting point. -/
theorem middle (v : Patches f w H) (p : 0<H) (L : ℕ) :
    ∃ N, ∀ a n : ℕ, N≤n → ∃ x y z t : ℕ,
      n=x+y+z ∧ L≤x ∧ L≤y ∧ L≤z ∧ n≤8*H*y ∧
      ∀ i<y, f (a+x+i)=w (t+i) := by
  refine ⟨8*H*(L+1),fun a n big => ?_⟩
  have base : 4*H≤n := by rw [Nat.mul_succ] at big; omega
  obtain ⟨k,l,u⟩ := scale (by omega : 0<4*H) base
  let M := H*2^k
  have lower : 4*M≤n := by simpa only [M,mul_assoc] using l
  have upper : n<8*H*2^k := by rw [show 8*H*2^k=2*(4*H*2^k) by ring]; exact u
  have wide : L<2^k := by
    by_contra! b
    have := Nat.mul_le_mul_left (8*H) (show 2^k≤L+1 by omega)
    omega
  have mh : 2^k≤M := Nat.le_mul_of_pos_left _ p
  let q := a/M+2
  obtain ⟨j,r,t,e⟩ := v q k
  have pad : 2^k*j+2^k≤M := by
    rw [← Nat.mul_succ,mul_comm]
    exact Nat.mul_le_mul_right _ r
  let s := 2^k*(H*q+j)
  have start : s=M*(a/M)+2*M+2^k*j := by unfold s q M; ring
  have dv := Nat.div_add_mod a M
  have md := Nat.mod_lt a (by omega : 0<M)
  refine ⟨s-a,2^k,n-(s-a+2^k),t,by omega,by omega,by omega,by omega,upper.le,?_⟩
  rw [show a+(s-a)=s by omega]
  exact e

end Patches

end Greedy.DyadicPair
