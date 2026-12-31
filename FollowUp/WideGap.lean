module

public import FollowUp.WideSound

/-!
# Evaluating a witness of a maximal gap
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

namespace Table
variable (D : Table)

/-- Fixed-length evaluation allowing zeros to the left of the first one. -/
def walk : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => D.step (walk k (n/2)) (n%2)

theorem Valid.evaluates {D : Table} (v : D.Valid) {k n : ℕ} (l : n<2^k) :
    D.walk k n=D.state n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at l
    rw [show n=0 by omega,walk,D.zero]
  | succ k ih =>
    rw [pow_succ'] at l
    have z := v.read (n/2) (Nat.mod_lt n (by decide : 0<2))
    rw [Nat.div_add_mod] at z
    rw [walk,ih (by omega),z]

theorem Valid.sharp {D : Table} (v : D.Valid) {k n : ℕ} (l : n<2^k)
    (w : (D.label (D.walk k n)).take=true ∧ (D.label (D.walk k n)).right=17) :
    Sharp (listOf D.stream) := by
  rw [v.evaluates l] at w
  exact ⟨fun i => (v.trace.gap i).2,v.trace.peak (n:=n) w.1 w.2⟩

end Table

end Greedy.DyadicPair
