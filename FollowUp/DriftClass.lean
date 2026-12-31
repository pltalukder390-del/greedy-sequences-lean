module

public import FollowUp.DriftRead

/-!
# Which rational multipliers allow automatic increments?
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

variable {s r : ℕ} {p q C : ℤ} {D : ℕ → ℤ}

theorem Digits.example_law {t : ℕ} (lo : 1<t) (hi : t<s) :
    Law s t 1 1 (Digits.count s t) := by
  refine ⟨by omega,le_rfl,by omega,by omega,⟨1,0,by ring⟩,by decide,
    by simp [Digits.count],?_,?_⟩
  · intro n
    rw [Digits.step,abs_le]
    have := Digits.bits s t n
    omega
  intro n
  rw [Digits.dilation hi.le,one_mul,sub_self,abs_zero]
  decide

theorem Digits.large {t : ℕ} (lo : 1<t) (hi : t<s) :
    Unbounded (Digits.count s t) := by
  intro M
  let j := M.toNat
  refine ⟨s^j,?_⟩
  rw [Digits.powers hi.le (by omega),abs_of_pos (by positivity),← Int.natCast_pow]
  have := (Nat.lt_two_pow_self (n:=j)).trans_le (Nat.pow_le_pow_left lo j)
  unfold j at *
  omega

/-- Classify the reduced rational multipliers for which the class admits
at least one unbounded function with automatic increments in a given base. -/
theorem classification (hs : 1<s) (hr : 1<r) (hq : 1≤q) (gt : q<p)
    (lt : p<q*s) :
    (∃ C D, Law s p q C D ∧ Unbounded D ∧ AutomaticOutput r (dif D)) ↔
    q=1 ∧ Common r s := by
  constructor
  · rintro ⟨C,D,h,u,a⟩
    exact h.rigidity u a
  rintro ⟨rfl,c⟩
  have t : 1<p.toNat := by omega
  have low : p.toNat<s := by omega
  have law := Digits.example_law t low
  rw [Int.toNat_of_nonneg (by omega : 0≤p)] at law
  exact ⟨1,_,law,Digits.large t low,Digits.automatic hs (by omega) hr c⟩

end Greedy.Drift
