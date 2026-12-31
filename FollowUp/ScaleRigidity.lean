module

public import FollowUp.MarkerPairs

/-!
# Recovering a position from a finite pattern

At level j the normalized markers occupy the two odd residue classes
modulo four. A marker at the next level occupies class zero. Class two
cannot contain any translated hole. This forces the next factor of four
in the shift, before the odd part is handled by the two marker positions.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.TwoScales

variable {p q x s n y k : ℕ} {a : ℕ → ℤ}

theorem Pair.avoid_two (h : Pair p q a) (m : Hole a (unitAt k*y)) : y%4 ≠ 2 := by
  intro e
  obtain ⟨z,hz⟩ : ∃ z : ℕ, y=2*z ∧ Odd z :=
    ⟨y/2,by omega,by rw [Nat.odd_iff]; omega⟩
  apply m.2
  rw [unitAt,hz.1,show 2*4^k*(2*z)=4^(k+1)*z by ring]
  exact h.always _ hz.2

theorem recover_residue {r u v : ℕ} (o : Odd r)
    (lo : (r*(7+16*u)+y)%4 ≠ 2) (hi : (r*(9+16*u)+y)%4 ≠ 2)
    (z : (4*v+y)%4 ≠ 2) : 4 ∣ y := by
  rw [Nat.add_mod,Nat.mul_mod,show (7+16*u)%4=3 by omega] at lo
  rw [Nat.add_mod,Nat.mul_mod,show (9+16*u)%4=1 by omega] at hi
  rw [Nat.odd_iff] at o
  omega

theorem Pair.shift_four (h : Pair p q a) (same : Preserves a x s n)
    (long : 18*scale p k ≤ n) : unitAt k ∣ s := by
  induction k with
  | zero =>
    obtain ⟨t,m,_⟩ := h.translated same long
    have one := Nat.even_iff.mp (h.even (h.lower 0 t))
    have two := Nat.even_iff.mp (h.even m)
    rw [unitAt,pow_zero,mul_one]
    omega
  | succ k ih =>
    have shorter := le_trans (Nat.mul_le_mul_left 18 (scale_mono h.left (Nat.le_succ k))) long
    obtain ⟨y,rfl⟩ := ih shorter
    obtain ⟨u,lo,hi⟩ := h.translated same shorter
    obtain ⟨v,z,_⟩ := h.translated same long
    rw [scale,mul_assoc,← mul_add] at lo hi
    rw [scale,unitAt,pow_succ,← mul_assoc,← unitAt,mul_assoc,mul_assoc,← mul_add] at z
    have d := recover_residue h.left.pow (h.avoid_two lo) (h.avoid_two hi) (h.avoid_two z)
    rw [unitAt,pow_succ,← mul_assoc]
    exact Nat.mul_dvd_mul_left _ d

theorem Pair.shift_odd (h : Pair p q a) (other : ¬ q ∣ p)
    (same : Preserves a x (unitAt k*y) n) (long : 18*scale p k ≤ n) :
    p^(k+1) ∣ y := by
  obtain ⟨d,Q,R,_,big,eq,ep,co⟩ := reduce_ratio h.right.pos other
  obtain ⟨t,lo,hi⟩ := h.translated same long
  rw [scale,mul_assoc,← mul_add] at lo hi
  by_contra bad
  have need (r : ℕ) (m : Hole a (unitAt k*(p^(k+1)*r+y))) :
      d^(k+1)*Q ∣ p^(k+1)*r+y := by
    rcases h.alternative ep eq k m with u|u
    · exact (bad ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr u)).elim
    exact u
  have dl := need _ lo
  have dh := need _ hi
  rw [show p^(k+1)*(9+16*t)+y = p^(k+1)*(7+16*t)+y + p^(k+1)*2 by ring] at dh
  have diff := (Nat.dvd_add_iff_right dl).mpr dh
  rw [ep,mul_pow,mul_assoc] at diff
  have pd : 0 < d := Nat.pos_of_mul_pos_right (ep ▸ h.left.pos)
  have doq := h.right.of_dvd_nat (show Q ∣ q from ⟨d,by rw [eq,mul_comm]⟩)
  have dvd := Nat.dvd_of_mul_dvd_mul_left (by positivity) diff
  exact (ne_of_gt big) (((co.pow_right _).mul_right (Nat.coprime_two_right.mpr doq)).eq_one_of_dvd dvd)

theorem Pair.rigid (h : Pair p q a) (other : ¬ q ∣ p) (same : Preserves a x s n)
    (long : 18*scale p k ≤ n) : scale p k ∣ s := by
  obtain ⟨y,rfl⟩ := h.shift_four same long
  exact Nat.mul_dvd_mul_left _ (h.shift_odd other same long)

end Greedy.TwoScales
