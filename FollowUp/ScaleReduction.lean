module

public import FollowUp.ScaleArithmetic

/-!
# Separating two odd multipliers with a common factor

Write p=dR and q=dQ. At level k a hole must have k+1 factors from
{p,q}. Either they all equal p or their product contains d^(k+1)Q.
This dichotomy survives even when p and q share prime factors.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.TwoScales

variable {p q d R Q x g P : ℕ} {a : ℕ → ℤ}

theorem Pair.alternative (h : Pair p q a) (ep : p=d*R) (eq : q=d*Q)
    (k : ℕ) (m : Hole a (2*4^k*x)) :
    p^(k+1) ∣ x ∨ d^(k+1)*Q ∣ x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,mul_one] at m
    rw [pow_one,pow_one,← eq]
    rcases (h.sources m.1).mp m with u|u
    · obtain ⟨z,_,e,_⟩ := h.factor u
      rw [mul_assoc] at e
      exact .inl ⟨z,by omega⟩
    obtain ⟨z,_,e,_⟩ := h.swap.factor u
    rw [mul_assoc] at e
    exact .inr ⟨z,by omega⟩
  | succ k ih =>
    rw [show 2*4^(k+1)*x=4*(2*4^k*x) by ring] at m
    have lift {r y : ℕ} (o : Odd r) (e : 2*4^k*x = r*y) (t : Hole a y) :
        ∃ z, x=r*z ∧ (p^(k+1) ∣ z ∨ d^(k+1)*Q ∣ z) := by
      have co := (Nat.coprime_two_right.mpr o).mul_right ((four_coprime o).pow_right k)
      obtain ⟨z,f⟩ := co.dvd_of_dvd_mul_left (show r ∣ 2*4^k*x from ⟨y,e⟩)
      have yy : y = 2*4^k*z := by
        apply Nat.eq_of_mul_eq_mul_left o.pos
        rw [← e,f]
        ring
      exact ⟨z,f,ih (yy ▸ t)⟩
    rcases (h.recurrence _).mp m with ⟨y,e,t⟩|⟨y,e,t⟩
    · obtain ⟨z,rfl,u⟩ := lift h.left e t
      rcases u with ⟨v,rfl⟩|⟨v,rfl⟩
      · exact .inl ⟨v,by ring⟩
      exact .inr ⟨R*v,by rw [ep]; ring⟩
    obtain ⟨z,rfl,u⟩ := lift h.right e t
    right
    rcases u with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact ⟨R^(k+1)*v,by rw [eq,ep,mul_pow]; ring⟩
    exact ⟨Q*v,by rw [eq]; ring⟩

theorem Pair.transfer (h : Pair p q a) (ep : p=d*R) (eq : q=d*Q)
    (dp : p=g*P) (t N B : ℕ) (m : Hole a (2*4^(t+N)*(p^t*g^(N+1)*B))) :
    P^(N+1) ∣ B ∨ Q*P^(N+1) ∣ R^(t+N+1)*B := by
  have pp := h.left.pos
  have pg : 0 < g := Nat.pos_of_mul_pos_right (dp ▸ pp)
  have pd : 0 < d := Nat.pos_of_mul_pos_right (ep ▸ pp)
  have prod : p^(t+N+1) = p^t*g^(N+1)*P^(N+1) := by
    rw [dp]
    simp only [mul_pow,pow_add,pow_one]
    ring
  rcases h.alternative ep eq (t+N) m with u|u
  · rw [prod] at u
    exact .inl (Nat.dvd_of_mul_dvd_mul_left (by positivity) u)
  right
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < d^(t+N+1) by positivity)
  rw [← mul_assoc,← mul_assoc,← mul_pow,← ep,prod,mul_right_comm _ (P^(N+1)) B]
  exact Nat.mul_dvd_mul_right u _

theorem gcd_large {x y : ℕ} (px : 0 < x) (n : ¬ x.Coprime y) : 1 < x.gcd y := by
  have pos := Nat.gcd_pos_of_pos_left y px
  rw [Nat.coprime_iff_gcd_eq_one] at n
  omega

end Greedy.TwoScales
