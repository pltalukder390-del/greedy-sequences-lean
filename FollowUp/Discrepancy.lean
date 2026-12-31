module

public import FollowUp.Counts

/-!
# The density 3299/3630 and a sharp quadratic error in digit length

D and C are integer normalizations of the two counting errors. The
uniform bounds here are stated by decimal word length. Sharpness
refers to the exponent two, not to the constant in the uniform bound.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Decimal.Count

variable {a : ℕ → ℤ}

noncomputable def D (a : ℕ → ℤ) (x : ℕ) := 33*Z a x - (x:ℤ)
noncomputable def C (a : ℕ → ℤ) (x : ℕ) := 3630*H a x - 331*(x:ℤ)

theorem D_ten (h : Process 3 a) (n : ℕ) :
    D a (10*n) = -D a n - 11*(n%3:ℕ) := by
  unfold D
  rw [exact_Z h]
  omega

theorem C_ten (h : Process 3 a) {n : ℕ} (pos : 0 < n) :
    C a (10*n) = -C a n + 110*D a (W n) - 11*((n:ℤ)-10*W n) - 3630 := by
  unfold C D
  rw [exact_H h]
  omega

theorem bounds (h : Process 3 a) (k x : ℕ) (small : x < 10^k) :
    |D a x| ≤ 100*(k:ℤ) ∧ |C a x| ≤ 15000*(k:ℤ)^2 := by
  induction k generalizing x with
  | zero =>
    have z : x = 0 := by simpa using small
    subst x
    have hz : Z a 0 = 0 := rfl
    have hh : H a 0 = 0 := rfl
    norm_num [D,C,hz,hh]
  | succ k ih =>
    let n := x/10
    have sn : n < 10^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at small)
    have sw : W n < 10^k := by unfold W; omega
    obtain ⟨dn,cn⟩ := ih n sn
    have dw := (ih (W n) sw).1
    rw [abs_le] at dn cn dw
    have rem := inside_block h x
    have db : -(100*(k:ℤ)+22) ≤ D a (10*n) ∧ D a (10*n) ≤ 100*k+22 := by
      rw [D_ten h]
      omega
    have cb : -(15000*(k:ℤ)^2+11000*k+3773) ≤ C a (10*n) ∧
        C a (10*n) ≤ 15000*(k:ℤ)^2+11000*k+3773 := by
      by_cases zero : n = 0
      · rw [zero,show 10*0 = 0 by decide,show C a 0 = 0 by rfl]
        have := sq_nonneg (k:ℤ)
        omega
      rw [C_ten h (by omega)]
      have r : 10*W n ≤ n ∧ n ≤ 10*W n+13 := by unfold W; omega
      omega
    rw [abs_le,abs_le,Nat.cast_succ,show ((k:ℤ)+1)^2 = k^2+2*(k:ℤ)+1 by ring]
    unfold D at db ⊢
    unfold C at cb ⊢
    unfold n at db cb
    omega

/-- The sequence of truncation points 0, 3, 303, 30303, ... . -/
def endpoint : ℕ → ℕ
  | 0 => 0
  | k+1 => 100*endpoint k+3

theorem endpoint_eq (k : ℕ) : 33*endpoint k+1 = 100^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [endpoint,pow_succ,← ih]; ring

theorem endpoint_mod (k : ℕ) : endpoint k % 3 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [endpoint]; omega

theorem endpoint_end {k : ℕ} (hk : 0 < k) : endpoint k%100 = 3 := by
  cases k with
  | zero => omega
  | succ k => rw [endpoint]; omega

theorem thirty_three (h : Process 3 a) (k : ℕ) : D a (endpoint k) = -3*(k:ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have q := endpoint_mod k
    have eq : Z a (endpoint (k+1)) = 3*(endpoint k:ℤ)+Z a (endpoint k) := by
      rw [endpoint,show 100*endpoint k = 10*(10*endpoint k) by omega,
        (first_three h _).2,exact_Z h,exact_Z h]
      omega
    unfold D at ih ⊢
    rw [eq,endpoint]
    omega

theorem previous_Z (h : Process 3 a) (n : ℕ) (e : n%10 = 0 ∨ n%10 = 3) :
    Z a (n-1) = Z a n := by
  by_cases hn : n = 0
  · rw [hn]
  have no := ordinary h n (by omega) (by unfold End; omega)
  have last : zeroBit a n = 0 := by simp [zeroBit,no]
  have step := Z_succ a (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),last,add_zero] at step
  exact step.symm

theorem two_steps (h : Process 3 a) {n : ℕ} (e : n%100 = 3) (r : n%3 = 0) :
    C a (100*n+3) = C a n + 220*D a n - 630 := by
  have z1 : Z a (W (10*n)) = Z a n := by
    rw [show W (10*n) = n-1 by unfold W; omega]
    exact previous_Z h n (by omega)
  have z2 : Z a (W n) = Z a (n/10) := by
    rw [show W n = n/10-1 by unfold W; omega]
    exact previous_Z h (n/10) (by omega)
  have z3 : Z a n = ↑((n/10)/3)-Z a (n/10) := by
    have hz := (first_three h (n/10)).2
    rw [show 10*(n/10)+3 = n by omega,exact_Z h] at hz
    exact hz
  have d : 30*(n/10/3)+3 = n := by omega
  have hh : H a (100*n+3) = 9*(n:ℤ)+H a n+Z a n-Z a (n/10) := by
    rw [show 100*n = 10*(10*n) by omega,(first_three h _).1,exact_H h,exact_H h,z1,z2]
    omega
  unfold C D
  rw [hh]
  omega

theorem sharp (h : Process 3 a) {k : ℕ} (hk : 0 < k) :
    C a (endpoint k) = -330*(k:ℤ)^2-300*k-363 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases z : k = 0
    · subst k
      have hh : H a 3 = 0 := (first_three h 0).1
      norm_num [C,endpoint,hh]
    have pos : 0 < k := by omega
    rw [endpoint,two_steps h (endpoint_end pos) (endpoint_mod k),ih pos,thirty_three h]
    push_cast
    ring

end Greedy.Decimal.Count
