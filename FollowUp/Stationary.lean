module

public import FollowUp.Reset

/-!
# The mean over all suffixes from an integer stationary measure
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Binary.Machine

variable {Q : Type} [Fintype Q] [DecidableEq Q] (M : Machine Q) (w : Q → ℤ)

def mark (s : Q) : ℤ := if M.output s then 1 else 0

def average (f : Q → ℤ) : ℤ := ∑ i, w i * f i

abbrev Flow :=
  ∀ j, (∑ i, ((if M.left i = j then w i else 0) +
    (if M.right i = j then w i else 0))) = 2*w j

abbrev Balanced (p q : ℤ) :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = q ∧ average w M.mark = p ∧ M.Flow w

theorem moved (f : Q → ℤ) (g : Q → Q) (i : Q) :
    (∑ j, (if g i = j then w i else 0) * f j) = w i * f (g i) := by
  simp only [ite_mul,zero_mul]
  rw [sum_ite_eq_of_mem univ (g i) (fun j => w i*f j) (mem_univ _)]

theorem invariant (bal : M.Flow w) (f : Q → ℤ) :
    average w (fun i => f (M.left i) + f (M.right i)) = 2*average w f := by
  unfold average
  rw [mul_sum]
  symm
  calc
    _ = ∑ j, ∑ i, ((if M.left i=j then w i else 0) +
        (if M.right i=j then w i else 0))*f j := by
      apply sum_congr rfl
      intro j _
      rw [← sum_mul,bal,mul_assoc]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp only [add_mul,sum_add_distrib,moved,mul_add]

def mass (f : Q → ℤ) (k r : ℕ) : ℤ := average w (fun i => f (M.suffix k r i))

omit [DecidableEq Q] in
theorem digits (f : Q → ℤ) (k t : ℕ) :
    (∑ r ∈ range 2, M.mass w f (k+1) (2*t+r)) =
      M.mass w (fun i => f (M.left i)+f (M.right i)) k t := by
  have l (i : Q) : M.suffix (k+1) (2*t+0) i = M.left (M.suffix k t i) := by
    rw [add_comm k 1]
    exact M.join 1 k t 0 (by decide) i
  have r (i : Q) : M.suffix (k+1) (2*t+1) i = M.right (M.suffix k t i) := by
    rw [add_comm k 1]
    exact M.join 1 k t 1 (by decide) i
  rw [sum_range_succ,sum_range_one]
  unfold mass average
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [l,r,mul_add]

theorem over_suffixes (bal : M.Flow w) (f : Q → ℤ) (k : ℕ) :
    (∑ r ∈ range (2^k), M.mass w f k r) = 2^k*average w f := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,sum_range_one]
    rfl
  | succ k ih =>
    rw [pow_succ',split_blocks]
    simp_rw [M.digits w f k]
    rw [ih,M.invariant w bal,pow_succ,mul_assoc]

variable {M w} {p q : ℤ}

theorem Balanced.bounds (b : M.Balanced w p q) : 0 ≤ p ∧ p ≤ q := by
  rw [← b.2.2.1,← b.2.1]
  unfold average
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (b.1 i) (by unfold mark; split <;> omega)
  apply sum_le_sum
  intro i _
  have := b.1 i
  unfold mark; split <;> simp [*]

theorem Balanced.diff (b : M.Balanced w p q) (s : Q) (k r : ℕ) :
    |q*M.mark (M.suffix k r s) - M.mass w M.mark k r| ≤ q*M.mixed k r := by
  rw [← b.2.1,sum_mul,mass,average,← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [← mul_sub,abs_mul,abs_of_nonneg (b.1 i)]
  apply mul_le_mul_of_nonneg_left _ (b.1 i)
  unfold mixed
  split
  · rename_i e; rw [e s,e i]; simp
  unfold mark; split_ifs <;> norm_num

theorem Balanced.compare (b : M.Balanced w p q) (y k : ℕ) :
    |q*M.mark (M.atNum y) - M.mass w M.mark k (y%2^k)| ≤ q*M.mixed k (y%2^k) := by
  have e := M.append k (y/2^k) (y%2^k) (Nat.mod_lt _ (by positivity))
  rw [Nat.div_add_mod] at e
  rw [e]
  exact b.diff _ _ _

end Greedy.Binary.Machine
