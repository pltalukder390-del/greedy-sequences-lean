module

public import Conjectures.Index.Eigen
public import Conjectures.Index.Rank

/-! # Uniqueness of the growth factor, and interpolation between powers of 2 -/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Index

variable {x y : ℝ}

theorem Root.pos (p : Root x) : 0 < x := by linarith [p.bounds.1]

theorem at_zero (p : Root x) (k : ℕ) :
    10248*x^k ≤ 500000000*(loss (17+k) 0 : ℝ) ∧
    (loss (17+k) 0 : ℝ) ≤ 5124000000000*x^k := by
  have ⟨l,u⟩ := comparable p 0
  rw [start_loss] at l u
  norm_num at l u
  have xp := pow_nonneg p.pos.le k
  have ⟨h1,h2⟩ := exponential p k 0
  constructor
  · linarith [mul_le_mul_of_nonneg_left l xp]
  · linarith [mul_le_mul_of_nonneg_left u xp]

theorem Root.le (p : Root x) (q : Root y) : x ≤ y := by
  by_contra! h
  have hr : 1 < x/y := (one_lt_div q.pos).mpr h
  obtain ⟨k,hh⟩ := pow_unbounded_of_one_lt 250000000000000000 hr
  rw [div_pow,lt_div_iff₀ (pow_pos q.pos k)] at hh
  linarith [(at_zero p k).1,(at_zero q k).2]

theorem root_unique : ∃! x, Root x := by
  obtain ⟨x,hx⟩ := root_exists
  exact ⟨x,hx,fun _ hy => le_antisymm (hy.le hx) (hx.le hy)⟩

theorem raise_total (j k n : ℕ) : total j (2^k*n) = total (j+k) n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_assoc,ih,scale,Nat.add_assoc]

theorem monotone17 : Monotone (total 17) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [total_succ]
  exact le_add_of_nonneg_right (bounds17 (Q n)).1

theorem full (r : ℕ) : total 17 (2^r) = loss (17+r) 0 := by
  simpa only [mul_one,total,Q_zero,zero_add] using raise_total 17 r 1

theorem between {n r : ℕ} (hl : 2^(17+r) ≤ n) (hu : n < 2^(17+r+1)) :
    loss (17+r) 0 - 393216 ≤ total 0 n ∧ total 0 n ≤ loss (17+r+1) 0 + 393216 := by
  let q := n/2^17
  let z := n%2^17
  have eq : 2^17*q+z = n := Nat.div_add_mod n (2^17)
  have rem : z < 2^17 := Nat.mod_lt _ (by decide)
  rw [pow_add] at hl
  rw [Nat.add_assoc,pow_add] at hu
  have b1 : 2^r ≤ q := by omega
  have b2 : q ≤ 2^(r+1) := by omega
  have lo := monotone17 b1
  have hi := monotone17 b2
  rw [full] at lo
  rw [full,← Nat.add_assoc] at hi
  have step := remainder (2^17*q) z
  rw [eq,aligned,abs_le] at step
  omega

def deviation (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  (n:ℤ) - countTerms a n - ((n/4 : ℕ) : ℤ)

theorem dev_total {a : ℕ → ℤ} (h : form.Run a) (n : ℕ) :
    total 0 n - 4 ≤ 4*deviation a n ∧ 4*deviation a n ≤ total 0 n + 3 := by
  rw [deviation,count_eq h,rank_step,total_eq]
  split <;> omega

theorem high (p : Root x) {r : ℕ} (hr : 64 ≤ r) : 1000000000000 ≤ x^r := by
  have big : 1000000000000 ≤ (7/4:ℝ)^64 := by norm_num
  exact (big.trans (pow_le_pow_left₀ (by norm_num) p.bounds.1 _)).trans
    (pow_le_pow_right₀ (by linarith [p.bounds.1]) hr)

/-- An exact growth exponent stated without any rounding of logarithms.
On every dyadic annulus indexed by r, the discrepancy is between fixed
positive multiples of x^r. -/
theorem power_bounds {a : ℕ → ℤ} (h : form.Run a) (p : Root x)
    {n r : ℕ} (hr : 64 ≤ r) (hl : 2^(17+r) ≤ n) (hu : n < 2^(17+r+1)) :
    x^r ≤ 1000000*(deviation a n:ℝ) ∧ (deviation a n:ℝ) ≤ 10000000000000*x^r := by
  have ⟨l,u⟩ := between hl hu
  have ⟨lo,up⟩ := dev_total h n
  have low : (loss (17+r) 0:ℝ)-393220 ≤ 4*(deviation a n:ℝ) := by
    exact_mod_cast (show loss (17+r) 0 - 393220 ≤ 4*deviation a n by omega)
  have upper' : 4*(deviation a n:ℝ) ≤ (loss (17+r+1) 0:ℝ)+393219 := by
    exact_mod_cast (show 4*deviation a n ≤ loss (17+r+1) 0+393219 by omega)
  have big := high p hr
  have grow := (at_zero p (r+1)).2
  rw [← Nat.add_assoc,pow_succ] at grow
  have xle := mul_le_mul_of_nonneg_left p.bounds.2 (pow_nonneg p.pos.le r)
  constructor
  · linarith [(at_zero p r).1]
  · linarith

theorem exact_growth {a : ℕ → ℤ} (h : form.Run a) :
    ∃! x : ℝ, Root x ∧ x^6 < 2^5 ∧ ∀ r : ℕ, 64 ≤ r → ∀ n : ℕ,
      2^(17+r) ≤ n → n < 2^(17+r+1) →
      x^r ≤ 1000000*(deviation a n:ℝ) ∧ (deviation a n:ℝ) ≤ 10000000000000*x^r := by
  obtain ⟨z,hz,un⟩ := root_unique
  exact ⟨z,⟨hz,hz.sixth,fun _ hr _ hl hu => power_bounds h hz hr hl hu⟩,fun y hy => un y hy.1⟩

end Greedy.Index
