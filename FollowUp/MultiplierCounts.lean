module

public import FollowUp.MultiplierMachine

/-!
# Counting the redundant multipliers

The half-open convention [0,N) makes complete radix blocks exact.
The error from the limiting density grows at most linearly with the
number of digits, and at N=b^k it has an explicit linear term.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Dilations

open Spectral
variable {t : ℕ}

noncomputable def acceptBit (t n : ℕ) : ℤ := by
  classical
  exact if Admissible t n then 1 else 0

noncomputable def amount (t N : ℕ) : ℤ := ∑ i ∈ range N, acceptBit t i

def rich (t : ℕ) : ℤ := ∑ r ∈ range (radix t), if Good t r then (1:ℤ) else 0

theorem rich_bounds (t : ℕ) : 0 ≤ rich t ∧ rich t ≤ radix t := by
  unfold rich
  rw [sum_boole]
  have up := card_filter_le (range (radix t)) (Good t)
  rw [card_range] at up
  exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr up⟩

theorem bits_of_digit (ht : 2 ≤ t) (n : ℕ) {r : ℕ} (lt : r < radix t) :
    acceptBit t (radix t*n+r) =
      (if r = 0 then acceptBit t n else 0) +
      (if r = 1 then (if n = 0 then 1 else 0) else 0) +
      (if Good t r then 1 else 0) := by
  by_cases rz : r = 0
  · subst r
    have nz : ¬ Good t 0 := by unfold Good; omega
    rw [add_zero,ite_eq_left rfl,ite_eq_right (by decide : (0:ℕ) ≠ 1),ite_eq_right nz,
      add_zero,add_zero]
    have e := strip_zero ht n
    unfold acceptBit
    split_ifs <;> tauto
  have e := last_nonzero ht n (show 0 < r by omega) lt
  rw [ite_eq_right rz,zero_add]
  have one : ¬ Good t 1 := by simp [Good]
  unfold acceptBit
  by_cases eq : r = 1
  · subst r
    rw [ite_eq_left rfl,ite_eq_right one,add_zero]
    split_ifs <;> tauto
  rw [ite_eq_right eq,zero_add]
  split_ifs <;> tauto

theorem block_amount (ht : 2 ≤ t) (n : ℕ) :
    amount t (radix t*(n+1)) = amount t (radix t*n) +
      (acceptBit t n + (if n = 0 then 1 else 0) + rich t) := by
  have hb := base_lb ht
  unfold amount
  rw [mul_add,mul_one,sum_range_add]
  congr 1
  calc
    _ = ∑ r ∈ range (radix t),
        ((if r = 0 then acceptBit t n else 0) +
        (if r = 1 then (if n = 0 then 1 else 0) else 0) +
        (if Good t r then 1 else 0)) :=
      sum_congr rfl (fun r hr => bits_of_digit ht n (mem_range.mp hr))
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',
        ite_eq_left (mem_range.mpr (show 0 < radix t by omega)),
        ite_eq_left (mem_range.mpr (show 1 < radix t by omega))]
      rfl

theorem amount_radix (ht : 2 ≤ t) (n : ℕ) :
    amount t (radix t*n) = amount t n + rich t*n + (if n = 0 then 0 else 1) := by
  induction n with
  | zero => simp [amount]
  | succ n ih =>
    rw [block_amount ht,ih,show amount t (n+1) = amount t n+acceptBit t n by
      unfold amount; rw [sum_range_succ],ite_eq_right (by omega : n+1 ≠ 0),Nat.cast_succ]
    by_cases hn : n = 0 <;> simp [hn] <;> ring

noncomputable def error (t n : ℕ) : ℤ :=
  ((radix t:ℤ)-1)*amount t n - rich t*n

theorem error_radix (ht : 2 ≤ t) (n : ℕ) :
    error t (radix t*n) = error t n + if n = 0 then 0 else (radix t:ℤ)-1 := by
  unfold error
  rw [amount_radix ht,Nat.cast_mul]
  split <;> ring

theorem exact_power (ht : 2 ≤ t) (k : ℕ) :
    ((radix t:ℤ)-1)*amount t (radix t^k) =
      rich t*((radix t:ℤ)^k-1)+k*((radix t:ℤ)-1) := by
  have e : error t (radix t^k) = (k:ℤ)*((radix t:ℤ)-1) - rich t := by
    induction k with
    | zero => simp [error,amount,acceptBit,zero_bad ht]
    | succ k ih =>
      have hb := base_lb ht
      have pos : 0 < radix t^k := by positivity
      rw [pow_succ',error_radix ht,ih,ite_eq_right pos.ne',Nat.cast_succ]
      ring
  unfold error at e
  rw [Nat.cast_pow] at e
  linarith

theorem amount_interval (t n r : ℕ) :
    0 ≤ amount t (n+r)-amount t n ∧ amount t (n+r)-amount t n ≤ r := by
  unfold amount
  rw [sum_range_add,add_sub_cancel_left]
  constructor
  · exact sum_nonneg fun _ _ => by unfold acceptBit; split <;> omega
  calc
    _ ≤ ∑ _ ∈ range r, (1:ℤ) := sum_le_sum fun _ _ => by unfold acceptBit; split <;> omega
    _ = _ := by simp

theorem error_digit (ht : 2 ≤ t) (n : ℕ) {r : ℕ} (hr : r < radix t) :
    |error t (radix t*n+r) - error t n| ≤ (radix t:ℤ)^2 := by
  let b := (radix t:ℤ)
  have b4 : 4 ≤ b := by unfold b; have := base_lb ht; omega
  have r1 : (r:ℤ) ≤ b-1 := by unfold b; omega
  have u := error_radix ht n
  let inc := amount t (radix t*n+r)-amount t (radix t*n)
  have ie : 0 ≤ inc ∧ inc ≤ r := amount_interval t (radix t*n) r
  have rg : 0 ≤ rich t ∧ rich t ≤ b := rich_bounds t
  have eq : error t (radix t*n+r)-error t n =
      (error t (radix t*n)-error t n)+(b-1)*inc-rich t*r := by
    unfold error b inc
    push_cast
    ring
  have step : 0 ≤ error t (radix t*n)-error t n ∧ error t (radix t*n)-error t n ≤ b-1 := by
    rw [u]
    change 0 ≤ error t n + (if n = 0 then 0 else b - 1) - error t n ∧ _
    split <;> omega
  have high := mul_le_mul (show b-1 ≤ b by omega) (ie.2.trans r1) ie.1 (by omega)
  have low := mul_le_mul rg.2 (show (r:ℤ) ≤ b by omega) (Int.natCast_nonneg r) (by omega)
  have iq := mul_nonneg (show 0 ≤ b-1 by omega) ie.1
  have rp := mul_nonneg rg.1 (Int.natCast_nonneg r)
  rw [eq,abs_le]
  change -(b^2) ≤ _ ∧ _ ≤ b^2
  constructor <;> linarith

theorem count_bound (ht : 2 ≤ t) (k n : ℕ) (small : n < radix t^k) :
    |error t n| ≤ (k:ℤ)*(radix t:ℤ)^2 := by
  have hb := base_lb ht
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using small
    simp [this,error,amount]
  | succ k ih =>
    have p : 0 < radix t := by omega
    have d := ih (n/radix t) ((Nat.div_lt_iff_lt_mul p).mpr (by rwa [pow_succ] at small))
    have v := error_digit ht (n/radix t) (Nat.mod_lt n p)
    rw [Nat.div_add_mod] at v
    have abs := abs_add_le (error t n-error t (n/radix t)) (error t (n/radix t))
    rw [sub_add_cancel] at abs
    rw [Nat.cast_succ]
    linarith

end Greedy.Dilations
