module

public import FollowUp.DriftTransfer

/-!
# Summing translated discrepancies on a long interval
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

variable {s r : ℕ} {p q C : ℤ} {D : ℕ → ℤ}

theorem Sublinear.small_average (v : Sublinear D) {x : ℕ} (xp : 0<x) :
    ∃ N : ℕ, ∀ k : ℕ, N≤k → ∃ n : ℕ, n*x≤k ∧
        |D ((k+n)*x)-D (k*x)|<(n:ℤ) := by
  let K := 10*(x:ℤ)^2
  have pk : 0<K := by unfold K; positivity
  obtain ⟨B,_,w⟩ := v K pk
  refine ⟨x+(2*B).toNat+1,?_⟩
  intro k hk
  let n := k/x
  have pos : 0<n := Nat.div_pos (by omega) xp
  have nx := Nat.div_mul_le_self k x
  refine ⟨n,nx,?_⟩
  have upper : k<2*n*x := by
    have a := (Nat.div_lt_iff_lt_mul xp).mp (show k/x<n+1 by unfold n; omega)
    have b : x≤n*x := Nat.le_mul_of_pos_left _ pos
    linarith only [a,b]
  have up : (k:ℤ)<2*n*x := by exact_mod_cast upper
  have low : (1:ℤ)≤x := by omega
  have big : 2*B<(k:ℤ)*x := lt_of_lt_of_le (by omega : 2*B<(k:ℤ))
    (le_mul_of_one_le_right (Int.natCast_nonneg k) low)
  have sum := mul_le_mul_of_nonneg_left (abs_sub (D ((k+n)*x)) (D (k*x))) pk.le
  have first := w ((k+n)*x)
  have last := w (k*x)
  push_cast at first last
  have a := mul_lt_mul_of_pos_right up (show (0:ℤ)<x by omega)
  have b := le_mul_of_one_le_right
    (show 0≤(n:ℤ)*x by positivity) low
  have c : 0<(n:ℤ)*x^2 := by positivity
  apply lt_of_mul_lt_mul_left _ pk.le
  unfold K at *
  linarith only [a,b,c,big,first,last,sum]

theorem accumulate (D : ℕ → ℤ) (V W : ℤ) {k x n : ℕ} (fits : n*x≤k)
    (inc : ∀ y : ℕ, k*x≤y → y≤k*x+k → |V-(D (y+x)-D y)|≤W) :
    |(n:ℤ)*V-(D ((k+n)*x)-D (k*x))|≤(n:ℤ)*W := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul] at fits
    have h := ih (by omega)
    have e := inc ((k+n)*x) (by rw [add_mul]; omega) (by rw [add_mul]; omega)
    rw [← Nat.add_assoc,Nat.succ_mul,Nat.cast_succ]
    rw [abs_le] at e h ⊢
    constructor <;> linarith only [h.1,h.2,e.1,e.2]

theorem small_value (D : ℕ → ℤ) (V W : ℤ) {k x n : ℕ} (fits : n*x≤k)
    (inc : ∀ y : ℕ, k*x≤y → y≤k*x+k → |V-(D (y+x)-D y)|≤W)
    (small : |D ((k+n)*x)-D (k*x)|<(n:ℤ)) :
    |V|≤W := by
  have h := accumulate D V W fits inc
  have pos : 0<(n:ℤ) := (abs_nonneg _).trans_lt small
  have e := abs_sub_le ((n:ℤ)*V) (D ((k+n)*x)-D (k*x)) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos pos] at e
  by_contra! bad
  have := mul_le_mul_of_nonneg_left (show W+1≤|V| by omega) pos.le
  linarith only [this,h,small,e]

end Greedy.Drift
