module

public import FollowUp.StrideLocal

/-!
# Iterating a lower ratio with additive error
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

def poly (Q : Form) (s T : ℕ) (t : ℝ) :=
  ∑ j ∈ range T, (fee Q s j:ℝ)*t^(j+2)

def loss (Q : Form) (s T : ℕ) : ℤ :=
  ∑ j ∈ range T, fee Q s j*((j:ℤ)+2)

def err (Q : Form) (s T : ℕ) : ℕ → ℤ
  | 0 => 4
  | q+1 => 4+(Q.last+loss Q s T*err Q s T q)

structure Certificate (Q : Form) (s N T A : ℕ) : Prop where
  pos : 0<A
  bound : ∀ q : ℕ, q≤A → (N:ℝ)*(((q:ℝ)+1)/A) ≤
    (Q.last:ℝ)+poly Q s T ((q:ℝ)/A)

variable {Q : Form} {s N T A i n l : ℕ} {a : ℕ → ℤ} {t e : ℝ}

theorem loss_pos (f : Focus Q s N) (T : ℕ) : 0≤loss Q s T :=
  sum_nonneg fun j _ => mul_nonneg (f.fee_nonneg j) (by positivity)

theorem err_ge (f : Focus Q s N) (z : 0<Q.last) (T q : ℕ) :
    4≤err Q s T q := by
  induction q with
  | zero => exact le_rfl
  | succ q ih =>
    rw [err]
    have := loss_pos f T
    have : 0≤err Q s T q := by omega
    exact le_add_of_nonneg_right (by positivity)

theorem cascade (ht : 0≤t) (hu : t≤1) (ee : 0≤e)
    (rise : ∀ j, l≤j → j≤i → t*(diff a j:ℝ)≤(diff a (j-s):ℝ)+e)
    (k : ℕ) (far : l+s*k≤i) :
    t^k*(diff a i:ℝ) ≤ (diff a (i-s*k):ℝ)+k*e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ] at far
    have v := mul_le_mul_of_nonneg_left (ih (by omega)) ht
    have b := rise (i-s*k) (by omega) (by omega)
    rw [Nat.cast_succ,pow_succ,Nat.mul_succ,← Nat.sub_sub]
    have w := mul_le_mul_of_nonneg_right hu (show 0≤(k:ℝ)*e by positivity)
    linarith

theorem aggregate (f : Focus Q s N) (ht : 0≤t) (hu : t≤1) (ee : 0≤e)
    (rise : ∀ j, l≤j → j≤i → t*(diff a j:ℝ)≤(diff a (j-s):ℝ)+e)
    (far : l+s*(T+1)≤i) :
    poly Q s T t*(diff a i:ℝ)≤(charges Q s T a i:ℝ)+(loss Q s T:ℝ)*e := by
  rw [poly,charges,loss]
  push_cast
  rw [sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum ?_
  intro j hj
  have h := mem_range.mp hj
  have u := Nat.mul_le_mul_left s (show j+2≤T+1 by omega)
  have b := cascade ht hu ee rise (j+2) (by omega)
  rw [Nat.cast_add,Nat.cast_ofNat] at b
  have v := mul_le_mul_of_nonneg_left b (show 0≤(fee Q s j:ℝ) by exact_mod_cast f.fee_nonneg j)
  linarith

end Greedy.Mixed.Stride
