module

public import Conjectures.Index.Root

/-!
# A positive eigenvector of the digit transition sum

Evaluate all coefficient rows in parallel by Horner's rule. Once the
first seven rows have been processed, the positive leading contribution
dominates every possible subsequent negative coefficient.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Index

def poly (x : ℝ) (s : State) : ℕ → ℝ
  | 0 => vec 0 s
  | i+1 => x * poly x s i + vec (i+1) s

def V (x : ℝ) (s : State) : ℝ := poly x s 22

theorem intertwine (x : ℝ) (s : State) (i : ℕ) (hi : i < 23) :
    poly x (go s 0) i + poly x (go s 1) i =
    x*poly x s i + vec (i+1) s - horner x (i+1)*vec 0 s := by
  induction i with
  | zero =>
    rw [poly,poly,poly,vec_next _ hi,horner,horner]
    push_cast
    ring
  | succ i ih =>
    have h := ih (by omega)
    rw [poly,poly,poly,vec_next _ hi,horner]
    push_cast
    linarith [congrArg (fun t => x*t) h]

variable {x : ℝ}

theorem eigen (p : Root x) (s : State) : V x (go s 0) + V x (go s 1) = x * V x s := by
  have e := intertwine x s 22 (by decide)
  have z : horner x (22+1) = 0 := p.zero
  rw [z, show vec (22+1) s = 0 by rfl,Int.cast_zero,add_zero,zero_mul,sub_zero] at e
  exact e

theorem lead_nonneg (s : State) : (0:ℝ) ≤ vec 0 s := by
  exact_mod_cast (vec_bound 0 (by decide) s).2.2 (by decide)

theorem lower_head (p : Root x) (s : State) (i : ℕ) (hi : i ≤ 6) :
    x^i*vec 0 s ≤ poly x s i := by
  induction i with
  | zero => simp [poly]
  | succ i ih =>
    have v : (0:ℝ) ≤ vec (i+1) s := by
      exact_mod_cast (vec_bound (i+1) (by omega) s).2.2 hi
    have xp : 0 ≤ x := by linarith [p.bounds.1]
    rw [pow_succ,poly]
    linarith [mul_le_mul_of_nonneg_left (ih (by omega)) xp]

theorem lower_tail (p : Root x) (s : State) (i : ℕ) (hl : 6 ≤ i) (hu : i < 23) :
    20*(vec 0 s:ℝ) ≤ poly x s i := by
  have pos := lead_nonneg s
  induction i, hl using Nat.le_induction with
  | base =>
    have high : (20:ℝ) ≤ x^6 :=
      (show (20:ℝ) ≤ (7/4:ℝ)^6 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) p.bounds.1 _)
    exact (mul_le_mul_of_nonneg_right high pos).trans (lower_head p s 6 le_rfl)
  | succ i hl ih =>
    have low : -(14*(vec 0 s:ℝ)) ≤ vec (i+1) s := by
      exact_mod_cast (vec_bound _ hu s).1
    have prior := ih (by omega)
    have nn : 0 ≤ poly x s i := by linarith
    rw [poly]
    linarith [mul_le_mul_of_nonneg_right p.bounds.1 nn]

theorem upper (p : Root x) (s : State) (i : ℕ) (hi : i < 23) :
    poly x s i ≤ (15 * 2^i - 14) * vec 0 s := by
  induction i with
  | zero => simp [poly]; ring_nf; exact le_rfl
  | succ i ih =>
    have prior := ih (by omega)
    have pos : 0 ≤ (15 * (2:ℝ)^i - 14) * vec 0 s := by
      have h : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
      exact mul_nonneg (by linarith) (lead_nonneg s)
    have v : (vec (i+1) s : ℝ) ≤ 14*(vec 0 s:ℝ) := by
      exact_mod_cast (vec_bound _ hi s).2.1
    have xp : 0 ≤ x := by linarith [p.bounds.1]
    have bd := mul_le_mul_of_nonneg_left prior xp
    have bd' := mul_le_mul_of_nonneg_right p.bounds.2 pos
    rw [poly,pow_succ]
    linarith

theorem comparable (p : Root x) (s : State) :
    (loss 17 s:ℝ) ≤ V x s ∧ V x s ≤ 500000000 * loss 17 s := by
  obtain ⟨h1,h2⟩ := vec_compare s
  have lo : 5 * (loss 17 s:ℝ) ≤ vec 0 s := by exact_mod_cast h1
  have hi : (vec 0 s:ℝ) ≤ 7 * loss 17 s := by exact_mod_cast h2
  have nn : (0:ℝ) ≤ loss 17 s := by exact_mod_cast (bounds17 s).1
  unfold V
  constructor
  · linarith [lower_tail p s 22 (by decide) (by decide)]
  · linarith [upper p s 22 (by decide)]

theorem exponential (p : Root x) (k : ℕ) (s : State) :
    (loss (17+k) s:ℝ) ≤ x^k * V x s ∧
    x^k * V x s ≤ 500000000 * loss (17+k) s := by
  induction k generalizing s with
  | zero => simpa using comparable p s
  | succ k ih =>
    have a := ih (go s 0)
    have b := ih (go s 1)
    rw [← Nat.add_assoc,loss_succ,pow_succ,mul_assoc,← eigen p, mul_add,Int.cast_add]
    constructor <;> linarith

end Greedy.Index
