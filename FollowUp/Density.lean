module

public import FollowUp.Discrepancy

/-!
# Selected-term counts and natural density

The natural density is expressed in a denominator-cleared epsilon
form. The estimate holds for every positive integer tolerance K,
with a concrete (coarse) threshold. No limiting theorem about
automata is needed.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Several

variable {a : ℕ → ℤ} {F G : Form}

theorem Run.count_gap (h : Run F G a) {i : ℕ} {x : ℤ}
    (lo : a i ≤ x) (hi : x < a (i+1)) : countTerms a x = (i:ℤ)+1 := by
  have eq : (range x.toNat).filter (fun t => a t ≤ x) = range (i+1) := by
    ext j
    simp only [mem_filter,mem_range]
    constructor
    · exact fun hj => h.inc.lt_iff_lt.mp (hj.2.trans_lt hi)
    intro hj
    have he := (h.inc.monotone (show j ≤ i by omega)).trans lo
    have := h.growth j
    exact ⟨by omega,he⟩
  simp [countTerms,eq]

/-- A(x)/x tends to p/q, written with integer tolerances. -/
def HasDensity (a : ℕ → ℤ) (p q : ℕ) : Prop :=
  0 < q ∧ ∀ K : ℕ, 0 < K → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    (K:ℤ)*|(q:ℤ)*countTerms a x - (p:ℤ)*x| ≤ x

theorem HasDensity.cauchy {p q : ℕ} (d : HasDensity a p q) : DensityCauchy a := by
  intro K kpos
  obtain ⟨N,b⟩ := d.2 (2*K.toNat) (by omega)
  refine ⟨N,fun x hx y hy => ?_⟩
  have xp : 0 ≤ x := by omega
  have yp : 0 ≤ y := by omega
  have bx := b x.toNat (by omega)
  have by' := b y.toNat (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg kpos.le,
    Int.toNat_of_nonneg xp] at bx
  rw [Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg kpos.le,
    Int.toNat_of_nonneg yp] at by'
  have lx := mul_le_mul_of_nonneg_left bx yp
  have ly := mul_le_mul_of_nonneg_left by' xp
  have eq : (q:ℤ)*(x*countTerms a y - y*countTerms a x) =
      x*(q*countTerms a y - p*y) - y*(q*countTerms a x - p*x) := by ring
  have tr := abs_sub (x*((q:ℤ)*countTerms a y - p*y)) (y*((q:ℤ)*countTerms a x - p*x))
  rw [← eq,abs_mul,abs_mul x,abs_mul y,abs_of_nonneg xp,abs_of_nonneg yp,
    abs_of_nonneg (Int.natCast_nonneg q)] at tr
  have scaled := mul_le_mul_of_nonneg_left tr kpos.le
  have qp : (1:ℤ) ≤ q := by have := d.1; omega
  have up := mul_le_mul_of_nonneg_right qp
    (show 0 ≤ K*|x*countTerms a y - y*countTerms a x| by positivity)
  linarith

end Greedy.Several

namespace Greedy.Decimal.Count
open Several

variable {a : ℕ → ℤ}

theorem complement (h : Process 3 a) (n : ℕ) :
    countTerms a n + H a n = (n:ℤ) := by
  induction n with
  | zero => have : H a 0 = 0 := rfl; simp [countTerms,this]
  | succ n ih =>
    obtain ⟨j,lo,hi⟩ := h.bracket (x := ↑(n+1)) (by omega)
    have upper := h.count_gap lo hi
    rw [H_succ]
    rcases eq_or_lt_of_le lo with eq|lt
    · have zero : bit a (n+1) = 0 := by unfold bit; rw [ite_eq_left (show Occurs a ↑(n+1) from ⟨j,eq⟩)]
      have prev : countTerms a n = j := by
        cases j with
        | zero =>
          rw [h.first] at eq
          rw [show n = 0 by omega]
          simp [countTerms]
        | succ i =>
          have l := h.inc (show i < i+1 by omega)
          rw [h.count_gap (i := i) (by omega) (by omega)]
          omega
      rw [zero]
      omega
    have no := h.between lt hi
    have one : bit a (n+1) = 1 := by unfold bit; rw [ite_eq_right no]
    have prev := h.count_gap (x := n) (i := j) (by omega) (by omega)
    rw [one]
    omega

theorem selected_bounds (h : Process 3 a) {k x : ℕ} (hx : x < 10^k) :
    |3630*countTerms a x - 3299*(x:ℤ)| ≤ 15000*(k:ℤ)^2 := by
  have eq : 3630*countTerms a x - 3299*(x:ℤ) = -C a x := by
    unfold C
    have := complement h x
    omega
  rw [eq,abs_neg]
  exact (bounds h k x hx).2

theorem selected_sharp (h : Process 3 a) {k : ℕ} (hk : 0 < k) :
    33*endpoint k+1 = 100^k ∧
    3630*countTerms a (endpoint k) - 3299*(endpoint k:ℤ) =
      330*(k:ℤ)^2 + 300*k + 363 := by
  have f := sharp h hk
  unfold C at f
  have := complement h (endpoint k)
  exact ⟨endpoint_eq k,by omega⟩

theorem cube (k : ℕ) : (k+1)^3 ≤ 10^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have up := Nat.pow_le_pow_left (show k+1+1 ≤ 2*(k+1) by omega) 3
    rw [mul_pow] at up
    rw [pow_succ (10:ℕ) k]
    omega

theorem density (h : Process 3 a) : HasDensity a 3299 3630 := by
  refine ⟨by decide,fun K _ => ⟨10^(15000*K),?_⟩⟩
  intro x hx
  let k := Nat.log 10 x
  have lx : 15000*K ≤ k := Nat.le_log_of_pow_le (by decide) hx
  have px : 0 < x := (Nat.pow_pos (by decide : 0 < (10:ℕ))).trans_le hx
  have upper : x < 10^(k+1) := Nat.lt_pow_of_log_lt (by decide) (by unfold k; omega)
  have lower : 10^k ≤ x := Nat.pow_log_le_self 10 px.ne'
  have lim : K*(15000*(k+1)^2) ≤ x := by
    calc
      _ = (15000*K)*(k+1)^2 := by ring
      _ ≤ (k+1)*(k+1)^2 := Nat.mul_le_mul_right _ (by omega)
      _ = (k+1)^3 := by ring
      _ ≤ 10^k := cube k
      _ ≤ x := lower
  have cast := (Int.ofNat_le.mpr lim)
  push_cast at cast
  have est := selected_bounds h upper
  push_cast at est ⊢
  exact (mul_le_mul_of_nonneg_left est (Int.natCast_nonneg _)).trans cast

end Greedy.Decimal.Count
