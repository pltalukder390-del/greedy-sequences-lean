module

public import FollowUp.Interlace

/-!
# Interlacing controls the difference of the two sums

A surplus of at least two terms on the positive side overshoots the
available negative endpoint. With equal counts it cannot get as far
as that endpoint, and purity would force a nonpositive difference.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.LongPair
open Thirds (seq)
open Finset

def total (a : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range n, a i

variable {u v a : ℕ → ℤ} {p q n : ℕ} {w : ℤ}

theorem total_step (a : ℕ → ℤ) (n : ℕ) : total a (n+1)=total a n+a n := sum_range_succ _ _

theorem total_mono : Monotone (total seq) :=
  (strictMono_nat_of_lt_succ (f := total seq) fun n => by
    rw [total_step]
    have := Thirds.base.pos n
    omega).monotone

theorem Side.totals (h : Side a) (s : Single a (a n)) :
    total seq n ≤ total a n ∧ total a n+1 ≤ total seq (n+1) := by
  have est (i : ℕ) (hi : i ∈ range n) :=
    h.interlace s ((h.inc (mem_range.mp hi)).le)
  refine ⟨sum_le_sum (fun i hi => (est i hi).1),?_⟩
  have z := sum_le_sum (s := range n) (fun i hi => (est i hi).2)
  unfold total
  rw [sum_range_succ' seq,show seq 0=1 by decide]
  exact add_le_add_left z _

theorem Side.pure_total (h : Side a) (s : Pure a (a n)) : total a n=total seq n := by
  exact sum_congr rfl fun i hi => h.pure s (h.inc (mem_range.mp hi)).le

theorem one_more (a : Side u) (b : Side v) (su : Single u (u p)) (sv : Single v (v q))
    (eq : w=total v q-total u p) (pos : 0 < w) (bound : w ≤ u p)
    (clean : w < u p → Pure v (v q)) : q=p+1 := by
  obtain ⟨l,r⟩ := a.totals su
  obtain ⟨l',r'⟩ := b.totals sv
  have endpoint := a.interlace su le_rfl
  have lower : p ≤ q := by
    by_contra! t
    have := total_mono (show q+1 ≤ p by omega)
    omega
  have upper : q ≤ p+1 := by
    by_contra! t
    have v0 := total_mono (show p+1+1 ≤ q by omega)
    rw [total_step seq (p+1)] at v0
    omega
  by_contra bad
  have eqn : q=p := by omega
  subst q
  rw [total_step] at r'
  have low : w < u p := by omega
  have same := b.pure_total (clean low)
  omega

end Greedy.LongPair
