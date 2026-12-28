module

public import Conjectures.Jump.Jump
public import Conjectures.Jump.Seed

/-!
# Refutation of Conjecture 1.20

For (6,-6,6,-8,-10,16,-3) the jump ending at term n_r has size
1 + 14 * 4^r. With zero-based indices,

  3 n_r = 112 * 4^r - 10 + 12 r,
  3 a(n_r) = 224 * 4^r - 32 + 15 r.

The conclusion includes existence and uniqueness, no bound on gaps
even in any tail, and failure of eventual periodicity.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Jump

variable {a : ℕ → ℤ}

theorem starts (h : form.Run a) (r : ℕ) :
    ∃ (i : ℕ) (y m : ℤ), Start a i y m ∧
      3*m = 14*4^r+1 ∧
      3*((i:ℤ)+5) = 112*4^r-10+12*r ∧
      3*y = 224*4^r-32+15*r := by
  induction r with
  | zero => exact ⟨29,64,5,first h,by decide,by decide,by decide⟩
  | succ r ih =>
    obtain ⟨i,y,m,s,hg,hn,hy⟩ := ih
    have hm := s.size
    refine ⟨_,_,_,s.next h,?_,?_,?_⟩
    all_goals rw [pow_succ]; omega

theorem jumps (h : form.Run a) (r : ℕ) :
    ∃ n : ℕ, 0 < n ∧
      3*(n:ℤ) = 112*4^r-10+12*r ∧
      3*a n = 224*4^r-32+15*r ∧
      a n - a (n-1) = 14*4^r+1 := by
  obtain ⟨i,y,m,s,hg,hn,hy⟩ := starts h r
  refine ⟨i+5,by omega,by omega,?_,?_⟩
  · rw [s.view.now,hy]
  · rw [s.view.now,show i+5-1 = i+4 by omega,s.view.prev]
    omega

theorem pow_lower (r : ℕ) : (r:ℤ)+1 ≤ 4^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ]; omega

theorem unbounded (h : form.Run a) (N : ℕ) (B : ℤ) :
    ∃ i ≥ N, B < a (i+1)-a i := by
  let r := N+B.toNat
  obtain ⟨n,hn,hi,_,hg⟩ := jumps h r
  have := pow_lower r
  have hr : r = N+B.toNat := rfl
  refine ⟨n-1,by omega,?_⟩
  rw [Nat.sub_add_cancel hn]
  omega

theorem not_periodic (h : form.Run a) : ¬ PeriodicGaps a := by
  rintro ⟨N,p,hp,period⟩
  have bound (i : ℕ) : a (i+1)-a i ≤ a (N+p) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < N+p
      · have := h.inc.monotone (show i+1 ≤ N+p by omega)
        have := h.pos i
        omega
      have he := period (i-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ i)] at he
      rw [he]
      exact ih _ (by omega)
  obtain ⟨i,_,bad⟩ := unbounded h N (a (N+p))
  exact (bound i).not_gt bad

/-- A single nonzero-ended integer form with slope 1. Its unique infinite
greedy run has arbitrarily large gaps and is not eventually periodic. -/
theorem counterexample_1_20 :
    form.d = 6 ∧ form.c 0 ≠ 0 ∧ form.slope = 1 ∧ (∃! a, form.Run a) ∧
    ∀ a, form.Run a →
      (∀ N : ℕ, ∀ B : ℤ, ∃ i ≥ N, B < a (i+1)-a i) ∧ ¬ PeriodicGaps a :=
  ⟨rfl,by decide,slope,⟨_,run,fun _ h => h.unique run⟩,
    fun _ h => ⟨unbounded h,not_periodic h⟩⟩

end Greedy.Jump
