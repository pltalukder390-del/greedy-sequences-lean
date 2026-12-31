module

public import FollowUp.Thirds

/-!
# One missing positive integer beyond the adjacent-pair outputs

No global generation hypothesis is needed. Purity and the one-exception
condition concern only a bounded interval of values.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.LongPair
open Thirds (seq)

def pair (a : ℕ → ℤ) (i : ℕ) := a i + a (i+1)
def Extra (a : ℕ → ℤ) (x : ℤ) := 0 < x ∧ ¬ Occurs a x ∧ ¬ Occurs (pair a) x
def Pure (a : ℕ → ℤ) (L : ℤ) := ∀ x ≤ L, ¬ Extra a x
def Single (a : ℕ → ℤ) (L : ℤ) := ∀ x ≤ L, ∀ y ≤ L, Extra a x → Extra a y → x=y

structure Side (a : ℕ → ℤ) : Prop where
  pos : ∀ i, 0 < a i
  inc : StrictMono a
  avoid : ∀ i j, pair a i ≠ a j

variable {a : ℕ → ℤ} {L x : ℤ} {i n : ℕ}

theorem seq_sum (i : ℕ) : pair seq i = 3*((i:ℤ)+1) := by
  unfold pair seq
  omega

namespace Side
variable (h : Side a)
include h

theorem pairs : StrictMono (pair a) := by
  intro i j lt
  exact add_lt_add (h.inc lt) (h.inc (by omega))

theorem earlier (l : pair a i ≤ x) (u : x ≤ a n) : i+1 < n :=
  h.inc.lt_iff_lt.mp (lt_of_lt_of_le (show a (i+1)<pair a i by
    unfold pair
    have := h.pos i
    omega) (l.trans u))

theorem pure (p : Pure a L) (hi : a n ≤ L) : a n=seq n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have past (i : ℕ) (lt : i < n) : a i=seq i :=
      ih i lt ((h.inc lt).le.trans hi)
    have fs (j : ℕ) (lt : j+1 < n) : pair a j=3*((j:ℤ)+1) := by
      rw [pair,past _ (by omega),past _ lt]
      exact seq_sum j
    have base := h.pos n
    have low (i : ℕ) (lt : i < n) : seq i < a n := by
      rw [← past _ lt]
      exact h.inc lt
    rcases lt_trichotomy (a n) (seq n) with u|eq|u
    · have gap : 2 ≤ n ∧ 3 ∣ a n := by
        by_cases t : n=0
        · subst n; unfold seq at u; omega
        have v := low (n-1) (by omega)
        unfold seq at u v
        obtain ⟨m,par⟩ : ∃ m : ℕ, n=2*m ∨ n=2*m+1 := ⟨n/2,by omega⟩
        rcases par with par|par <;> omega
      let j := (a n / 3 - 1).toNat
      have ht : j+1 < n := by unfold seq at u; unfold j; omega
      exact (h.avoid j n (by rw [fs j ht]; unfold j; omega)).elim
    · exact eq
    exfalso
    apply p (seq n) (by omega)
    refine ⟨by unfold seq; omega,?_,?_⟩
    · rintro ⟨j,v⟩
      have lt := h.inc.lt_iff_lt.mp (v.trans_lt u)
      rw [past _ lt] at v
      unfold seq at v
      omega
    rintro ⟨j,v⟩
    have lt := h.earlier v.le u.le
    rw [fs _ lt] at v
    unfold seq at v
    omega

end Side
end Greedy.LongPair
