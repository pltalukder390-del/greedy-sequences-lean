module

public import FollowUp.EvenSuffix
public import FollowUp.OddSuffix
public import FollowUp.RadixChoice

/-!
# Nonautomatic membership for incomparable odd multipliers

This gives a family for Thanh, volume 1, §1.9.6, question 5 and
volume 2, §12.1, question 11. It concerns sums 4p,4q. In particular
it does not decide the special case of sums 2 and 3.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.TwoScales
open Several

variable {p q b N : ℕ} {a : ℕ → ℤ}

def budget (p q N : ℕ) := oddBound p q N + evenBound p N

theorem Pair.separate (h : Pair p q a) (nd : ¬ q ∣ p)
    (room : HasRoom b (4*p) (budget p q N)) :
    ∃ L, Separated (fun x => Occurs a x) (b^L) N := by
  obtain ⟨L,t,C,e,rem,lt⟩ := room
  refine ⟨L,?_⟩
  rw [e]
  unfold budget at lt
  by_cases d : 4 ∣ C
  · have np : ¬ p ∣ C := fun u => rem ((four_coprime h.left).symm.mul_dvd_of_dvd_of_dvd d u)
    exact h.odd_separation nd t N (by omega) np
  exact h.even_separation t N (by omega) d

theorem Pair.unbounded (h : Pair p q a) (l : ¬ p ∣ q) (r : ¬ q ∣ p)
    (hb : 1 < b) (N : ℕ) :
    ∃ L, Separated (fun x => Occurs a x) (b^L) N := by
  have pp := h.left.pos
  have pq := h.right.pos
  have ne : p ≠ q := fun e => l (e ▸ dvd_refl p)
  rcases large_factor hb (show 1 < 4*p by omega) (show 1 < 4*q by omega)
    (fun _ => no_equal_powers h.left h.right ne) (budget p q N) (budget q p N) with u|u
  · exact h.separate r u
  exact h.swap.separate l u

theorem Pair.nonautomatic (h : Pair p q a) (l : ¬ p ∣ q) (r : ¬ q ∣ p) (b : ℕ) :
    ¬ Automatic b (fun x => Occurs a x) := by
  intro aut
  exact nonautomatic_of_separated (h.unbounded l r aut.1) aut

end Greedy.TwoScales
