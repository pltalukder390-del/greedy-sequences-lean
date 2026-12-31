module

public import FollowUp.BilateralSeeds
import Mathlib.Tactic.NormNum

/-!
# Continuation of a positive half of the centred sequence

On the proposed half, the endpoint sum at distance three covers the
multiples 6,9,12,... . Every window crossing zero is checked separately.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral
open Thirds

variable {b : ℤ → ℤ} {e j : ℕ}

structure Start (e j : ℕ) (b : ℤ → ℤ) : Prop where
  pattern : Pattern 3 e j b
  le : j ≤ e
  first : b 0=1 ∧ b 1=2 ∧ b 2=4
  crosses : ∀ k : ℤ, k < 0 → rightSum e j b k ≤ 4 ∨ 3 ∣ rightSum e j b k
  future : ∀ k, 3 ∣ seq k + seq (k+j) + seq (k+e)

theorem seq_two (k : ℕ) : seq (k+2) = seq k+3 := by unfold seq; omega
theorem seq_four (k : ℕ) : seq (k+4) = seq k+6 := by
  rw [show k+4=k+2+2 by omega,seq_two,seq_two]
  omega

theorem start_two (p : Pattern 3 2 0 b) : Start 2 0 b := by
  obtain ⟨_,_,_,f⟩ := initial_two p
  refine ⟨p,by decide,f,?_,?_⟩
  · intro k hk
    have := p.negative hk
    have := p.inc.monotone (show k+↑(2:ℕ) ≤ 2 by omega)
    unfold rightSum
    simp only [Nat.cast_zero,add_zero]
    omega
  intro k
  rw [Nat.add_zero,seq_two]
  omega

theorem start_four (p : Pattern 3 4 j b) (even : j=0 ∨ j=2 ∨ j=4) : Start 4 j b := by
  obtain ⟨_,n3,n2,n1,f0,f1,f2,f3⟩ := initial_four p even
  refine ⟨p,by omega,⟨f0,f1,f2⟩,?_,?_⟩
  · intro k hk
    unfold rightSum
    rcases (show k= -1 ∨ k= -2 ∨ k ≤ -3 by omega) with rfl|rfl|low
    · rcases even with rfl|rfl|rfl <;> norm_num [n1,f1,f3]
    · rcases even with rfl|rfl|rfl <;> norm_num [n2,f0,f2]
    have := p.inc.monotone low
    have := p.inc.monotone (show k+(j:ℤ) ≤ 1 by omega)
    have := p.inc.monotone (show k+↑(4:ℕ) ≤ 1 by omega)
    omega
  intro k
  rcases even with rfl|rfl|rfl <;> simp only [Nat.add_zero,seq_two] <;> omega

theorem Start.continue_right (s : Start e j b) (n : ℕ) : b n = seq n := by
  have p := s.pattern
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n<3
    · rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
      · exact s.first.1
      · exact s.first.2.1
      exact s.first.2.2
    have past (k : ℤ) (lo : 0 ≤ k) (hi : k < n) :
        b k = (3*k+2)/2 := by
      have v := ih k.toNat (by omega)
      unfold seq at v
      rwa [Int.toNat_of_nonneg lo] at v
    have prev := past (n-1) (by omega) (by omega)
    have rise := p.inc (show (n:ℤ)-1 < n by omega)
    have lb : seq n ≤ b n := by
      by_contra! lt
      let k : ℤ := n/2-2
      have facts : 0 ≤ k ∧ k+3 < n ∧ b n = 3*(k+2) := by
        unfold k
        unfold seq at lt
        omega
      have v := p.avoidF k n
      unfold leftSum at v
      rw [past k facts.1 (by omega),past (k+↑(3:ℕ)) (by omega) (by omega)] at v
      omega
    by_contra bad
    have gt := lt_of_le_of_ne lb (Ne.symm bad)
    have before : b ((n:ℤ)-1) < seq n := by unfold seq; omega
    have missing := p.between before (by rwa [sub_add_cancel] : seq n < b ((n:ℤ)-1+1))
    have pos : 4 < seq n := by unfold seq; omega
    have nd : ¬ 3 ∣ seq n := by unfold seq; omega
    rcases p.cover _ missing with ⟨k,v⟩|⟨k,v⟩
    · unfold leftSum at v
      have lo : 0 ≤ k := by
        by_contra! neg
        have := p.negative neg
        have := p.inc.monotone (show k+↑(3:ℕ) ≤ 2 by omega)
        have := s.first.2.2
        omega
      have hi : k+↑(3:ℕ) < n := p.inc.lt_iff_lt.mp (by have := p.positive lo; omega)
      rw [past k lo (by omega),past (k+↑(3:ℕ)) (by omega) hi] at v
      have : seq n = 3*k+6 := by omega
      omega
    have lo : 0 ≤ k := by
      by_contra! neg
      have := s.crosses k neg
      omega
    have le := s.le
    unfold rightSum at v
    have hi : k+e < n := p.inc.lt_iff_lt.mp (by
      have := p.positive lo
      have := p.positive (show 0 ≤ k+j by omega)
      omega)
    rw [past k lo (by omega),past (k+j) (by omega) (by omega),past (k+e) (by omega) hi] at v
    have f := s.future k.toNat
    unfold seq at f
    push_cast at f
    rw [Int.toNat_of_nonneg lo] at f
    omega

end Greedy.Bilateral
