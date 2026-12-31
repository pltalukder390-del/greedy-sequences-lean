module

public import FollowUp.Window
public import FollowUp.FiftyFour
public import FollowUp.ResidueCriterion

/-!
# The two outside positions of the forced window really vary

The three witnesses are checked against the exact greedy word. We
also give the test for all dyadic classes of this second sequence.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Binary.TU
open ShortGaps Several

variable {a : ℕ → ℤ} {b k r : ℕ}

theorem recurrent : machine.Recurs := by
  refine ⟨fun i => ⟨witness i,reachable i⟩,?_,⟨4,9,by decide,by decide,rfl⟩⟩
  decide +kernel

theorem all_criterion (h : Run T U a) (lt : r < 2^k) :
    Full (fun n => Occurs a n) k r ↔ machine.TestFull k r :=
  recurrent.full (correct h) lt

theorem tail_criterion (h : Run T U a) (lt : r < 2^k) :
    Tail (fun n => Occurs a n) k r ↔ machine.TestTail k r :=
  recurrent.tail (correct h) lt

def EndAt (a : ℕ → ℤ) (b : ℤ) :=
  b%2=0 ∧ ∃ i, a i=b-3 ∧ a (i+1)=b

abbrev EndTest (b : ℕ) :=
  2 < b ∧ b%2=0 ∧ ¬ machine.word (b-2) = true ∧ ¬ machine.word (b-1) = true

theorem test_end (h : Run T U a) (t : EndTest b) : EndAt a b := by
  obtain ⟨p,e,l,r⟩ := t
  rw [← correct h,Int.natCast_sub (by omega : 2 ≤ b),Nat.cast_ofNat] at l
  rw [← correct h,Int.natCast_sub (by omega : 1 ≤ b),Nat.cast_one] at r
  obtain ⟨i,lo,hi⟩ := h.bracket (x := (b:ℤ)-2) (by omega)
  have v : a i ≠ (b:ℤ)-2 := fun f => l ⟨i,f⟩
  have w : a (i+1) ≠ (b:ℤ)-1 := fun f => r ⟨i+1,f⟩
  have := gapTU h i
  exact ⟨by omega,i,by omega,by omega⟩

set_option maxRecDepth 8192 in
theorem boundary (h : Run T U a) :
    (EndAt a 226 ∧ Occurs a (226-10) ∧ ¬ Occurs a (226+9)) ∧
    (EndAt a 738 ∧ Occurs a (738-10) ∧ Occurs a (738+9)) ∧
    (EndAt a 902 ∧ ¬ Occurs a (902-10) ∧ ¬ Occurs a (902+9)) := by
  refine ⟨⟨test_end (b := 226) h (by decide +kernel),
    (correct h 216).mpr (by decide +kernel),mt (correct h 235).mp (by decide +kernel)⟩,
    ⟨test_end (b := 738) h (by decide +kernel),
    (correct h 728).mpr (by decide +kernel),(correct h 747).mpr (by decide +kernel)⟩,
    ⟨test_end (b := 902) h (by decide +kernel),
    mt (correct h 892).mp (by decide +kernel),mt (correct h 911).mp (by decide +kernel)⟩⟩

theorem maximal_window (h : Run T U a) :
    (∀ b, EndAt a b → Window a b) ∧
    (∃ u v, EndAt a u ∧ EndAt a v ∧ Occurs a (u-10) ∧ ¬ Occurs a (v-10)) ∧
    (∃ u v, EndAt a u ∧ EndAt a v ∧ Occurs a (u+9) ∧ ¬ Occurs a (v+9)) := by
  obtain ⟨⟨e,f,g⟩,⟨k,_,l⟩,⟨m,n,_⟩⟩ := boundary h
  refine ⟨?_,⟨226,902,e,m,f,n⟩,⟨738,226,k,e,l,g⟩⟩
  rintro b ⟨ev,i,u,rfl⟩
  exact even_gap h i (by omega) ev

end Greedy.Binary.TU
