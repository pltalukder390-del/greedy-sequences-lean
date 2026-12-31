module

public import FollowUp.PairHeart

/-!
# Reduction from k to floor((k-1)/4)
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Pairs
open Finset Extremal
open Thirds (seq)

variable {k : ℕ} {B R S : Finset ℤ}

def root (k : ℕ) (S : Finset ℤ) := cut S (stop (smaller k))
def stem (k : ℕ) (R : Finset ℤ) := insert (seq (half k)) R

theorem half_cases (p : 1 ≤ k) :
    half k=2*smaller k+1 ∨ half k=2*smaller k+2 := by
  unfold half smaller
  omega

theorem root_bound (p : 1 ≤ k) : (stop (smaller k):ℤ) ≤ seq (half k) := by
  rcases half_cases p with e|e
  · rw [e,(odd_end _).2]
  rw [e,even_end]
  omega

theorem Good.stem_heart (p : Good (smaller k) R) (pk : 1 ≤ k) :
    Heart (half k) (stem k R) := by
  unfold stem
  rcases half_cases pk with e|e
  · rw [e]
    have h := p.right_end.2
    rw [← (odd_end (smaller k)).2] at h
    rw [insert_eq_of_mem h]
    exact p.odd
  rw [e]
  exact p.even

theorem Good.root_stem (p : Good (smaller k) R) (pk : 1 ≤ k) :
    root k (stem k R)=R := by
  unfold root stem
  rcases half_cases pk with e|e
  · rw [e,(odd_end _).2,insert_eq_of_mem p.right_end.2,cut_eq p.within]
  rw [e,even_end]
  exact single_cut p.within (by omega)

theorem Heart.root_good (p : Heart (half k) B) : Good (smaller k) (root k B) := by
  have pk : 1 ≤ k := by have := p.pos; unfold half at this;omega
  unfold root
  rcases half_cases pk with e|e
  · rw [e] at p
    rw [cut_eq p.odd.within]
    exact p.odd
  rw [e] at p
  exact p.even

theorem Heart.stem_root (p : Heart (half k) B) : stem k (root k B)=B := by
  have pk : 1 ≤ k := by have := p.pos; unfold half at this;omega
  unfold stem root
  rcases half_cases pk with e|e
  · rw [e] at p
    rw [e,cut_eq p.odd.within,insert_eq_of_mem p.last.2.1]
  have g := p.last
  rw [show half k-1=2*smaller k+1 by omega,(odd_end _).2] at g
  rw [lower_cut p.within g,insert_erase g.2.1]

theorem Good.root_good (p : Good k S) (pk : 1 ≤ k) : Good (smaller k) (root k S) := by
  have h := (p.heart pk).root_good
  unfold root at h ⊢
  rwa [twice S (root_bound pk)] at h

theorem Good.stem_root (p : Good k S) (pk : 1 ≤ k) :
    stem k (root k S)=cut S (seq (half k)) := by
  have h := (p.heart pk).stem_root
  unfold root at h ⊢
  rwa [twice S (root_bound pk)] at h

theorem Heart.next_forbidden (p : Heart (half k) B)
    (le : 2*seq (half k)+1 ≤ seq (k+1)) : seq (half k)+1 ∈ sums B := by
  have pk : 1 ≤ k := by have := p.pos; unfold half at this;omega
  rcases half_cases pk with e|e
  · rw [e] at p ⊢
    rw [(odd_end _).2]
    exact p.odd.value_after
  unfold half smaller at e
  unfold seq half at le
  omega

end Greedy.Pairs
