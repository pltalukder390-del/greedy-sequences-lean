module

public import FollowUp.BandStarts

/-!
# Certifying a list of gap patterns

The first word records covered starts, and the second records sums
with a start in the first period. We only need soundness of coverage
and inclusion of the true sums. No enumeration is trusted.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

def pattern (k w init : ℕ) : List (List ℕ) → ℕ × ℕ
  | [] => (0,0)
  | L::t =>
    let rest := pattern k w init t
    let c := if L.length+1 = k then starts k w L &&& init else 0
    (c ||| rest.1, (c <<< offset L) ||| rest.2)

theorem pattern_mem {k w init i : ℕ} {P : List (List ℕ)}
    (h : (pattern k w init P).1.testBit i = true) :
    ∃ L, L.length+1 = k ∧ (starts k w L).testBit i = true ∧
      (pattern k w init P).2.testBit (i+offset L) = true := by
  induction P with
  | nil => simp [pattern] at h
  | cons L P ih =>
    rw [pattern,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · by_cases e : L.length+1 = k
      · rw [ite_eq_left e,Nat.testBit_and,Bool.and_eq_true] at h
        refine ⟨L,e,h.1,?_⟩
        rw [pattern,Nat.testBit_or,Bool.or_eq_true]
        left
        rw [ite_eq_left e,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
          Nat.add_sub_cancel,Nat.testBit_and,Bool.and_eq_true]
        exact ⟨by omega,h⟩
      simp [e] at h
    obtain ⟨U,he,hs,ht⟩ := ih h
    refine ⟨U,he,hs,?_⟩
    rw [pattern,Nat.testBit_or,Bool.or_eq_true]
    exact Or.inr ht

/-- For a given list of gaps the certified output is a bit set of all
sums with start in the first period, possibly with extra positions. -/
def windows (k f p w : ℕ) (P : List (List ℕ)) : ℕ × ℕ :=
  pattern k (tape k f p w) (dilate k f p w) P

/-- This proposition has no computational parameters beyond the periodic set,
the length and the word containing the sums. -/
def Covers (k p w hits : ℕ) : Prop :=
  ∀ x y, w.testBit (x % p) = true → (run p w x y).card = k →
    ∃ r, hits.testBit r = true ∧ (∑ z ∈ run p w x y, z) = r + k*p*(x/p)

theorem windows_cover {k f p w : ℕ} {P : List (List ℕ)}
    (hk : 0 < k) (hp : 0 < p) (hf : p ≤ bits f)
    (h : (windows k f p w P).1 = dilate k f p w) :
    Covers k p w (windows k f p w P).2 := by
  intro x y hx hy
  have hs : (windows k f p w P).1.testBit (k*(x%p)) = true := by
    rw [h,dilate_bit hk hf]
    exact ⟨Nat.mod_lt _ hp,hx⟩
  unfold windows at hs ⊢
  obtain ⟨L,he,hs,ht⟩ := pattern_mem hs
  obtain ⟨z,_,hc,sm⟩ := starts_realize hk hf (Nat.mod_mod x p).symm hs
  have e := run_eq (hy.trans (he.symm.trans hc.symm))
  refine ⟨_,ht,?_⟩
  rw [e,sm,he]
  calc
    _ = k*(x%p+p*(x/p)) + offset L := by rw [Nat.mod_add_div]
    _ = _ := by ring

end Greedy.Bands
