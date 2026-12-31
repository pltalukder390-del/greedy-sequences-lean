module

public import FollowUp.OneException

/-!
# Interlacing with the positive nonmultiples of three

At a first failure of the upper bound we would need one more hole
than the available sources can give. A failure of the lower bound
would already put too many distinct terms and outputs in the interval.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.LongPair
open Thirds (seq)
open Finset

variable {a : ℕ → ℤ} {L x z : ℤ} {n K : ℕ}

def segment (a : ℕ → ℤ) (n : ℕ) := (range n).image a
def join (a : ℕ → ℤ) (n K : ℕ) := segment a n ∪ segment (pair a) K

theorem term_mem : z ∈ segment a n ↔ ∃ i < n, a i=z := by
  simp [segment]

namespace Side
variable (h : Side a)
include h

theorem join_count (n K : ℕ) : (join a n K).card = n+K := by
  have dis : Disjoint (segment a n) (segment (pair a) K) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨i,_,rfl⟩ := term_mem.mp hz
    obtain ⟨j,_,eq⟩ := term_mem.mp hw
    exact h.avoid j i eq
  rw [join,card_union_of_disjoint dis]
  simp only [segment,card_image_of_injective _ h.inc.injective,
    card_image_of_injective _ h.pairs.injective,card_range]

theorem upper (s : Single a L) (hn : a n ≤ L)
    (ih : ∀ i < n, seq i ≤ a i) : a n ≤ seq (n+1) := by
  by_contra! gt
  let y := seq (n+1)
  let k := (y/3).toNat
  have count : y=n+2+(k:ℤ) := by
    unfold k y seq
    omega
  have le : y < a n := gt
  obtain ⟨e,v⟩ : ∃ e : ℤ, ∀ x ≤ y, Extra a x → x=e := by
    by_cases u : ∃ x ≤ y, Extra a x
    · obtain ⟨e,p,q⟩ := u
      exact ⟨e,fun x l z => s x (by omega) e (by omega) z q⟩
    exact ⟨0,fun x l z => (u ⟨x,l,z⟩).elim⟩
  have sub : Ioc 0 y ⊆ insert e (join a n k) := by
    intro x hx
    obtain ⟨pos,hi⟩ := mem_Ioc.mp hx
    rw [mem_insert,join,mem_union,term_mem,term_mem]
    by_cases p : Occurs a x
    · obtain ⟨i,rfl⟩ := p
      exact Or.inr (Or.inl ⟨i,h.inc.lt_iff_lt.mp (hi.trans_lt le),rfl⟩)
    by_cases q : Occurs (pair a) x
    · obtain ⟨i,rfl⟩ := q
      have u := h.earlier hi le.le
      have t := add_le_add (ih i (by omega)) (ih _ u)
      change pair seq i ≤ pair a i at t
      rw [seq_sum] at t
      exact Or.inr (Or.inr ⟨i,by unfold k; omega,rfl⟩)
    exact Or.inl (v x hi ⟨pos,p,q⟩)
  have card := (card_le_card sub).trans (card_insert_le _ _)
  rw [h.join_count,Int.card_Ioc] at card
  omega

theorem lower (ih : ∀ i < n, a i ≤ seq (i+1)) : seq n ≤ a n := by
  by_contra! lt
  obtain ⟨e,le,v⟩ : ∃ e ≤ a n, Extra a e := by
    by_contra! u
    exact lt.ne (h.pure (L := a n) u le_rfl)
  let y := seq n-1
  let k := (y/3).toNat
  have count : y=(n:ℤ)+k := by unfold k y seq; omega
  have low : a n ≤ y := by unfold y; omega
  have ne : e ∉ join a (n+1) (k-1) := by
    rw [join,mem_union,term_mem,term_mem]
    rintro (⟨i,_,eq⟩|⟨i,_,eq⟩)
    · exact v.2.1 ⟨i,eq⟩
    exact v.2.2 ⟨i,eq⟩
  have sub : insert e (join a (n+1) (k-1)) ⊆ Ioc 0 y := by
    intro x hx
    rw [mem_insert,join,mem_union,term_mem,term_mem] at hx
    rw [mem_Ioc]
    rcases hx with rfl|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact ⟨v.1,le.trans low⟩
    · exact ⟨h.pos i,(h.inc.monotone (by omega : i ≤ n)).trans low⟩
    have u : i+1<n := by unfold k y seq at hi; omega
    have t := add_le_add (ih i (by omega)) (ih _ u)
    change pair a i ≤ pair seq (i+1) at t
    rw [seq_sum] at t
    have pos : 0 < pair a i := add_pos (h.pos _) (h.pos _)
    exact ⟨pos,by unfold k at hi; omega⟩
  have card := card_le_card sub
  rw [card_insert_of_notMem ne,h.join_count,Int.card_Ioc] at card
  omega

theorem interlace (s : Single a L) (hn : a n ≤ L) :
    seq n ≤ a n ∧ a n ≤ seq (n+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have past (i : ℕ) (lt : i < n) := ih i lt ((h.inc lt).le.trans hn)
    exact ⟨h.lower (fun _ t => (past _ t).2),h.upper s hn (fun _ t => (past _ t).1)⟩

end Side
end Greedy.LongPair
