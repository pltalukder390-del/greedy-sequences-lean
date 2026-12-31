module

public import FollowUp.ExtremalTheorem

/-!
# How many unforced omissions can a near-maximizer have?

A discrepancy between two output counts must already occur at an
input to the last output of the leading sequence.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Extremal
open Finset

noncomputable def deficit (w : Window) (a : ℕ → ℤ) (x : ℕ) := rank w.seq x - rank a x
def errors (w : Window) (a : ℕ → ℤ) (x : ℕ) := (exceptions w a x).card
def Support (w : Window) (x m : ℕ) : Prop := ∀ i, w.out w.seq i ≤ x → w.seq (i+w.d) ≤ m

variable {w : Window} {a b : ℕ → ℤ} {m N x : ℕ}

theorem output_witness (ha : Ordered a) (hb : Ordered b)
    (lt : rank (w.out a) x < rank (w.out b) x) :
    ∃ j ≤ w.d,
      let z := b (rank (w.out b) x - 1 + j)
      0 < z ∧ z < x ∧
      rank (w.out b) x + rank a z.toNat ≤ rank (w.out a) x + rank b z.toNat := by
  let i := rank (w.out a) x
  let l := rank (w.out b) x - 1
  have le : i ≤ l := by unfold i l; omega
  have high : (x:ℤ) < w.out a i := (w.ordered ha).at_rank x
  have low : w.out b l ≤ x := (w.ordered hb).lt_rank.mp (by unfold l; omega)
  have ne : ¬ ∀ j ≤ w.d, a (i+j) ≤ b (l+j) :=
    fun q => high.not_ge ((w.mono ha hb le q).trans low)
  push Not at ne
  obtain ⟨j,hj,t⟩ := ne
  let z := b (l+j)
  have pos : 0 < z := hb.pos _
  have small : z < x := (hb.inc.monotone (Nat.add_le_add_left hj _)).trans_lt
    ((w.later hb _).trans_le low)
  refine ⟨j,hj,pos,small,?_⟩
  have many : l+j < rank b z.toNat := hb.lt_rank.mpr (Int.self_le_toNat _)
  have few : rank a z.toNat ≤ i+j := by
    by_contra! more
    have u := ha.lt_rank.mp more
    change z < a (i+j) at t
    omega
  change rank (w.out b) x + rank a z.toNat ≤ i + rank b z.toNat
  unfold l at many
  omega

theorem deficit_le (p : Valid w a N) (le : x ≤ N) : deficit w a x ≤ errors w a x :=
  (w.rank_bound p le).2

theorem witness (p : Valid w a N) (le : x ≤ N) (hx : 0 < x) (support : Support w x m) :
    ∃ y < x, y ≤ m ∧ errors w a x ≤ deficit w a x + deficit w a y := by
  have t := p.partition le
  have s := (w.complete.valid N).partition le
  rw [w.complete.empty,card_empty] at s
  rcases lt_or_ge (rank (w.out a) x) (rank (w.out w.seq) x) with lt|ge
  · obtain ⟨j,hj,pos,lo,h⟩ := output_witness p.toOrdered w.complete.toOrdered lt
    let l := rank (w.out w.seq) x - 1
    have v := support l ((w.ordered w.complete.toOrdered).lt_rank.mp (by unfold l; omega))
    have u := w.complete.inc.monotone (Nat.add_le_add_left hj l)
    unfold l at u v
    refine ⟨(w.seq (rank (w.out w.seq) x - 1 + j)).toNat,by omega,by omega,?_⟩
    unfold errors deficit
    omega
  refine ⟨0,hx,Nat.zero_le _,?_⟩
  unfold errors deficit
  omega

theorem support_auto (w : Window) (x : ℕ) : Support w x x :=
  fun i le => (w.later w.complete.toOrdered i).le.trans le

theorem stability (p : Valid w a N) (le : x ≤ N) (hx : 0 < x) :
    ∃ y < x, errors w a x ≤ deficit w a x + deficit w a y := by
  obtain ⟨y,l,_,v⟩ := witness p le hx (support_auto w x)
  exact ⟨y,l,v⟩

theorem recent (p : Valid w a N) (le : x ≤ N) (hx : 0 < x) (support : Support w x m) :
    errors w a x ≤ deficit w a x + errors w a m := by
  obtain ⟨y,l,r,h⟩ := witness p le hx support
  have v := deficit_le p (show y ≤ N by omega)
  have u : errors w a y ≤ errors w a m := card_le_card (exceptions_mono p.toOrdered r)
  omega

end Greedy.Extremal
