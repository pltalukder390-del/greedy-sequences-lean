module

public import FollowUp.BandChain

/-!
# Candidates in a table of disjoint bands

The table uses open lower endpoints and closed upper endpoints. Its raw
size is the sum of the differences of two periodic prefix counts.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

def piece (s : Band) (N : ℕ) : Finset ℕ :=
  ((range (threshold s.hi N)).filter (fun x => s.w.testBit (x%s.p))) \
  ((range (threshold s.lo N)).filter (fun x => s.w.testBit (x%s.p)))

theorem mem_piece {s : Band} {N x : ℕ} : x ∈ piece s N ↔ s.selects N x := by
  simp only [piece,mem_sdiff,mem_filter,mem_range,threshold_iff,Band.selects]
  by_cases e : s.w.testBit (x%s.p) = true <;> simp [e]
  omega

theorem piece_card (s : Band) (N : ℕ) (h : s.lo ≤ s.hi) :
    (piece s N).card = rowCount s N := by
  unfold piece rowCount tally
  apply card_sdiff_of_subset
  intro x hx
  rw [mem_filter,mem_range,threshold_iff] at hx ⊢
  exact ⟨le_trans hx.1 (Nat.mul_le_mul_right _ h),hx.2⟩

def pool (N : ℕ) : List Band → Finset ℕ
  | [] => ∅
  | s::t => piece s N ∪ pool N t

theorem mem_pool {T : List Band} {N x : ℕ} :
    x ∈ pool N T ↔ ∃ s ∈ T, s.selects N x := by
  induction T with
  | nil => simp [pool]
  | cons s T ih => simp [pool,mem_piece,ih]

def Proper (s : Band) : Prop :=
  s.lo < s.hi ∧ s.hi ≤ scale ∧ scale ≤ 8*s.lo ∧
    (4*s.hi ≤ scale ∨ scale ≤ 4*s.lo) ∧
    (3*s.hi ≤ scale ∨ scale ≤ 3*s.lo) ∧
    (2*s.hi ≤ scale ∨ scale ≤ 2*s.lo)

instance (s : Band) : Decidable (Proper s) := by unfold Proper; infer_instance

def Ordered (T : List Band) : Prop := T.Pairwise fun a b => a.hi ≤ b.lo

instance (T : List Band) : Decidable (Ordered T) := by unfold Ordered; infer_instance

structure Suitable (T : List Band) : Prop where
  proper : ∀ s ∈ T, Proper s
  ordered : Ordered T
  clean : ∀ s ∈ T, Clean T s

theorem pool_card {T : List Band} (proper : ∀ s ∈ T, Proper s)
    (ordered : Ordered T) (N : ℕ) : (pool N T).card = totalCount N T := by
  induction T with
  | nil => simp [pool,totalCount]
  | cons s T ih =>
    rw [List.forall_mem_cons] at proper
    rw [Ordered,List.pairwise_cons] at ordered
    have disj : Disjoint (piece s N) (pool N T) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨d,hd,sel⟩ := mem_pool.mp hy
      have := Nat.mul_le_mul_right N (ordered.1 d hd)
      have := (mem_piece.mp hx).2.1
      have := sel.1
      omega
    rw [pool,card_union_of_disjoint disj,ih proper.2 ordered.2,
      piece_card _ _ proper.1.1.le,totalCount]

theorem Band.selects.bounds {s : Band} {N x : ℕ} (hs : s.selects N x)
    (good : Proper s) : N < 8*x ∧ x ≤ N := by
  constructor
  · apply (Nat.mul_lt_mul_left scale_pos).mp
    calc
      _ ≤ 8*s.lo*N := Nat.mul_le_mul_right _ good.2.2.1
      _ = 8*(s.lo*N) := by ring
      _ < 8*(scale*x) := Nat.mul_lt_mul_of_pos_left hs.1 (by decide)
      _ = _ := by ring
  apply (Nat.mul_le_mul_left_iff scale_pos).mp
  exact le_trans hs.2.1 (Nat.mul_le_mul_right _ good.2.1)

theorem Suitable.bounds {T : List Band} {N x : ℕ} (h : Suitable T) (hx : x ∈ pool N T) :
    N < 8*x ∧ x ≤ N := by
  obtain ⟨s,hs,sel⟩ := mem_pool.mp hx
  exact sel.bounds (h.proper s hs)

theorem Suitable.range {T : List Band} (h : Suitable T) (N : ℕ) :
    pool N T ⊆ Icc 1 N := by
  intro x hx
  have := h.bounds hx
  rw [mem_Icc]
  omega

end Greedy.Bands
