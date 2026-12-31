module

public import FollowUp.Spacing

/-!
# Counting terms and unforced omissions on a finite interval

Only the restriction to [1,N] will need to satisfy the exclusion rule.
The sequences used for indexing can be extended arbitrarily beyond N.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Extremal
open Finset

structure Ordered (a : ℕ → ℤ) : Prop where
  pos : ∀ i, 0 < a i
  inc : StrictMono a

def rank (a : ℕ → ℤ) (x : ℕ) : ℕ := ((range x).filter (fun i => a i ≤ x)).card

def terms (a : ℕ → ℤ) (x : ℕ) := (range (rank a x)).image a

def free (a p : ℕ → ℤ) (x : ℕ) := Ioc (0:ℤ) x \ (terms a x ∪ terms p x)

variable {a p : ℕ → ℤ} {x y n : ℕ} {z : ℤ}

namespace Ordered
variable (h : Ordered a)
include h

theorem growth (i : ℕ) : (i:ℤ)+1 ≤ a i := by
  induction i with
  | zero => have := h.pos 0; omega
  | succ i ih => have := h.inc (show i < i+1 by omega); omega

theorem lt_rank : n < rank a x ↔ a n ≤ x := by
  unfold rank
  constructor
  · intro many
    by_contra! big
    have u : (range x).filter (fun i => a i ≤ x) ⊆ range n := by
      intro i hi
      have t := (mem_filter.mp hi).2
      exact mem_range.mpr (h.inc.lt_iff_lt.mp (t.trans_lt big))
    have := card_le_card u
    rw [card_range] at this
    omega
  intro le
  have u : range (n+1) ⊆ (range x).filter (fun i => a i ≤ x) := by
    intro i hi
    have := mem_range.mp hi
    have t := (h.inc.monotone (show i ≤ n by omega)).trans le
    exact mem_filter.mpr ⟨mem_range.mpr (by have := h.growth i; omega),t⟩
  have := card_le_card u
  rwa [card_range] at this

theorem at_rank (x : ℕ) : (x:ℤ) < a (rank a x) := by
  exact lt_of_not_ge fun le => (lt_irrefl _) (h.lt_rank.mpr le)

theorem rank_mono : Monotone (rank a) := by
  intro x y xy
  by_contra! bad
  have := h.lt_rank.mp bad
  have := h.at_rank y
  omega

theorem terms_mem : z ∈ terms a x ↔ Occurs a z ∧ z ≤ x := by
  simp only [terms,mem_image,mem_range,h.lt_rank]
  constructor
  · rintro ⟨i,le,rfl⟩
    exact ⟨⟨i,rfl⟩,le⟩
  rintro ⟨⟨i,rfl⟩,le⟩
  exact ⟨i,le,rfl⟩

theorem terms_card (x : ℕ) : (terms a x).card=rank a x := by
  rw [terms,card_image_of_injective _ h.inc.injective,card_range]

theorem terms_sub (x : ℕ) : terms a x ⊆ Ioc (0:ℤ) x := by
  intro z hz
  obtain ⟨⟨i,rfl⟩,le⟩ := h.terms_mem.mp hz
  exact mem_Ioc.mpr ⟨h.pos i,le⟩

end Ordered

theorem free_mem (h : Ordered a) (hp : Ordered p) :
    z ∈ free a p x ↔ 0 < z ∧ z ≤ x ∧ ¬ Occurs a z ∧ ¬ Occurs p z := by
  simp only [free,mem_sdiff,mem_Ioc,mem_union,h.terms_mem,hp.terms_mem]
  tauto

theorem partition (h : Ordered a) (hp : Ordered p)
    (avoid : ∀ i j, a i ≤ x → p j ≠ a i) :
    rank a x + rank p x + (free a p x).card = x := by
  have dis : Disjoint (terms a x) (terms p x) := by
    apply disjoint_left.mpr
    intro z hz hu
    obtain ⟨⟨i,rfl⟩,lt⟩ := h.terms_mem.mp hz
    obtain ⟨⟨j,e⟩,_⟩ := hp.terms_mem.mp hu
    exact avoid i j lt e
  have eq := card_sdiff_add_card_eq_card (union_subset (h.terms_sub x) (hp.terms_sub x))
  rw [card_union_of_disjoint dis,h.terms_card,hp.terms_card,Int.card_Ioc,sub_zero,
    Int.toNat_natCast] at eq
  rw [add_comm]
  exact eq

end Greedy.Extremal
