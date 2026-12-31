module

public import FollowUp.PairRoom

/-!
# Updating the number of unforced omissions
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Pairs
open Finset Extremal
open Thirds (seq)

variable {k : ℕ} {S B C R : Finset ℤ}

theorem place_size (pk : 2 ≤ k) (h : Heart (half k) B) (l : C ⊆ room k B) :
    (place k B C).card=half k+1+C.card+2 := by
  obtain ⟨a,b⟩ := chain pk
  have sep : Disjoint B C := by
    refine disjoint_left.mpr (fun _ m n => ?_)
    exact (mem_room.mp (l n)).1.1.not_ge (mem_Ioc.mp (h.within m)).2
  have lt : ∀ x ∈ B ∪ C, x < seq k := by
    intro x hx
    rcases mem_union.mp hx with t|t
    · exact (mem_Ioc.mp (h.within t)).2.trans_lt a
    exact (mem_room.mp (l t)).1.2
  have y : seq k ∉ B ∪ C := fun t => (lt _ t).false
  have x : seq (k+1) ∉ insert (seq k) (B ∪ C) := by
    intro t
    have := lt _ ((mem_insert.mp t).resolve_left b.ne')
    omega
  rw [place,card_insert_of_notMem x,card_insert_of_notMem y,card_union_of_disjoint sep,h.size]

theorem build_extra (pk : 2 ≤ k) (r : Good (smaller k) R) (c : C ⊆ room k (stem k R)) :
    extra k (build k R C) + C.card = width k := by
  have h := r.stem_heart (show 1 ≤ k by omega)
  have u := (frame pk h c).good.used_le
  have t := (frame pk h c).full_used
  rw [place_size pk h c] at t
  unfold extra build width
  unfold half at t
  omega

theorem Good.exception_bound (p : Good k S) (pk : 2 ≤ k) : extra k S ≤ width k := by
  have t := build_extra pk (p.root_good (by omega)) (p.choices pk)
  rw [p.rebuild pk] at t
  omega

theorem Good.base_extra (p : Good k S) (l : k < 2) : extra k S=0 := by
  unfold extra
  by_contra! bad
  have eq : k=1 := by omega
  subst k
  have m : used 1 S=0 := by omega
  have e := p.used_rank.symm.trans m
  have t : (3:ℤ) ∈ S := by
    refine (p.filled (by decide) (by decide)).mpr ?_
    intro hit
    have v := mem_cut.mpr ⟨hit,show (3:ℤ) ≤ stop 1 by decide⟩
    rw [limited_sums p.within,terms,e,range_zero,image_empty] at v
    exact notMem_empty _ v
  have v := p.together.2.2.2 3 t (by decide)
  exact absurd v (by decide)

theorem Good.extra_le (p : Good k S) : extra k S ≤ width k := by
  rcases lt_or_ge k 2 with l|l
  · rw [p.base_extra l]
    exact Nat.zero_le _
  exact p.exception_bound l

theorem Good.canonical (p : Good k S) (no : extra k S=0) : S=terms seq (stop k) := by
  have e := p.balance
  unfold extra at no
  have h : errors pairWindow (enum S (stop k)) (stop k)=0 := by omega
  apply eq_of_subset_of_card_le
  · intro z mem
    have t : z ∈ terms (enum S (stop k)) (stop k) := by rwa [enum_terms p.within]
    obtain ⟨⟨i,rfl⟩,lo⟩ := p.run.toOrdered.terms_mem.mp t
    have v := term_upper p.run lo
    rw [h,Nat.add_zero] at v
    exact standard.toOrdered.terms_mem.mpr ⟨⟨i,le_antisymm (lower_term p.run standard lo) v⟩,lo⟩
  rw [standard.toOrdered.terms_card,standard_rank,p.size]
  unfold stop
  omega

theorem canonical_good (k : ℕ) : Good k (terms seq (stop k)) := by
  refine ⟨standard.toOrdered.terms_sub _,(standard.valid _).pair_free,?_⟩
  rw [standard.toOrdered.terms_card,standard_rank]
  unfold stop
  omega

end Greedy.Pairs
