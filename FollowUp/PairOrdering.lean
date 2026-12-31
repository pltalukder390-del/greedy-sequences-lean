module

public import FollowUp.PairSections

/-!
# Counting pairs in finite initial segments
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Pairs
open Finset Extremal
open Thirds (seq)

variable {S T : Finset ℤ} {x y z u v a b : ℤ} {n i : ℕ} {f : ℕ → ℤ}

theorem enum_adj (p : Below S n) (l : i+1 < S.card) :
    Adj S (enum S n i) (enum S n (i+1)) := by
  have o := enum_ordered p
  refine ⟨enum_mem _ (by omega),enum_mem _ l,o.inc (by omega),?_⟩
  intro z hz lt
  rw [← enum_terms p] at hz
  obtain ⟨⟨j,rfl⟩,_⟩ := o.terms_mem.mp hz
  exact o.inc.monotone (o.inc.lt_iff_lt.mp lt)

theorem Adj.index (h : Adj S a b) (p : Below S n) :
    ∃ i, i+1 < S.card ∧ enum S n i=a ∧ enum S n (i+1)=b := by
  have o := enum_ordered p
  have h' : Adj S a b := h
  obtain ⟨ha,hb,lt,_⟩ := h
  rw [← enum_terms p] at ha hb
  obtain ⟨⟨i,rfl⟩,_⟩ := o.terms_mem.mp ha
  obtain ⟨⟨j,rfl⟩,le⟩ := o.terms_mem.mp hb
  have := o.inc.lt_iff_lt.mp lt
  have := (enum_iff p).mp le
  have t : i+1 < S.card := by omega
  exact ⟨i,t,rfl,(enum_adj p t).unique h'⟩

theorem all_sums (p : Below S n) :
    sums S = (range (S.card-1)).image (pairWindow.out (enum S n)) := by
  ext z
  simp only [mem_sums,mem_image,mem_range,pair_formula]
  constructor
  · rintro ⟨a,b,h,e⟩
    obtain ⟨i,l,rfl,rfl⟩ := h.index p
    exact ⟨i,by omega,e⟩
  rintro ⟨i,l,rfl⟩
  exact ⟨_,_,enum_adj p (by omega : i+1 < S.card),rfl⟩

theorem sum_card (p : Below S n) : (sums S).card=S.card-1 := by
  rw [all_sums p,card_image_of_injective _
    (pairWindow.ordered (enum_ordered p)).inc.injective,card_range]

theorem limited_sums (p : Below S n) :
    cut (sums S) n = terms (pairWindow.out (enum S n)) n := by
  ext z
  rw [mem_cut,all_sums p,mem_image,(pairWindow.ordered (enum_ordered p)).terms_mem]
  simp only [mem_range]
  constructor
  · rintro ⟨⟨i,_,rfl⟩,le⟩
    exact ⟨⟨i,rfl⟩,le⟩
  rintro ⟨⟨i,rfl⟩,le⟩
  have t := (pairWindow.later (enum_ordered p) i).le.trans le
  change enum S n (i+1) ≤ n at t
  have := (enum_iff p).mp t
  exact ⟨⟨i,by omega,rfl⟩,le⟩

theorem sum_rank (p : Below S n) :
    (cut (sums S) n).card=rank (pairWindow.out (enum S n)) n := by
  rw [limited_sums p,(pairWindow.ordered (enum_ordered p)).terms_card]

theorem cut_rank (p : Below S n) (l : x ≤ n) (pos : 0 ≤ x) :
    (cut S x).card = rank (enum S n) x.toNat := by
  rw [← (enum_ordered p).terms_card]
  apply congrArg Finset.card
  ext z
  rw [mem_cut,(enum_ordered p).terms_mem]
  have t : z ∈ S ↔ Occurs (enum S n) z ∧ z ≤ n := by
    rw [← (enum_ordered p).terms_mem,enum_terms p]
  rw [t]
  exact ⟨fun h => ⟨h.1.1,by omega⟩,fun h => ⟨⟨h.1,by omega⟩,by omega⟩⟩

theorem hit_count (p : Below S n) (l : x ≤ n) (pos : 0 ≤ x) :
    (cut (sums S) x).card = rank (pairWindow.out (enum S n)) x.toNat := by
  rw [← (pairWindow.ordered (enum_ordered p)).terms_card]
  have e := limited_sums p
  rw [← twice (sums S) l, e]
  apply congrArg Finset.card
  ext z
  simp only [mem_cut,(pairWindow.ordered (enum_ordered p)).terms_mem]
  exact ⟨fun h => ⟨h.1.1,by omega⟩,fun h => ⟨⟨h.1,by omega⟩,by omega⟩⟩

theorem index_count (o : Ordered f) (eq : f i=x) : rank f x.toNat=i+1 := by
  have lo := o.lt_rank.mpr (show f i ≤ ↑x.toNat by omega)
  have hi := o.inc (show i < i+1 by omega)
  have := o.pos i
  by_contra! bad
  have := o.lt_rank.mp (show i+1 < rank f x.toNat by omega)
  omega

theorem enum_at (p : Below S n) (l : i < S.card) :
    (cut S (enum S n i)).card=i+1 := by
  rw [cut_rank p ((enum_iff p).mpr l) ((enum_ordered p).pos _).le]
  exact index_count (enum_ordered p) rfl

end Greedy.Pairs
