module

public import FollowUp.PairChoices

/-!
# Filling the part above the compulsory adjacent pair

Exactly one of the adjacent sums of the middle set exceeds the endpoint.
Every admissible value in the remaining interval may be taken at once.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Pairs
open Finset Extremal
open Thirds (seq)

noncomputable def finish (k : ℕ) (T : Finset ℤ) :=
  T ∪ (Ioc (seq (k+1)) (stop k:ℤ) \ sums T)

variable {k : ℕ} {S T : Finset ℤ} {z x y : ℤ}

theorem mem_finish : z ∈ finish k T ↔
    z ∈ T ∨ (seq (k+1) < z ∧ z ≤ stop k) ∧ z ∉ sums T := by
  simp only [finish,mem_union,mem_sdiff,mem_Ioc]

theorem cut_diff (S : Finset ℤ) (le : x ≤ y) :
    (S ∩ Ioc x y).card + (cut S x).card = (cut S y).card := by
  have e : S ∩ Ioc x y = cut S y \ cut S x := by
    ext z
    simp only [mem_inter,mem_Ioc,mem_sdiff,mem_cut]
    constructor
    · rintro ⟨m,l,u⟩
      exact ⟨⟨m,u⟩,fun a => l.not_ge a.2⟩
    rintro ⟨⟨m,u⟩,t⟩
    exact ⟨m,lt_of_not_ge (fun g => t ⟨m,g⟩),u⟩
  rw [e]
  exact card_sdiff_add_card_eq_card (fun _ mem => by
    obtain ⟨m,t⟩ := mem_cut.mp mem
    exact mem_cut.mpr ⟨m,t.trans le⟩)

theorem finish_cut (p : Below T (seq (k+1))) :
    cut (finish k T) (seq (k+1))=T := by
  ext z
  rw [mem_cut,mem_finish]
  exact ⟨fun h => h.1.resolve_right (fun r => r.1.1.not_ge h.2),
    fun m => ⟨Or.inl m,(mem_Ioc.mp (p m)).2⟩⟩

theorem finish_within (p : Below T (seq (k+1))) : Below (finish k T) (stop k) := by
  intro z mem
  rw [mem_Ioc]
  rcases mem_finish.mp mem with m|⟨⟨l,u⟩,_⟩
  · have := mem_Ioc.mp (p m)
    have := edge_bound k
    omega
  exact ⟨(peak_pos _).trans l,u⟩

theorem finish_sums (p : Below T (seq (k+1))) (m : seq (k+1) ∈ T) :
    cut (sums (finish k T)) (stop k)=cut (sums T) (stop k) := by
  ext z
  rw [mem_cut,mem_cut]
  have t : seq (k+1) ∈ finish k T := mem_finish.mpr (Or.inl m)
  by_cases le : z ≤ stop k
  · have u := sum_local t (show z ≤ 2*seq (k+1) by unfold seq;unfold stop at le;omega)
    rw [finish_cut p] at u
    rw [u]
  simp [le]

namespace Frame
variable (p : Frame k T)
include p

theorem limit : Below T (stop k) := by
  intro z mem
  have t := mem_Ioc.mp (p.within mem)
  exact mem_Ioc.mpr ⟨t.1,t.2.trans (edge_bound k)⟩

theorem middle : cut (sums T) (seq (k+1))=sums (cut T (seq (half k))) :=
  p.origin.low_sums rfl (fun _ mem hit => free_iff.mp p.valid _ mem (sums_sub _ _ hit))

theorem middle_size : (cut (sums T) (seq (k+1))).card=half k := by
  have b : Below (cut T (seq (half k))) (stop k) := (cut_in _ _).trans p.limit
  rw [p.middle,sum_card b,p.origin.size,Nat.add_sub_cancel]

theorem high_sum : (stop k:ℤ)+1 ∈ sums T := by
  refine mem_sums.mpr ⟨_,_,p.last,?_⟩
  rw [next_value]
  unfold stop
  omega

theorem all_size : (cut (sums T) (stop k)).card + 2 = T.card := by
  have e : cut (sums T) (stop k)=(sums T).erase ((stop k:ℤ)+1) := by
    ext z
    rw [mem_cut,mem_erase]
    refine ⟨fun h => ⟨by omega,h.1⟩,fun h => ⟨h.2,?_⟩⟩
    obtain ⟨a,b,g,f⟩ := mem_sums.mp h.2
    have ub := (mem_Ioc.mp (p.within g.2.1)).2
    have ua : a ≤ seq k := by
      by_contra! bad
      have := p.last.2.2.2 a g.1 bad
      have := g.2.2.1
      omega
    have := next_value k
    unfold stop at *
    omega
  obtain ⟨i,l,_⟩ := p.last.index p.limit
  rw [e,card_erase_of_mem p.high_sum,sum_card p.limit]
  omega

theorem full_size : (finish k T).card = 2*k+2 := by
  have d : Disjoint T (Ioc (seq (k+1)) (stop k:ℤ) \ sums T) := by
    apply disjoint_left.mpr
    intro z hz gz
    exact (mem_Ioc.mp (mem_sdiff.mp gz).1).1.not_ge (mem_Ioc.mp (p.within hz)).2
  have v := cut_diff (sums T) (edge_bound k)
  rw [p.middle_size] at v
  have u := p.all_size
  have t := card_sdiff_add_card_inter (Ioc (seq (k+1)) (stop k:ℤ)) (sums T)
  rw [inter_comm,Int.card_Ioc] at t
  rw [finish,card_union_of_disjoint d]
  unfold half at v
  unfold seq stop at *
  omega

theorem full_free : PairFree (finish k T) := by
  refine free_iff.mpr (fun z mem hit => ?_)
  have g := mem_cut.mpr ⟨hit,(mem_Ioc.mp (finish_within p.within mem)).2⟩
  rw [finish_sums p.within p.last.2.1] at g
  have t := (mem_cut.mp g).1
  rcases mem_finish.mp mem with l|l
  · exact free_iff.mp p.valid _ l t
  exact l.2 t

theorem good : Good k (finish k T) :=
  ⟨finish_within p.within,p.full_free,p.full_size⟩

theorem full_used : used k (finish k T)+2=T.card := by
  rw [used,finish_sums p.within p.last.2.1,p.all_size]

end Frame
end Greedy.Pairs
