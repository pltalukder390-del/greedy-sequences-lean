module

public import FollowUp.PairInverse

/-!
# How many independent choices remain?

Every exception inherited from the smaller problem removes one
potential choice. The ambient number of slots is floor(k/2)-1.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Pairs
open Finset Extremal
open Thirds (seq)

variable {k m s : ℕ} {B R C : Finset ℤ}

theorem Good.next_cut (p : Good m R) :
    cut (sums (insert ((stop m:ℤ)+2) R)) ((stop m:ℤ)+2) =
      insert ((stop m:ℤ)+1) (cut (sums R) (stop m)) := by
  have a := p.right_end.2
  have h : (stop m:ℤ) ∈ insert ((stop m:ℤ)+2) R := mem_insert_of_mem a
  ext z
  rw [mem_cut,mem_insert,mem_cut]
  by_cases high : (stop m:ℤ)+2 < z
  · constructor
    · rintro ⟨_,e⟩
      omega
    rintro (e|e) <;> omega
  have le : z ≤ 2*(stop m:ℤ) := by unfold stop at *;omega
  have e := sum_local h le
  rw [single_cut p.within (by omega)] at e
  rw [← e]
  constructor
  · rintro ⟨mem,l⟩
    have v := separated p.value_after
    have u : z ≠ (stop m:ℤ)+1+1 := fun t => v (t ▸ mem)
    exact or_iff_not_imp_left.mpr (fun _ => ⟨mem,by omega⟩)
  rintro (rfl|t)
  · exact ⟨p.value_after,by omega⟩
  exact ⟨t.1,by omega⟩

theorem Good.stem_used (p : Good (smaller k) R) (pk : 1 ≤ k) :
    (cut (sums (stem k R)) (seq (half k))).card + extra (smaller k) R +
      (half k+1) = (seq (half k)).toNat := by
  have l := p.used_le
  unfold extra
  unfold stem
  rcases half_cases pk with e|e
  · rw [e,(odd_end _).2,insert_eq_of_mem p.right_end.2]
    unfold used at *
    unfold stop at *
    omega
  rw [e,even_end,p.next_cut,card_insert_of_notMem]
  · unfold used at *
    unfold stop at *
    omega
  intro mem
  have := (mem_cut.mp mem).2
  omega

theorem Heart.upper_count (p : Heart (half k) B) :
    (cut (sums B) (seq k-1)).card=k/2 := by
  have v := sum_card (p:=show Below B (stop k) from fun _ m => by
    have t := mem_Ioc.mp (p.within m)
    exact mem_Ioc.mpr ⟨t.1,t.2.trans (by unfold half seq stop;omega)⟩)
  rw [p.size,Nat.add_sub_cancel] at v
  by_cases u : k=2*half k
  · have e : cut (sums B) (seq k-1)=sums B := by
      apply Subset.antisymm (cut_in _ _)
      intro z h
      have := p.bound h
      exact mem_cut.mpr ⟨h,by unfold seq;omega⟩
    rw [e,v]
    omega
  have n : k+1=2*half k := by unfold half at *;omega
  have e : cut (sums B) (seq k-1)=(sums B).erase (3*(half k:ℤ)) := by
    ext z
    rw [mem_cut,mem_erase]
    constructor
    · rintro ⟨mem,le⟩
      exact ⟨by unfold seq at le;omega,mem⟩
    rintro ⟨ne,mem⟩
    have l := p.bound mem
    have b : z+1 ≠ 3*(half k:ℤ) := by
      intro bad
      exact separated mem (bad.symm ▸ p.last_sum)
    exact ⟨mem,by unfold seq;omega⟩
  rw [e,card_erase_of_mem p.last_sum,v]
  omega

theorem Good.remaining (p : Good (smaller k) R) (pk : 2 ≤ k) :
    (room k (stem k R)).card + extra (smaller k) R = width k := by
  have h := p.stem_heart (show 1 ≤ k by omega)
  have lt := (chain pk).1
  have eq : Ioo (seq (half k)) (seq k) = Ioc (seq (half k)) (seq k-1) := by
    ext z
    rw [mem_Ioo,mem_Ioc]
    omega
  have t := cut_diff (sums (stem k R))
    (show seq (half k) ≤ seq k-1 by omega)
  rw [h.upper_count] at t
  have v := p.stem_used (show 1 ≤ k by omega)
  have c := card_sdiff_add_card_inter (Ioc (seq (half k)) (seq k-1)) (sums (stem k R))
  rw [inter_comm,Int.card_Ioc] at c
  rw [room,eq]
  have pos := peak_pos (half k)
  have b : seq k = k/2+k+1 := by unfold seq;omega
  have halves : half k + k/2 = k := by unfold half; omega
  unfold width
  omega

end Greedy.Pairs
