module

public import FollowUp.BilateralTables
import Mathlib.Data.Fintype.EquivFin

/-!
# The normalized, rule-labelled solutions are in bijection with Fin 43
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral.Census
open Thirds Columns

variable {d e j r : ℕ} {b : ℤ → ℤ} {v : List ℤ}

theorem bit_exists (T : List Entry) (t : Triple) (u : (mask t T).testBit r=true) :
    ∃ L, (t,r,L) ∈ T := by
  induction T with
  | nil => simp [mask] at u
  | cons a T ih =>
    obtain ⟨s,k,L⟩ := a
    rw [mask,Nat.testBit_or,Bool.or_eq_true] at u
    rcases u with h|h
    · change (ite (s=t) (2^k) 0 : ℕ).testBit r=true at h
      split at h
      · rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
        exact ⟨L,by simp_all only [List.mem_cons,true_or]⟩
      simp at h
    obtain ⟨x,hx⟩ := ih h
    exact ⟨x,List.mem_cons_of_mem _ hx⟩

theorem read_entry (h : ((d,e,j),r,v) ∈ rows) :
    (d,e,j) ∈ grid23 ∧ decodedList (max d e) r=v ∧
    central (max d e) (fromList (max d e) v)=v ∧
    testInterval d e j (max d e) (fromList (max d e) v)=true := by
  have a := List.all_eq_true.mp valid _ h
  simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using a

theorem mask_for (h : (d,e,j) ∈ grid23) :
    allowed (max d e) d e j = mask (d,e,j) rows := by
  have z := List.all_eq_true.mp complete _ h
  simpa only [verified,beq_iff_eq] using z

theorem key_of (h : ((d,e,j),r,v) ∈ rows) : ((d,e,j),v) ∈ keys := by
  unfold keys
  apply List.mem_map.mpr
  exact ⟨_,h,rfl⟩

theorem bit_implies_key (h : (d,e,j) ∈ grid23)
    (u : (allowed (max d e) d e j).testBit r=true) :
    ((d,e,j),decodedList (max d e) r) ∈ keys := by
  rw [mask_for h] at u
  obtain ⟨L,k⟩ := bit_exists _ _ u
  rw [(read_entry k).2.1]
  exact key_of k
theorem listed (h : (d,e,j) ∈ grid23) (p : Pattern d e j b) :
    ((d,e,j),central (max d e) b) ∈ keys := by
  obtain ⟨hd,ld,he,lg,hj⟩ := within23.mp h
  obtain ⟨r,v,u⟩ := p.encodes (m := max d e) (by omega) (by omega)
    (le_max_left ..) (le_max_right ..) hj
  rw [central_block,exactList v]
  exact bit_implies_key h u

theorem unlist (u : ((d,e,j),v) ∈ keys) :
    (d,e,j) ∈ grid23 ∧ ∃! b, Pattern d e j b ∧ central (max d e) b=v := by
  obtain ⟨⟨t,r,L⟩,hr,z⟩ := List.mem_map.mp u
  change (t,L)=((d,e,j),v) at z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
  obtain ⟨hg,_,eq,t⟩ := read_entry hr
  obtain ⟨hd,_,he,_,hj⟩ := within23.mp hg
  exact ⟨hg,real hj (by omega) (le_max_left ..) (le_max_right ..) t eq⟩

def Solution := {z : Triple × (ℤ → ℤ) //
  z.1 ∈ grid23 ∧ Pattern z.1.1 z.1.2.1 z.1.2.2 z.2}

def signature (z : Solution) : ↥keys.toFinset :=
  ⟨(z.val.1,central (max z.val.1.1 z.val.1.2.1) z.val.2),
    List.mem_toFinset.mpr (listed z.property.1 z.property.2)⟩

theorem bijective : Function.Bijective signature := by
  constructor
  · rintro ⟨⟨⟨d,e,j⟩,b⟩,hb⟩ ⟨⟨⟨d',e',j'⟩,c⟩,hc⟩ h
    have v : ((d,e,j),central (max d e) b) = ((d',e',j'),central (max d' e') c) :=
      congrArg Subtype.val h
    obtain ⟨eq,k⟩ := Prod.mk.inj v
    obtain ⟨rfl,rfl,rfl⟩ : d=d' ∧ e=e' ∧ j=j' := by simpa using eq
    have t := (unlist (listed hb.1 hb.2)).2
    have u : b=c := t.unique ⟨hb.2,rfl⟩ ⟨hc.2,k.symm⟩
    subst c
    rfl
  rintro ⟨⟨⟨d,e,j⟩,L⟩,k⟩
  obtain ⟨hg,b,⟨hb,eq⟩,_⟩ := unlist (List.mem_toFinset.mp k)
  refine ⟨⟨((d,e,j),b),hg,hb⟩,Subtype.ext ?_⟩
  exact Prod.ext rfl eq

theorem forty_three : Nonempty (Solution ≃ Fin 43) := by
  have h : Fintype.card ↥keys.toFinset=43 := by
    rw [Fintype.card_coe,List.toFinset_card_of_nodup distinct.2,distinct.1]
  exact ⟨(Equiv.ofBijective signature bijective).trans (Fintype.equivFinOfCardEq h)⟩

end Greedy.Bilateral.Census
