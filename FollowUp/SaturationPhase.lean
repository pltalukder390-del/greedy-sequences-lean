module

public import FollowUp.SaturationChain

/-!
# Forced residue classes in a long interval of consecutive marks
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

def Class (F : Form) (z : ℤ) : Prop := F.slope ∣ z-offset F

def Spans (L : List Form) (M N : ℤ) : Prop := M ≤ N ∧ ∀ F ∈ L, Ready F M N

def Complete (L : List Form) : Prop := ∀ z, ∃ F ∈ L, Class F z

variable {F : Form} {L : List Form} {a : ℕ → ℤ} {x y z M N : ℤ} {k : ℕ}

theorem Ready.extend (b : Ready F M N) (l : N ≤ y-x) : Ready F M (y-x) := by
  obtain ⟨t,h,e,lo⟩ := b
  exact ⟨t.trans l,h,e,lo.trans l⟩

theorem Critical.initial (c : Critical L M) (inc : StrictMono a)
    (w : Covered L a x y) (f : F ∈ L) (b : Ready F M (y-x)) :
    ∃ k, x ≤ F.value a k ∧ F.value a k < x+F.slope ∧
      F.value a k = offset F + F.slope*a k := by
  obtain ⟨t,h,e,lo⟩ := b
  have p := (c.rules F f).1
  have s := p.large
  have m := c.pos
  obtain ⟨_,l,r,k,rfl⟩ := c.dense inc w f t (le_refl x) (by omega)
  refine ⟨k,l,r,value_on_run F a k (bridged_run p inc e ?_)⟩
  intro j hj
  have less := mul_le_mul_of_nonneg_right (show (j:ℤ) ≤ h by omega)
    (show 0 ≤ F.slope by omega)
  rw [add_mul,one_mul] at lo
  exact c.row inc w f t l (by omega)

theorem represent (s : 0 < (F.slope)) (lo : F.value a k ≤ z) :
    ∃ q : ℕ, F.value a k+q*F.slope ≤ z ∧ z < F.value a k+q*F.slope+F.slope := by
  let v := z - F.value a k
  have u := Int.emod_nonneg v s.ne'
  have t := Int.emod_lt_of_pos v s
  have e := Int.emod_add_mul_ediv v F.slope
  have n := Int.ediv_nonneg (show 0 ≤ v by unfold v; omega) s.le
  refine ⟨(v/F.slope).toNat,?_⟩
  rw [Int.toNat_of_nonneg n,mul_comm]
  unfold v at *
  omega

theorem Critical.aligned (c : Critical L M) (inc : StrictMono a)
    (w : Covered L a x y) (f : F ∈ L) (b : Ready F M (y-x))
    (lo : x ≤ z) (hi : z < y) :
    Output F a z ↔ Class F z := by
  have p := (c.rules F f).1
  have s := p.large
  obtain ⟨k,l,r,e⟩ := c.initial inc w f b
  have start : Class F (F.value a k) := ⟨a k,by omega⟩
  by_cases t : z < F.value a k
  · constructor
    · intro bad
      have := separation p inc bad ⟨k,rfl⟩ t
      omega
    intro bad
    have div : F.slope ∣ F.value a k-z := by
      rw [← sub_sub_sub_cancel_right (F.value a k) z (offset F)]
      exact dvd_sub start bad
    have := Int.le_of_dvd (sub_pos.mpr t) div
    omega
  obtain ⟨q,v,u⟩ := represent (by omega : 0 < F.slope) (le_of_not_gt t)
  have val := c.row inc w f b.1 l (v.trans_lt hi)
  have row : Class F (F.value a (k+q)) := by
    refine ⟨a k+q,?_⟩
    rw [val,e,mul_add,mul_comm (q:ℤ)]
    omega
  constructor
  · intro mark
    rcases lt_or_eq_of_le v with lt|eq
    · have := separation p inc (show Output F a (F.value a (k+q)) from ⟨_,rfl⟩)
        mark (by omega)
      omega
    rwa [← eq,← val]
  intro mark
  refine ⟨k+q,?_⟩
  by_contra ne
  have div : F.slope ∣ z - F.value a (k+q) := by
    rw [← sub_sub_sub_cancel_right z (F.value a (k+q)) (offset F)]
    exact dvd_sub mark row
  have := Int.le_of_dvd (show 0 < z-F.value a (k+q) by omega) div
  omega

end Greedy.Saturation
