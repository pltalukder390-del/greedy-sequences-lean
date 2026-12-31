module

public import FollowUp.DefectBudget

/-!
# Adding losses on adjacent intervals
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

variable {F G : Form} {a : ℕ → ℤ} {x y z t : ℤ}

theorem vacant_inclusion (F : Form) (a : ℕ → ℤ) (x t y : ℤ) (l : x ≤ t) (r : t ≤ y) :
    vacant F a x t ∪ vacant F a t y ⊆ vacant F a x y := by
  intro u m
  rw [mem_union,vacant_iff,vacant_iff] at m
  rw [vacant_iff]
  rcases m with ⟨v,w,h⟩|⟨v,w,h⟩ <;> exact ⟨by omega,by omega,h⟩

theorem misses_le (p : Positive F) (a : ℕ → ℤ) (l : x ≤ t) (r : t ≤ y) :
    misses F a x t + misses F a t y ≤ misses F a x y := by
  have h : Disjoint (vacant F a x t) (vacant F a t y) := by
    rw [disjoint_left]
    intro u m n
    have := (vacant_iff.mp m).2.1
    have := (vacant_iff.mp n).1
    have := p.large
    omega
  have u := card_le_card (vacant_inclusion F a x t y l r)
  rw [card_union_of_disjoint h] at u
  unfold misses
  omega

theorem joint_add (F G : Form) (a : ℕ → ℤ) (l : x ≤ t) (r : t ≤ y) :
    joint F G a x y = joint F G a x t + joint F G a t y := by
  have same : sites F a x y ∩ sites G a x y =
      (sites F a x t ∩ sites G a x t) ∪ (sites F a t y ∩ sites G a t y) := by
    ext z
    simp only [mem_inter,mem_union,site_iff]
    rcases lt_or_ge z t with lt|gt
    · have := lt.trans_le r
      simp [lt,lt.not_ge,this]
    have := l.trans gt
    simp [gt,gt.not_gt,this]
  have dis : Disjoint (sites F a x t ∩ sites G a x t) (sites F a t y ∩ sites G a t y) := by
    rw [disjoint_left]
    intro z u v
    exact (site_iff.mp (mem_inter.mp u).1).2.1.not_ge (site_iff.mp (mem_inter.mp v).1).1
  unfold joint
  rw [same,card_union_of_disjoint dis,Nat.cast_add]

theorem loss_split (p : Positive F) (q : Positive G) (a : ℕ → ℤ) (l : x ≤ t) (r : t ≤ y) :
    loss F G a x t + loss F G a t y ≤ loss F G a x y := by
  unfold loss
  rw [joint_add F G a l r]
  have := misses_le p a l r
  have := misses_le q a l r
  omega

theorem loss_nonneg (F G : Form) (a : ℕ → ℤ) (x y : ℤ) : 0 ≤ loss F G a x y := by
  unfold loss misses joint
  positivity

theorem loss_repeat (p : Positive F) (q : Positive G) (a : ℕ → ℤ) {B : ℤ}
    (b : 0 < B) (hit : ∀ t, 1 ≤ loss F G a t (t+B)) (k : ℕ) (x : ℤ) :
    (k:ℤ) ≤ loss F G a x (x+k*B) := by
  induction k with
  | zero => exact loss_nonneg _ _ _ _ _
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    have u : 0 ≤ (k:ℤ)*B := by positivity
    exact (add_le_add ih (hit _)).trans (loss_split p q a (by omega) (by omega))

end Greedy.Defect
