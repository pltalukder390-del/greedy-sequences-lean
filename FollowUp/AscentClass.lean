module

public import FollowUp.AscentReverseSharp

/-!
# Classifying all ordered lists of offsets from one starting value
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def GoodStart (s : ℕ) (b : ℕ → ℕ) (h : ℕ) : Prop :=
  s = 2 ∧ ((b 1 = 0 ∧ h ≤ b 0+1) ∨ (b 0 = 0 ∧ h < b 1))

variable {s d D h : ℕ} {a b f : ℕ → ℕ}

theorem Run.rename_offsets (p : Run s d h b a) (sh : Shape s D f)
    (e : ∀ i < s, b i = f i) : Run s D h f a := by
  have eq : holes s b a = holes s f a := by
    funext j
    unfold holes row
    apply sum_congr rfl
    intro i hi
    rw [e i (mem_range.mp hi)]
  exact ⟨sh,p.inc,by rw [← eq]; exact p.full⟩

theorem Run.two_start (p : Run 2 d h b a) (o : a 0 = h) (pos : 0 < h) :
    Bounded a ↔ GoodStart 2 b h := by
  by_cases z : b 1=0
  · have u : Run 2 (b 0) h (pair (b 0)) a := by
      apply p.rename_offsets (pair_shape _)
      intro i l
      rcases show i=0 ∨ i=1 by omega with rfl|rfl
      · exact (pair_zero _).symm
      rw [pair_one,z]
    rw [u.pair_iff o pos]
    unfold GoodStart
    omega
  obtain ⟨j,l,g⟩ := p.zero
  have h0 : b 0 = 0 := by
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · exact g
    contradiction
  have u : Run 2 ((b 1-1)+1) h (reversePair (b 1-1)) a := by
    apply p.rename_offsets (reverse_shape _)
    intro i hi
    unfold reversePair
    rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> simp <;> omega
  rw [u.reverse_iff o pos]
  unfold GoodStart
  omega

theorem Run.start_iff (p : Run s d h b a) (o : a 0 = h) (pos : 0 < h) :
    Bounded a ↔ GoodStart s b h := by
  rcases eq_or_lt_of_le p.size with u|u
  · subst s
    exact p.two_start o pos
  exact iff_of_false (p.many_unbounded u o pos) (fun t => u.ne t.1.symm)

end Greedy.Stair
