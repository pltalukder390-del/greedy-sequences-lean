module

public import FollowUp.AscentEdge

/-!
# The exact starting threshold for the reverse order
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {d h : ℕ} {a : ℕ → ℕ}

theorem Run.reverse_initial (p : Run 2 (d+1) h (reversePair d) a)
    (o : a 0=h) (ph : 0 < h) :
    Block a 0 (h+d) ∧ a (h+d)=2*h+d ∧ holes 2 (reversePair d) a 0=a (h+d)+1 := by
  have first := (p.reverse_first o ph).1
  have b := p.initial o (h+d) (by omega)
  have t := b (h+d) le_rfl
  rw [Nat.zero_add] at t
  exact ⟨b,by omega,by omega⟩

theorem Run.reverse_big (p : Run 2 (d+1) h (reversePair d) a)
    (o : a 0=h) (ph : 0 < h) (big : d < h) : ¬Bounded a := by
  obtain ⟨b,t,e⟩ := p.reverse_initial o ph
  have wall : Block (holes 2 (reversePair d) a) 0 (2*d+1) := by
    apply Block.of_steps p.partition.rise
    intro i l
    rw [Nat.zero_add,p.back]
    apply b.inside (Nat.zero_le _)
    unfold reversePair
    split <;> omega
  have g := p.partition.wall (show h ≤ a (h+d) by omega) e wall
  apply (p.reverse_run o ph).edge_escape (i := h+d) (by omega) (by omega)
  rw [pair_critical]
  omega

theorem Run.reverse_iff (p : Run 2 (d+1) h (reversePair d) a) (o : a 0=h) (ph : 0 < h) :
    Bounded a ↔ h ≤ d := by
  refine ⟨?_,fun l => ⟨_,p.reverse_upper o ph l⟩⟩
  exact fun bd => le_of_not_gt (fun big => p.reverse_big o ph big bd)

theorem reverse_classification (d h : ℕ) (ph : 0 < h) :
    let a := fromStart 2 (reversePair d) h
    (Bounded a ↔ h ≤ d) ∧ (Automatic 2 (Hit a) ↔ h ≤ d) ∧
    (d < h → RootPeaks a ∧ ∀ q, ¬Automatic q (Hit a)) := by
  have p := fromStart_run (reverse_shape d) ph
  have e := p.reverse_iff rfl ph
  exact ⟨e,p.automatic_iff.trans e,fun l => ⟨p.peak_order (p.reverse_big rfl ph l),
    p.no_base (p.reverse_big rfl ph l)⟩⟩

end Greedy.Stair
