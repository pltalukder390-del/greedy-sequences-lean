module

public import FollowUp.StairLegal

/-!
# A long initial run alone forces the unbounded branch
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def weight (s : ℕ) (b : ℕ → ℕ) := ∑ u ∈ range s, b u

variable {s d G h : ℕ} {a b : ℕ → ℕ}

theorem critical_le (sz : 2 ≤ s) : d+2 ≤ critical s d := by
  apply (critical_iff sz).mpr
  have := Nat.mul_le_mul_right d (show s-1 ≤ s by omega)
  linarith only [this]

theorem surplus_iff (sz : 2 ≤ s) : Surplus s d 1 G ↔ critical s d < G := by
  rw [← not_le,critical_iff sz]
  unfold Surplus
  omega

theorem amplify_large (sz : 2 ≤ s) (l : critical s d < G) :
    critical s d < amplify s d G := by
  have e := ((surplus_iff sz).mpr l).grow (by decide) sz le_rfl
  apply (surplus_iff sz).mp
  unfold Surplus at *
  omega

theorem first_sum (inc : StrictMono a) (k : ℕ) : a 0+k ≤ a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := inc (show k<k+1 by omega)
    omega

theorem Run.start_lower (t : Run s d h b a) :
    s*a 0+weight s b ≤ holes s b a 0 := by
  have e := t.toShape.at_head a 0
  rw [Nat.mul_zero] at e
  rw [e,row]
  have l : ∑ j ∈ range s, (a 0+b j) ≤ ∑ j ∈ range s, a (b j) :=
    sum_le_sum fun j _ => first_sum t.inc (b j)
  simpa [sum_add_distrib,weight] using l

theorem Run.initial (t : Run s d h b a) (o : a 0 = h)
    (r : ℕ) (u : h+r < holes s b a 0) : Block a 0 r := by
  apply Block.of_hits t.inc
  intro j l
  by_cases e : j = 0
  · exact ⟨0,by simp [e]⟩
  apply (t.full _ (by omega : h < a 0+j)).mpr
  rintro ⟨m,v⟩
  have := t.partition.rise.monotone (Nat.zero_le m)
  omega

theorem Run.initial_escape (t : Run s d h b a) (o : a 0 = h)
    (u : h + critical s d ≤ holes s b a 0) : Escape s d h a := by
  let T := critical s d
  have big : d+2 ≤ T := critical_le t.size
  have b0 := t.initial o (T-1) (by change h+T ≤ _ at u; omega)
  have b1 : Block a 0 (T-1-d+d) := by rwa [show T-1-d+d = T-1 by omega]
  have group := t.expand b1
  rw [Nat.mul_zero] at group
  have e := b0 1 (by omega)
  change a 1 = a 0+1 at e
  change h+T ≤ _ at u
  obtain ⟨j,l,r,g⟩ := t.partition.swap.around group (by omega) (by omega)
  have ae := t.inc.lt_iff_lt.mp (show a 1 < a (j+1) by omega)
  have cmp := t.inc.monotone (show 1 ≤ j by omega)
  refine ⟨j,by omega,(surplus_iff t.size).mpr ?_⟩
  have inc := amplify_large t.size (show critical s d < T+1 by unfold T; omega)
  unfold amplify at inc
  rw [show T+1-2=T-1 by omega] at inc
  exact inc.trans_le g

theorem Run.weight_escape (t : Run s d h b a) (o : a 0 = h)
    (u : h+critical s d ≤ s*h+weight s b) : Escape s d h a :=
  t.initial_escape o (u.trans (by rw [← o]; exact t.start_lower))

end Greedy.Stair
