module

public import FollowUp.AscentReverseBound

/-!
# A positive gap witness may begin exactly at the cutoff
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d h i : ℕ} {a b : ℕ → ℕ}

theorem Run.edge_escape (p : Run s d h b a) (late : h ≤ a i) (pos : 0 < a i)
    (g : critical s d < gap a i) : ¬Bounded a := by
  obtain ⟨u,l,e⟩ := p.zero
  have big := (critical_le (d := d) p.size).trans_lt g
  have v := p.after i pos u
  have eq := p.copy i l
  rw [e,Nat.add_zero] at eq
  obtain ⟨k,bk,f⟩ := p.partition.swap.between
    (show h ≤ holes s b a (s*i+u) by omega) (by omega)
  rw [eq] at f
  let r := gap a i-2-d
  have cover : Block a k (r+d) := by
    rwa [show r+d = gap a i-2 by unfold r; omega]
  have rise : a k < holes s b a (s*k) := by
    simpa using p.after k (by omega) 0
  have z := p.inc.monotone (Nat.zero_le k)
  obtain ⟨j,_,hi,vj⟩ := p.partition.swap.around (p.expand cover) (by omega) (by omega)
  have q := p.inc.lt_iff_lt.mp (show a k < a (j+1) by omega)
  have q' := p.inc.monotone (show k ≤ j by omega)
  exact p.unbounded ⟨j,by omega,(surplus_iff p.size).mpr ((amplify_large p.size g).trans_le vj)⟩

theorem Run.bound_from_cutoff (p : Run s d h b a) (pos : 0 < h) :
    Bounded a ↔ ∀ j, h ≤ a j → gap a j ≤ critical s d := by
  refine ⟨?_,fun f => p.bounded_iff.mpr (fun j l => f j l.le)⟩
  intro bd j l
  exact le_of_not_gt (fun g => p.edge_escape l (pos.trans_le l) g bd)

end Greedy.Stair
