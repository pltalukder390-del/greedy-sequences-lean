module

public import FollowUp.OrderBound
public import Conjectures.Unit.Periodic

/-!
# Reduction of a single rule to an unrestricted partner
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Ordered
open Finset Several

/-- Auxiliary form for the reduction. Its marks are strictly negative. -/
def idle : Form where
  d := 1
  c _ := 0
  last := -1
  last_ne := by decide

variable {Q : Form} {a : ℕ → ℤ} {D : ℕ} {x : ℤ}

theorem permits (pos : ∀ j, 0<a j) (hx : 0<x) (n : ℕ) :
    Allowed idle a n x := by
  intro k _
  refine ⟨?_,?_,?_⟩
  · intro i _
    simp only [Form.value,Form.trial,idle,zero_mul,sum_const_zero,zero_add,neg_one_mul]
    have := pos (i+1)
    omega
  · simp [Form.trial,idle]
    omega
  intro i _
  simp only [Form.trial,idle,zero_mul,sum_const_zero,zero_add,neg_one_mul]
  have := pos i
  omega

theorem all_room : Room idle 1 := by
  intro a _ pos n x l
  refine ⟨0,by decide,permits pos ?_ _⟩
  have := pos n
  omega

theorem reduction (wide : 0<Q.d) : Q.Run a ↔ Run idle Q a := by
  constructor
  · intro r
    refine ⟨by simpa using r.init 0 wide,r.inc,?_,?_⟩
    · intro n _
      refine ⟨permits r.pos (r.pos n) n,?_⟩
      intro k eq
      rw [← eq]
      exact r.accepts k
    intro i x h _ legal
    by_cases short : i+1<Q.d
    · rw [r.init i (by omega)] at h
      rw [r.init _ short]
      omega
    let k := i+1-Q.d
    have e : k+Q.d=i+1 := by unfold k; omega
    rw [← e]
    exact r.least k _ (by rw [e]; simpa) (legal k e)
  intro r
  refine ⟨?_,r.pos 0,r.inc,?_,?_⟩
  · intro i
    induction i with
    | zero => simp [r.first]
    | succ i ih =>
      intro short
      have v := ih (by omega)
      have l := r.inc (show i<i+1 by omega)
      have h := r.least i (a i+1) (by omega)
        (permits r.pos (by have := r.pos i; omega) _) (fun k eq => by omega)
      omega
  · intro k
    exact (r.accepts _ (show 0<k+Q.d by omega)).2 k rfl
  intro k x l leg
  let i := k+Q.d-1
  have e : i+1=k+Q.d := by unfold i; omega
  have lo : a i<x := by rw [ite_eq_right (show k+Q.d≠0 by omega)] at l; exact l
  rw [← e]
  refine r.least i _ lo (permits r.pos ((r.pos _).trans lo) _) ?_
  intro j hj
  rwa [show j=k by omega]

theorem single (unit : Q.slope=1) (wide : 0<Q.d) (z : 0<Q.last)
    (c : Criterion Q D) (r : Q.Run a) : PeriodicGaps a := by
  obtain ⟨_,h⟩ := bounded all_room (by decide) unit wide z c
  exact Form.eventually_periodic_of_bounded r unit (h _ ((reduction wide).mp r))

theorem complete (unit : Q.slope=1) (wide : 0<Q.d) (z : 1<Q.last)
    (c : Criterion Q D) : ∃! a, Q.Run a ∧ PeriodicGaps a := by
  obtain ⟨a,r,_⟩ := unique_survival (Q:=Q) all_room z.ne'
  have run := (reduction wide).mpr r
  exact ⟨a,⟨run,single unit wide (by omega) c run⟩,fun _ t => t.1.unique run⟩

end Greedy.Mixed.Ordered
