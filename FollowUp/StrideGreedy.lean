module

public import FollowUp.StrideShadow
public import FollowUp.OrderSingle

/-!
# Consequences for standalone and simultaneous greedy choices
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

variable {F Q : Form} {s N w : ℕ} {a : ℕ → ℤ}

theorem passes (room : Room F w) (hw : 0<w) (unit : Q.slope=1)
    (f : Focus Q s N) (z : 0<Q.last) (h : Pass Q s N) :
    ∃ G : ℤ, ∀ a, Run F Q a → ∀ i, diff a i≤G := by
  obtain ⟨_,_,c⟩ := certificate_of_pass f z h
  exact bounded room hw unit f z c

theorem periodic (unit : Q.slope=1) (f : Focus Q s N) (z : 0<Q.last)
    (h : Pass Q s N) (r : Q.Run a) : PeriodicGaps a := by
  obtain ⟨_,cap⟩ := passes all_room (by decide) unit f z h
  exact Form.eventually_periodic_of_bounded r unit (cap a ((reduction (f.pos.trans f.short)).mp r))

theorem combined (fp : Positive F) (unit : Q.slope=1) (f : Focus Q s N)
    (z : 1<Q.last) (h : Pass Q s N) :
    (∃! a, Q.Run a ∧ PeriodicGaps a) ∧
    (∃! a, Run F Q a) ∧ ∃ G : ℤ, ∀ a, Run F Q a → ∀ i, diff a i≤G := by
  have zp : 0<Q.last := by omega
  refine ⟨?_,unique_survival (positive_room fp) z.ne',
    passes (positive_room fp) (by decide) unit f zp h⟩
  obtain ⟨a,r,_⟩ := unique_survival (Q:=Q) all_room z.ne'
  have yes := (reduction (f.pos.trans f.short)).mpr r
  exact ⟨a,⟨yes,periodic unit f zp h yes⟩,fun _ v => v.1.unique yes⟩

/-- Failure of a uniform bound on a genuine run forces an exponential
solution of the normalized inequalities on the exceptional progression. -/
theorem necessary_decay (room : Room F w) (hw : 0<w) (unit : Q.slope=1)
    (f : Focus Q s N) (z : 0<Q.last) (r : Run F Q a)
    (big : ∀ G : ℤ, ∃ i, G<diff a i) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ Model Q s N (fun k => t^k) := by
  apply geometric f z
  intro h
  obtain ⟨G,b⟩ := passes room hw unit f z h
  obtain ⟨i,hi⟩ := big G
  exact hi.not_ge (b a r i)

end Greedy.Mixed.Stride
