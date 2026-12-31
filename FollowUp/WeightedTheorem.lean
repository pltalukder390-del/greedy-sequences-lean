module

public import FollowUp.WeightedRestore

/-!
# A coefficient test excluding every eventual period

One step to the left of the first selected integer, the larger possible
gap of three allows a predecessor as small as -2. The moment test still
makes the crossing window positive. No greedy output can be that small.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Weighted
open Several Thirds Successive

variable {F G : Form} {a : ℕ → ℤ} {b : ℤ → ℤ} {k : ℤ}

theorem early (p : Test F G) (h : Run F G a) (q : Line F G b) (v : Aligned a b 0 k) :
    0 < At F b (k-1) ∧ At F b (k-1) < F.value a 0 := by
  have eq := shared v F 0
  rw [Nat.add_zero,Nat.cast_zero,add_zero] at eq
  refine ⟨?_,by rw [eq]; exact increasing p.f q.inc (by omega)⟩
  let z := fun i : ℕ => if i=0 then (-2:ℤ) else i
  have small : score F z = moment F - 2*F.c 0 := by
    have u := change_first (v := z) (w := fun i => (i:ℤ)) p.f.wide
      (fun i gt => ite_eq_right (by omega))
    change score F z - moment F = F.c 0*(z 0-↑(0:ℕ)) at u
    rw [show z 0= -2 by rfl,Nat.cast_zero] at u
    linarith only [u]
  have c : b k=1 := v.here.symm.trans h.first
  have prev := q.gap p (k-1)
  rw [sub_add_cancel,c] at prev
  have lo : score F z ≤ At F b (k-1) := by
    apply score_mono p.f
    intro i _
    cases i with
    | zero =>
      rw [Nat.cast_zero,add_zero,show z 0= -2 by rfl]
      omega
    | succ i =>
      have u := v i
      rw [Nat.zero_add] at u
      rw [show k-1+↑i.succ=k+i by omega,← u]
      change (↑i.succ:ℤ) ≤ a i
      simpa only [Nat.cast_succ] using h.growth i
  have := p.early
  omega

theorem impossible (p : Test F G) (h : Run F G a) (q : Line F G b)
    (v : Aligned a b 0 k) : False := by
  obtain ⟨pos,lo⟩ := early p h q v
  have hi := lo.trans (p.larger h.inc (h.pos _) _)
  have no : ¬ Occurs a (At F b (k-1)) := by
    rintro ⟨i,out⟩
    obtain ⟨t,ht⟩ := v.occurs (Nat.zero_le i)
    exact q.avoid _ t (out.symm.trans ht.symm)
  rcases h.cover p.f p.g pos no with ⟨i,out⟩|⟨i,out⟩
  · exact (lo.trans_le ((p.f.ordered h.inc).monotone (Nat.zero_le i))).ne out.symm
  exact (hi.trans_le ((p.g.ordered h.inc).monotone (Nat.zero_le i))).ne out.symm

theorem nonperiodic (p : Test F G) (h : Run F G a) :
    ¬ Trap.Eventual (fun n => Occurs a n) := by
  intro ev
  obtain ⟨b,⟨t⟩⟩ := lift_tail h ev
  have q := t.line p.f p.g h
  have aligned : Aligned a b t.u 0 := by
    intro n
    rw [zero_add,t.same]
  obtain ⟨k,v⟩ := Weighted.restore p h q aligned
  exact impossible p h q v

theorem exists_unique (p : Test F G) :
    ∃! a, Run F G a ∧ ¬ Trap.Eventual (fun n => Occurs a n) := by
  have h := exists_run p.f.forward p.g.forward
  exact ⟨_,⟨h,nonperiodic p h⟩,fun _ q => q.1.unique h⟩

end Greedy.Weighted
