module

public import FollowUp.SpacingEquality
public import FollowUp.SpacingRun

/-!
# Equality restrictions for nonnegative triples
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spacing
open Finset Several Many

variable {P Q R : Form} {a : ℕ → ℤ} {i : ℕ}

theorem triple (p : Positive P) (q : Positive Q) (r : Positive R)
    (mid : 3 ≤ Q.slope) (big : 5 ≤ R.slope) :
    Admissible [R,Q,P] := by
  simp only [Admissible]
  refine ⟨r,?_,q,?_,p,?_,trivial⟩
  · exact show 4 < R.slope from big
  · exact show 2 < Q.slope from mid
  exact show 1 < P.slope from p.large

theorem bound_eight (h : Admissible [R,Q,P]) :
    ∃! a, Generates {F | F ∈ [R,Q,P]} a ∧ ∀ i, a (i+1)-a i ≤ 8 :=
  ⟨_,⟨terms_valid h.positive,gap h (terms_valid h.positive)⟩,
    fun _ t => t.1.unique (terms_valid h.positive)⟩

theorem triple_forced (h : Admissible [R,Q,P]) (r : Generates {F | F ∈ [R,Q,P]} a)
    (eq : a (i+1)-a i = 8) :
    P.slope = 2 ∧ Q.slope ≤ 4 ∧
      (∃ k, a k+a (k+P.d) = a i+1 ∧
        ∀ t : ℕ, t < 4 → a (k+t) = a k+t ∧ a (k+t+P.d) = a (k+P.d)+t) ∧
      (∃ k, Q.value a k = a i+2 ∧ Q.value a (k+1) = a i+6) ∧ Output R a (a i+4) := by
  have full : Filled [R,Q,P] a (a i) (a i+scale [R,Q,P]) :=
    ((equality_iff h r i).mp eq).full
  have p := h.positive P (by simp)
  have c : P.slope ≤ 2 := ceiling (U := [R,Q]) (L := []) h r.inc full (by norm_num)
  have two : P.slope = 2 := le_antisymm c p.large
  have four : Q.slope ≤ 4 := ceiling (U := [R]) (L := [P]) h r.inc full (by norm_num)
  refine ⟨two,four,?_,?_,midpoint h r.inc full⟩
  · obtain ⟨k,v⟩ := dense_support (U := [R,Q]) (F := P) (L := []) h r.inc full two
    have e := (v 0 (by norm_num)).1
    rw [Nat.add_zero,Coincidence.endpoints p two] at e
    refine ⟨k,by simpa [site,scale] using e,?_⟩
    intro t lt
    exact ⟨(v t lt).2.2 0 p.wide p.first,(v t lt).2.1⟩
  obtain ⟨k,v⟩ := forced_windows (U := [R]) (F := Q) (L := [P]) h r.inc full
  refine ⟨k,?_,?_⟩
  · simpa [site,scale] using v 0 (by norm_num)
  simpa [site,scale] using v 1 (by norm_num)

theorem middle_three (h : Admissible [R,Q,P]) (r : Generates {F | F ∈ [R,Q,P]} a)
    (eq : a (i+1)-a i = 8) (three : Q.slope = 3) :
    ∃ k, Q.value a k = a i+2 ∧ ∃ j ≤ Q.d, coeff Q j = 1 ∧
      a (k+1+j) = a (k+j)+2 ∧
      ∀ t ≤ Q.d, t ≠ j → 0 < coeff Q t → a (k+1+t) = a (k+t)+1 := by
  obtain ⟨k,l,u⟩ := (triple_forced h r eq).2.2.2.1
  exact ⟨k,l,single_extra (h.positive Q (by simp)) r.inc (by omega)⟩

theorem short_lag (h : Admissible [R,Q,P]) (r : Generates {F | F ∈ [R,Q,P]} a)
    (eq : a (i+1)-a i = 8) (d : P.d < 4) :
    ∃ k, 2*a k+P.d = a i+1 ∧ ∀ t : ℕ, t < 4+P.d → a (k+t) = a k+t := by
  obtain ⟨k,l,u⟩ := (triple_forced h r eq).2.2.1
  have e := (u P.d d).1
  refine ⟨k,by omega,?_⟩
  intro t lt
  by_cases b : t < 4
  · exact (u t b).1
  have := (u (t-P.d) (by omega)).2
  rw [show k+(t-P.d)+P.d = k+t by omega] at this
  omega

end Greedy.Spacing
