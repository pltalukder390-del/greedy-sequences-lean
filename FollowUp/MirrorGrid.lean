module

public import FollowUp.MirrorEarly
public import FollowUp.MirrorMiddle
public import FollowUp.MirrorLate
public import FollowUp.MirrorUnits

/-!
# Exact support and sharp gap bound for every even p ≥ 20
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

variable {q i t p : ℤ} {a : ℕ → ℤ} {A : ℤ → Prop}

theorem Row.complete (hq : 10 ≤ q) (r : Row q i t) : ∃ d, Good q i t d := by
  cases r with
  | a hi ht =>
    by_cases last : t = 2*q+1
    · subst t
      by_cases done : i = q
      · exact ⟨_,good_a1 hq done⟩
      exact ⟨_,good_a0 hq (by omega)⟩
    exact ⟨1, Inside.good hq (.a hi (by omega))⟩
  | b hi ht =>
    by_cases last : t = q
    · subst t; exact ⟨_,good_b1 hq hi⟩
    by_cases last : t = 2*q+2
    · subst t; exact ⟨_,good_b2 hq hi⟩
    by_cases last : t = 3*q+3
    · subst t; exact ⟨_,good_b3 hq hi⟩
    exact ⟨1, Inside.good hq (.b hi (by omega))⟩
  | c hi ht =>
    by_cases last : t = q
    · subst t; exact ⟨_,good_c1 hq hi⟩
    by_cases last : t = 2*q+2+q%2
    · subst t; exact ⟨_,good_c2 hq hi⟩
    exact ⟨1, Inside.good hq (.c hi (by omega))⟩
  | d hi ht =>
    by_cases last : t = q
    · subst t; exact ⟨_,good_d1 hq hi⟩
    by_cases last : t = 2*q+3+q%2
    · subst t; exact ⟨_,good_d2 hq hi⟩
    by_cases last : t = 3*q+1
    · subst t; exact ⟨_,good_d3 hq hi⟩
    exact ⟨1, Inside.good hq (.d hi (by omega))⟩
  | e hi ht =>
    by_cases last : t = q
    · subst t; exact ⟨_,good_e1 hq hi⟩
    by_cases last : t = 2*q+4+q%2
    · subst t; exact ⟨_,good_e2 hq hi⟩
    by_cases last : t = 3*q+2
    · subst t; exact ⟨_,good_e3 hq hi⟩
    exact ⟨1, Inside.good hq (.e hi (by omega))⟩
  | f hi ht =>
    by_cases last : t = q
    · subst t; exact ⟨_,good_f1 hq hi⟩
    by_cases last : t = 2*q+5+q%2
    · subst t; exact ⟨_,good_f2 hq hi⟩
    by_cases last : t = 3*q+2
    · subst t; exact ⟨_,good_f3 hq hi⟩
    exact ⟨1, Inside.good hq (.f hi (by omega))⟩
  | g hi ht =>
    by_cases last : t = q
    · subst t; exact ⟨_,good_g1 hq hi⟩
    by_cases last : t = 2*q+5+q%2
    · subst t; exact ⟨_,good_g2 hq hi⟩
    by_cases last : t = 3*q+1
    · subst t; exact ⟨_,good_g3 hq hi⟩
    exact ⟨1, Inside.good hq (.g hi (by omega))⟩
  | h hi ht =>
    by_cases last : t = q
    · subst t; exact ⟨_,good_h1 hq hi⟩
    by_cases last : t = 2*q+6+q%2
    · subst t; exact ⟨_,good_h2 hq hi⟩
    by_cases last : t = 3*q+2
    · subst t; exact ⟨_,good_h3 hq hi⟩
    exact ⟨1, Inside.good hq (.h hi (by omega))⟩
  | k hi ht =>
    by_cases last : t = q
    · subst t; exact ⟨_,good_k1 hq hi⟩
    by_cases last : t = 2*q+7+q%2
    · subst t; exact ⟨_,good_k2 hq hi⟩
    by_cases last : t = 3*q+2
    · subst t; exact ⟨_,good_k3 hq hi⟩
    exact ⟨1, Inside.good hq (.k hi (by omega))⟩

theorem valid_grid (hq : 10 ≤ q) : Valid (2*q) (grid q) where
  one := ⟨0,1,.a (by omega) (by omega),by simp [loc]⟩
  positive := by
    rintro _ ⟨j,u,r,rfl⟩
    have := r.bounds hq
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by omega) (by omega)) (by omega)
  step := by
    rintro _ ⟨j,u,r,rfl⟩
    obtain ⟨_,hd⟩ := r.complete hq
    exact ⟨_,hd.1⟩

/-- A non-vacuous characterization for every even parameter at least twenty. -/
theorem large_run (hq : 10 ≤ q) :
    ∃ a, Several.Run (back (2*q) (by omega)) (front (2*q) (by omega)) a ∧
      ∀ x, Occurs a x ↔ grid q x :=
  realize (valid_grid hq) (by omega)

theorem actual_edge (hp : 0 < p) (r : Several.Run (back p hp) (front p hp) a)
    (spec : ∀ x, Occurs a x ↔ A x) (j : ℕ) : Edge A (a j) (a (j+1)) := by
  refine ⟨(spec _).mp ⟨_,rfl⟩,(spec _).mp ⟨_,rfl⟩,r.inc (by omega),?_⟩
  intro z h1 h2 hz
  obtain ⟨k,rfl⟩ := (spec z).mpr hz
  have := r.inc.lt_iff_lt.mp h1
  have := r.inc.lt_iff_lt.mp h2
  omega

theorem largest_gap (hq : 10 ≤ q)
    (r : Several.Run (back (2*q) (by omega)) (front (2*q) (by omega)) a) :
    (∀ j, a (j+1)-a j ≤ 2*q+2) ∧ ∃ j, a (j+1)-a j = 2*q+2 := by
  have spec := (valid_grid hq).characterize r
  have edges := actual_edge _ r spec
  constructor
  · intro j
    obtain ⟨i,t,rt,eq⟩ := (edges j).left
    obtain ⟨d,s,m⟩ := rt.complete hq
    have e := edges j
    rw [eq] at e
    rw [eq,e.unique s.toEdge]
    unfold loc
    omega
  have special := jump_a1 (i := q) hq rfl
  obtain ⟨j,hj⟩ := (spec _).mpr special.left
  have e := edges j
  rw [hj] at e
  exact ⟨j,by rw [hj,e.unique special]; unfold loc; omega⟩

end Greedy.Mirror
