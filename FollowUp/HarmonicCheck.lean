module

public import FollowUp.HarmonicTable

/-!
# Exhaustive validation of a sheet, including unrealizable spaced words
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

abbrev Window := Finset ℕ × Finset ℕ

def windows : ℕ → List Window
  | 0 => [(∅,∅)]
  | n+1 => (windows n).flatMap fun x =>
    [x,(insert n x.1,x.2),(x.1,insert n x.2)]

theorem erase_last {U : Finset ℕ} {w : ℕ} (h : U ⊆ range (w+1)) :
    U.erase w ⊆ range w := by
  intro x hx
  obtain ⟨ne,mem⟩ := mem_erase.mp hx
  have := mem_range.mp (h mem)
  exact mem_range.mpr (by omega)

theorem enumerated {w : ℕ} {U V : Finset ℕ} (l : U ⊆ range w) (r : V ⊆ range w)
    (dis : Disjoint U V) : (U,V) ∈ windows w := by
  induction w generalizing U V with
  | zero =>
    have a : U = ∅ := by simpa using l
    have b : V = ∅ := by simpa using r
    simp [a,b,windows]
  | succ w ih =>
    have d : Disjoint (U.erase w) (V.erase w) :=
      dis.mono (erase_subset _ _) (erase_subset _ _)
    rw [windows,List.mem_flatMap]
    refine ⟨(U.erase w,V.erase w),ih (erase_last l) (erase_last r) d,?_⟩
    by_cases u : w ∈ U
    · have v := disjoint_left.mp dis u
      simp only [List.mem_cons]
      exact Or.inr (Or.inl (Prod.ext (insert_erase u).symm (erase_eq_of_notMem v).symm))
    · by_cases v : w ∈ V
      · simp only [List.mem_cons]
        exact Or.inr (Or.inr (Or.inl (Prod.ext (erase_eq_of_notMem u).symm (insert_erase v).symm)))
      · exact List.mem_cons.mpr (Or.inl (Prod.ext (erase_eq_of_notMem u).symm
          (erase_eq_of_notMem v).symm))

def audit (d : Sheet) (b : Margin) : Bool :=
  decide (0 < d.w ∧ 0 < d.m ∧ 0 < d.D ∧ 0 ≤ d.cap 2 + d.cap 3 ∧
    0 ≤ b.B ∧ 0 ≤ b.C ∧ 0 ≤ b.L) &&
  [2,3].all fun k =>
    (List.range d.m).all (fun r => decide (d.flat k ≤ d.phi k r {0})) &&
    (windows d.w).all fun z =>
      if allowed d.w k z.1 z.2 then
        (List.range d.m).all fun r => decide (checks d b k r z.1 z.2)
      else true

theorem audit_sound {d : Sheet} {b : Margin} (e : audit d b = true) : Sound d b := by
  unfold audit at e
  rw [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at e
  obtain ⟨⟨w,m,D,c,p,q,r⟩,test⟩ := e
  refine ⟨w,m,D,c,p,q,r,?_,?_⟩
  · intro k hk j hj
    have t := test k (by simpa using hk)
    rw [Bool.and_eq_true] at t
    exact of_decide_eq_true ((List.all_eq_true.mp t.1) j (List.mem_range.mpr hj))
  · intro k hk j hj U V h
    have t := test k (by simpa using hk)
    rw [Bool.and_eq_true] at t
    have s := List.all_eq_true.mp t.2 (U,V) (enumerated h.1 h.2.1 h.2.2.1)
    change (if allowed d.w k U V then (List.range d.m).all
      (fun i => decide (checks d b k i U V)) else true) = true at s
    rw [ite_eq_left h,List.all_eq_true] at s
    exact of_decide_eq_true (s j (List.mem_range.mpr hj))

end Greedy.Harmonic
