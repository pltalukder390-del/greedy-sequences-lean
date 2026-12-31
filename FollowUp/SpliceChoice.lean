module

public import FollowUp.SpliceFree

/-!
# At most one of two neighboring candidates can be forbidden
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

def Shadow (B : Finset ℕ) (v : ℕ) : Prop :=
  ∃ t, Cut B t ∧ 3*t ≤ v ∧ v ≤ 3*t+1

structure Trace (P B C : Finset ℕ) : Prop where
  old : P ⊆ C
  jump : ∀ a ∈ C, a ∉ P → total P+1 < a
  cuts : ∀ v, Cut C v → v ≤ total P ∨ Shadow B v

variable {P B C : Finset ℕ} {a b u v y : ℕ}

theorem Shadow.small (B : Finset ℕ) (h : u ≤ 1) : Shadow B u :=
  ⟨0,cut_zero _,Nat.zero_le _,h⟩

theorem Shadow.keep (ht : Below B b) (h : Shadow B v) : Shadow (insert b B) v := by
  obtain ⟨t,c,l,r⟩ := h
  exact ⟨t,c.keep ht,l,r⟩

theorem Trace.high_gap (tr : Trace P B C) (hu : Cut C u) (hv : Cut C v)
    (high : total P < u) (h : u < v) : u + (total P+1) < v := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  obtain ⟨x,hx,lo,_,sm⟩ := gap_member h
  have limit : total P+1 < i := by
    by_contra! le
    have sub : before C i ⊆ P := by
      intro z hz
      obtain ⟨hz,lt⟩ := mem_before.mp hz
      by_contra miss
      have := tr.jump z hz miss
      omega
    exact high.not_ge (sum_le_sum_of_subset sub)
  omega

theorem shadow_difference (ht : Below B b) (pb : 0 < b)
    (free : ConsecutiveSumFree (insert b B)) (su : Shadow B u) (sv : Shadow B v)
    (e : v = u + y) (l : 3*b ≤ y+1) (r : y ≤ 3*b+1) : False := by
  obtain ⟨a,ha,al,ar⟩ := su
  obtain ⟨d,hd,dl,dr⟩ := sv
  exact free_no_hit ht pb free ⟨a,d,ha,hd,by omega⟩

theorem Trace.obstruction (tr : Trace P B C) (ht : Below B b)
    (big : total P+1 < b) (free : ConsecutiveSumFree (insert b B))
    (l : 3*b ≤ y+1) (r : y ≤ 3*b+1) (hit : Hit C y) :
    ∃ u v, Cut C u ∧ Cut C v ∧ 1 < u ∧ u ≤ total P ∧ total P < v ∧ v = u+y := by
  obtain ⟨u,v,hu,hv,e⟩ := hit
  have high : total P < v := by omega
  have sv := (tr.cuts v hv).resolve_left high.not_ge
  have no : ¬Shadow B u := fun su => shadow_difference ht (by omega) free su sv e l r
  exact ⟨u,v,hu,hv,lt_of_not_ge (fun h => no (Shadow.small B h)),
    (tr.cuts u hu).resolve_right no, high, e⟩

theorem Trace.choose (tr : Trace P B C) (pos : Positive C) (ht : Below B b)
    (big : total P+1 < b) (free : ConsecutiveSumFree (insert b B))
    (l : 3*b ≤ y+1) (r : y ≤ 3*b) :
    ¬Hit C y ∨ ¬Hit C (y+1) := by
  by_contra! both
  obtain ⟨u,v,hu,hv,up,ub,vl,e⟩ := tr.obstruction ht big free l (by omega) both.1
  obtain ⟨s,t,hs,hs',sp,sb,tl,f⟩ := tr.obstruction ht big free (by omega) (by omega) both.2
  rcases lt_trichotomy v t with lt|eq|gt
  · have := tr.high_gap hv hs' vl lt
    omega
  · have := hs.spacing hu (by omega) (by omega) pos
    omega
  · have := tr.high_gap hs' hv tl gt
    omega

end Greedy.Splice
