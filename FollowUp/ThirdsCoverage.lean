module

public import FollowUp.ThirdsVectors

/-!
# The grid tests apply to every vector allowed by the scan

The first rule and the dimensions are fixed. The remaining index or
ordered pair of indices is determined by the vector of the second rule.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open Several

variable {F G : Form} {a : ℕ → ℤ} {L M : List ℕ}

theorem counts_agree (p : Same F (marks F.d L)) (q : Same F (marks F.d M))
    (i : ℕ) (hi : i ≤ F.d) : L.count i = M.count i := by
  rcases hi.eq_or_lt with rfl|lt
  · have h := p.last.symm.trans q.last
    simp only [marks] at h
    omega
  have h := (p.coeff i lt).symm.trans (q.coeff i lt)
  simp only [marks] at h
  omega

theorem unique3 {i j : ℕ} (hi : i ≤ G.d) (p : Same G (marks G.d [i]))
    (q : Same G (marks G.d [j])) : i=j := by
  have eq := counts_agree p q i hi
  by_contra ne
  simp [Ne.symm ne] at eq

theorem unique4 {i j k l : ℕ} (lo : i ≤ j) (hi : j ≤ G.d) (lo' : k ≤ l) (hi' : l ≤ G.d)
    (p : Same G (marks G.d [i,j])) (q : Same G (marks G.d [k,l])) : i=k ∧ j=l := by
  have sub : ∀ x ∈ [i,j], x ∈ [k,l] := by
    intro x hx
    have le : x ≤ G.d := by simp at hx; omega
    rw [← List.count_pos_iff,← counts_agree p q x le]
    exact List.count_pos_iff.mpr hx
  have sup : ∀ x ∈ [k,l], x ∈ [i,j] := by
    intro x hx
    have le : x ≤ G.d := by simp at hx; omega
    rw [← List.count_pos_iff,counts_agree p q x le]
    exact List.count_pos_iff.mpr hx
  simp at sub sup
  omega

theorem full23 (f : Rule F) (g : Rule G) (hf : 0 < F.c 0) (hg : 0 < G.c 0)
    (sf : F.slope = 2) (sg : G.slope = 3) (lf : F.d ≤ 4) (lg : G.d ≤ 4) :
    ∃! j, (F.d,G.d,j) ∈ grid23 ∧ Same G (marks G.d [j]) ∧
      (Run F G seq ↔ (F.d,G.d,j) ∈ grid23.filter keep23) := by
  obtain ⟨j,hj,h⟩ := vector3 g hg sg
  have m := within23.mpr ⟨f.wide,lf,g.wide,lg,hj⟩
  refine ⟨j,⟨m,h,((vector2 f hf sf).run h).trans (membership23 m).symm⟩,?_⟩
  exact fun _ z => (unique3 hj h z.2.1).symm

theorem full24 (f : Rule F) (g : Rule G) (hf : 0 < F.c 0) (hg : 0 < G.c 0)
    (sf : F.slope = 2) (sg : G.slope = 4) (lf : F.d ≤ 4) (lg : G.d ≤ 3) :
    ∃! u : ℕ × ℕ, (F.d,G.d,u.1,u.2) ∈ grid24 ∧ Same G (marks G.d [u.1,u.2]) ∧
      (Run F G seq ↔ (F.d,G.d,u.1,u.2) ∈ grid24.filter keep24) := by
  obtain ⟨j,k,hj,hk,h⟩ := vector4 g hg sg
  have m := within24.mpr ⟨f.wide,lf,g.wide,lg,hj,hk⟩
  refine ⟨(j,k),⟨m,h,((vector2 f hf sf).run h).trans (membership24 m).symm⟩,?_⟩
  intro u z
  obtain ⟨_,_,_,_,hu,hv⟩ := within24.mp z.1
  exact Prod.ext_iff.mpr (unique4 hu hv hj hk z.2.1 h)

end Greedy.Thirds
