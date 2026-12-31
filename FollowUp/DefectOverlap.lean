module

public import FollowUp.DefectLine

/-!
# Extracting a conflicting pair from an omitted class
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

def Overlap (L : List Form) : Prop :=
  ∃ F G T z, L.Perm (F::G::T) ∧ Class F z ∧ Class G z

variable {L T : List Form} {F : Form} {M x N : ℤ}

theorem Overlap.cons (h : Overlap L) (P : Form) : Overlap (P::L) := by
  obtain ⟨F,G,T,z,e,p,q⟩ := h
  refine ⟨F,G,P::T,z,?_,p,q⟩
  exact ((e.cons P).trans (List.Perm.swap F P _)).trans
    ((List.Perm.swap G P T).cons F)

theorem short_overlap (m : 0 < M) (c : Common L M)
    (l : ∀ F ∈ L, offset F < x)
    (small : (allSites L initialLine x (x+M)).card < load M L) : Overlap L := by
  induction L with
  | nil => simp [load] at small
  | cons F L ih =>
    obtain ⟨p,d⟩ := c F List.mem_cons_self
    by_cases s : (allSites L initialLine x (x+M)).card < load M L
    · exact (ih c.tail (fun G g => l G (List.mem_cons_of_mem _ g)) s).cons F
    have overlap : ¬Disjoint (sites F initialLine x (x+M)) (allSites L initialLine x (x+M)) := by
      intro dis
      rw [all_cons,card_union_of_disjoint dis,line_portion m p d (l F List.mem_cons_self)] at small
      change _ < portion M F + load M L at small
      omega
    obtain ⟨z,u,v⟩ := not_disjoint_iff.mp overlap
    obtain ⟨_,_,G,g,h⟩ := all_iff.mp v
    obtain ⟨A,B,e⟩ := List.mem_iff_append.mp g
    refine ⟨F,G,A++B,z,?_,line_class (site_iff.mp u).2.2,line_class h⟩
    rw [e]
    exact List.perm_middle.cons F

theorem conflict_exists (c : Critical L M) (miss : ¬Complete L) : Overlap L := by
  obtain ⟨x,l⟩ := offset_upper L
  exact short_overlap c.pos c.rules l (line_short c miss x)

theorem perm_critical (c : Critical L M) (e : L.Perm T) : Critical T M := by
  refine ⟨c.pos,fun F f => c.rules F (e.mem_iff.mpr f),?_⟩
  exact (e.map (portion M)).sum_eq.symm.trans c.total

theorem perm_uniform (u : Uniform T N) (e : L.Perm T) : Uniform L N := by
  intro a inc x y w
  apply u a inc x y
  intro z l r
  obtain ⟨F,f,m⟩ := w z l r
  exact ⟨F,e.mem_iff.mp f,m⟩

end Greedy.Defect
