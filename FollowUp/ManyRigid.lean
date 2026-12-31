module

public import FollowUp.ManyOct

/-!
# The period-eight enumeration has a single presentation
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Many
open Finset Several Mirror Coincidence Twelve

variable {P : Form} {a : ℕ → ℤ} {T : Set ℤ}

theorem single_form {h : ℤ} (l : 0 < h) (Q : Form) :
    Q ∈ signedSet {h} ↔ Q = front h l := by
  rw [member_iff (T := {h}) (by intro t ht; rwa [Set.mem_singleton_iff.mp ht])]
  simp [l]

theorem singleton_iff {h : ℤ} (l : 0 < h) :
    Presents P {h} a ↔ Several.Run P (front h l) a := by
  have e : ∀ Q, Q ∈ signedSet {h} ↔ Q = front h l := single_form l
  constructor
  · rintro ⟨_,r⟩
    refine ⟨r.first,r.inc,fun n hn => ⟨r.accepts n hn _ (Set.mem_insert _ _),
      r.accepts n hn _ (Set.mem_insert_of_mem _ ((e _).mpr rfl))⟩,?_⟩
    intro i x lo u v
    apply r.least i x lo
    intro Q q
    rw [Set.mem_insert_iff,e] at q
    rcases q with rfl|rfl
    · exact u
    exact v
  intro r
  refine ⟨?_,r.first,r.inc,?_,?_⟩
  · intro k m
    rw [Set.mem_singleton_iff.mp m]
    unfold Proper; omega
  · intro n hn Q q
    rw [Set.mem_insert_iff,e] at q
    rcases q with rfl|rfl
    · exact (r.accepts n hn).1
    exact (r.accepts n hn).2
  intro i x lo ok
  exact r.least i x lo (ok _ (Set.mem_insert _ _))
    (ok _ (Set.mem_insert_of_mem _ ((e _).mpr rfl)))

theorem all_eight (p : Positive P) :
    Presents P T oct ↔ LagTwo P ∧ T = {2} := by
  constructor
  · intro r
    have only (h : ℤ) (m : h ∈ T) := safe8.mp (r.safe m)
    have c := r.covers p (fun h m => by rw [only h m]; decide)
    have two : 2 ∈ T := by
      by_contra bad
      have none (z : ℤ) : ¬ Hit oct T z := by
        rintro ⟨h,m,_⟩
        exact bad ((only h m) ▸ m)
      exact separate_pair p oct_inc
        ((c 4 (by decide) (by rw [oct_spec,s8,r8]; decide)).resolve_right (none 4))
        ((c (4+1) (by decide) (by rw [oct_spec,s8,r8]; decide)).resolve_right (none _))
    have eq : T = {2} := Set.Subset.antisymm (fun h u => Set.mem_singleton_iff.mpr (only h u))
      (Set.singleton_subset_iff.mpr two)
    subst T
    have joint := (singleton_iff (by decide : (0:ℤ) < 2)).mp r
    exact ⟨rule_eight p joint (read_head joint (by decide) (by decide) view8),rfl⟩
  rintro ⟨w,rfl⟩
  exact (singleton_iff (by decide : (0:ℤ) < 2)).mpr (oct_pair p w)

theorem minimal_eight (p : Positive P) :
    Minimal P T oct ↔ LagTwo P ∧ T = {2} := by
  refine ⟨fun r => (all_eight p).mp r.1,?_⟩
  rintro ⟨w,rfl⟩
  refine ⟨(all_eight p).mpr ⟨w,rfl⟩,?_,?_⟩
  · intro g
    have l : oct 4 < 8 := by decide
    have none : ¬ Hit oct {2} 8 := by
      rintro ⟨h,m,i,e⟩
      rw [Set.mem_singleton_iff.mp m] at e
      apply (no_front_eight (oct_pair p w)
        (read_head (oct_pair p w) (by decide) (by decide) view8) (Or.inl rfl))
      exact ⟨i,by rwa [front_value]⟩
    have up : ∀ h ∈ ({2} : Set ℤ), 0 < h := by simp
    have x := g.least 4 8 l (signed_allowed up g.inc l none)
    exact (show ¬ oct (4+1) ≤ 8 by decide) x
  intro U _ r
  rw [((all_eight p).mp r).2]

end Greedy.Many
