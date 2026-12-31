module

public import FollowUp.ManyBases

/-!
# All inclusion-minimal presentations of the same greedy word
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Many
open Finset Several Mirror Coincidence Twelve

variable {P : Form} {T U : Set ℤ}

theorem standard_one (p : Positive P) (w : LagTwo P) :
    Presents P {1} nonet := by
  apply (all_nine p).mpr
  refine ⟨?_,by simp,Or.inl w⟩
  intro h hx
  rw [Set.mem_singleton_iff] at hx
  rw [hx]
  decide

theorem basis_presents (p : Positive P) (w : Two P 1 2) (b : Basis T) :
    Presents P T nonet :=
  (all_nine p).mpr ⟨b.full.1,b.full.2.1,Or.inr ⟨w,b.full.2.2⟩⟩

theorem lag_excludes_pair (w : Two P 1 2) : ¬LagTwo P := by
  intro lag
  have := w.1
  have := lag.1
  omega

theorem basis_minimal (p : Positive P) (w : Two P 1 2) (b : Basis T) :
    Minimal P T nonet := by
  refine ⟨basis_presents p w b,five_needs_positive b.full.1,?_⟩
  intro U sub r
  obtain ⟨_,one,choice⟩ := (all_nine p).mp r
  obtain ⟨V,v,sub'⟩ :=
    extract_basis one (choice.resolve_left (lag_excludes_pair w)).2
  rw [basis_incomparable v b (Set.Subset.trans sub' sub)]
  exact sub'

theorem minimal_nine (p : Positive P) :
    Minimal P T nonet ↔ (LagTwo P ∧ T = {1}) ∨ (Two P 1 2 ∧ Basis T) := by
  constructor
  · rintro ⟨r,_,minim⟩
    obtain ⟨_,one,choice⟩ := (all_nine p).mp r
    rcases choice with w|⟨w,f⟩
    · have sub : ({1} : Set ℤ) ⊆ T := Set.singleton_subset_iff.mpr one
      exact Or.inl ⟨w,Set.Subset.antisymm (minim _ sub (standard_one p w)) sub⟩
    obtain ⟨V,v,sub⟩ := extract_basis one f
    have e := Set.Subset.antisymm (minim _ sub (basis_presents p w v)) sub
    exact Or.inr ⟨w,e.symm ▸ v⟩
  rintro (⟨w,rfl⟩|⟨w,b⟩)
  · have r := standard_one p w
    exact ⟨r,five_needs_positive (clean9 r),fun _ _ s =>
      Set.singleton_subset_iff.mpr ((all_nine p).mp s).2.1⟩
  exact basis_minimal p w b

theorem Generates.preserve {R S : Set Form} {a : ℕ → ℤ}
    (r : Generates R a) (s : S ⊆ R)
    (u : ∃ U : Set Form, U ⊆ S ∧ Generates U a) : Generates S a := by
  obtain ⟨U,q,v⟩ := u
  exact ⟨r.first,r.inc,fun n l f m => r.accepts n l f (s m),
    fun i x l ok => v.least i x l fun f m => ok f (q m)⟩

theorem alt_two : Two alt 1 2 := by unfold Two; decide

theorem finite_model (t : ℕ) : Minimal alt (cut t) nonet :=
  basis_minimal alt_pos alt_two (Or.inr ⟨t,rfl⟩)

theorem infinite_model : Minimal alt points nonet :=
  basis_minimal alt_pos alt_two (Or.inl rfl)

end Greedy.Many
