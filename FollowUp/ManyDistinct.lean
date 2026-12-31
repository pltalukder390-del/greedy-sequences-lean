module

public import FollowUp.ManySizes

/-!
# Counting actual coefficient rules and deleting arbitrary subfamilies
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Many
open Finset Several Mirror Coincidence Twelve

variable {P : Form} {T U : Set ℤ} {a : ℕ → ℤ} {h : ℤ}

def key (Q : Form) : ℤ := -Q.c 0

theorem key_signed (e : Proper h) : key (signed (-h) e) = h := by
  rw [key,(signed_coeff (-h) e).2.1]
  omega

theorem positive_separate (p : Positive P) : P ∉ signedSet T := by
  rintro ⟨u,m,e,rfl⟩
  have f := p.first
  have l := p.last
  rw [(signed_coeff (-u) e).2.1] at f
  rw [(signed_coeff (-u) e).2.2] at l
  omega

theorem signed_mono (s : U ⊆ T) : signedSet U ⊆ signedSet T := by
  rintro Q ⟨h,m,e,rfl⟩
  exact ⟨h,s m,e,rfl⟩

theorem key_inj (T : Set ℤ) : Set.InjOn key (signedSet T) := by
  rintro _ ⟨h,m,e,rfl⟩ _ ⟨k,n,d,rfl⟩ eq
  rw [key_signed,key_signed] at eq
  subst k
  rfl

theorem key_set (ok : ∀ u ∈ T, Proper u) : key '' (signedSet T) = T := by
  ext h
  constructor
  · rintro ⟨_,⟨k,m,e,rfl⟩,rfl⟩
    rwa [key_signed]
  intro m
  exact ⟨_,⟨h,m,ok h m,rfl⟩,key_signed (ok h m)⟩

theorem actual_finite (r : Presents P T a) :
    (insert P (signedSet T)).Finite ↔ T.Finite := by
  constructor
  · intro f
    rw [← key_set r.1]
    exact Set.Finite.image _ (f.subset (Set.subset_insert _ _))
  intro finite
  have t : (key '' signedSet T).Finite := by rwa [key_set r.1]
  exact (t.of_finite_image (key_inj T)).insert _

theorem actual_size (p : Positive P) (r : Presents P T a) (fin : T.Finite) :
    (insert P (signedSet T)).ncard = T.ncard+1 := by
  have f := (actual_finite r).mpr fin
  rw [Set.ncard_insert_of_notMem (positive_separate p) (f.subset (Set.subset_insert _ _))]
  exact congrArg (·+1) (by rw [← (key_inj T).ncard_image,key_set r.1])

def Irreducible (R : Set Form) (a : ℕ → ℤ) :=
  Generates R a ∧ ∀ S : Set Form, S ⊆ R → Generates S a → R ⊆ S

theorem Minimal.irreducible (r : Minimal P T a) :
    Irreducible (insert P (signedSet T)) a := by
  refine ⟨r.1.2,?_⟩
  intro S sub g
  have pm : P ∈ S := by
    by_contra no
    apply r.2.1
    apply r.1.2.preserve (Set.subset_insert _ _)
    refine ⟨S,?_,g⟩
    intro Q q
    exact (Set.mem_insert_iff.mp (sub q)).resolve_left (fun e => no (e ▸ q))
  let U : Set ℤ := {h | h ∈ T ∧ ∃ e : Proper h, signed (-h) e ∈ S}
  have st : U ⊆ T := fun _ m => m.1
  have eq : insert P (signedSet U) = S := by
    ext Q
    constructor
    · intro m
      rcases Set.mem_insert_iff.mp m with rfl|⟨h,⟨_,⟨e,q⟩⟩,d,rfl⟩
      · exact pm
      exact q
    intro q
    rcases Set.mem_insert_iff.mp (sub q) with rfl|⟨h,m,e,rfl⟩
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨h,⟨m,e,q⟩,e,rfl⟩
  have pres : Presents P U a := ⟨fun h m => r.1.1 h (st m),by rwa [eq]⟩
  have e := Set.Subset.antisymm (r.2.2 U st pres) st
  rw [e,eq]

theorem irreducible_iff (p : Positive P) (ok : ∀ h ∈ T, Proper h) :
    Irreducible (insert P (signedSet T)) a ↔ Minimal P T a := by
  refine ⟨fun g => ⟨⟨ok,g.1⟩,?_,?_⟩,Minimal.irreducible⟩
  · intro bad
    apply positive_separate (T := T) p
    exact g.2 (signedSet T) (Set.subset_insert _ _) bad (Set.mem_insert _ _)
  intro U sub r h m
  have mem : signed (-h) (ok h m) ∈ insert P (signedSet T) :=
    Set.mem_insert_of_mem _ ⟨h,m,ok h m,rfl⟩
  have f : signed (-h) (ok h m) ∈ insert P (signedSet U) :=
    g.2 _ (Set.insert_subset_insert (signed_mono sub)) r.2 mem
  have ne : signed (-h) (ok h m) ≠ P := by
    intro e
    exact positive_separate (T := T) p ⟨h,m,ok h m,e.symm⟩
  have w := (Set.mem_insert_iff.mp f).resolve_left ne
  rw [← key_set r.1]
  exact ⟨_,w,key_signed (ok h m)⟩

end Greedy.Many
