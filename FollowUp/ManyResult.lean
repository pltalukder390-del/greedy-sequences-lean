module

public import FollowUp.ManyRigid

/-!
# Unbounded sizes with all rules indispensable, for a single fixed greedy sequence
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Many
open Finset Several Mirror Coincidence Twelve

/-- Every size at least two occurs. The quantified sets consist of genuine
coefficient rules, and dropping any nonempty part loses the enumeration. -/
theorem every_size (n : ℕ) (lo : 2 ≤ n) :
    ∃ P T, Positive P ∧ Size P T n ∧ Irreducible (insert P (signedSet T)) nonet ∧
      ∀ a, Generates (insert P (signedSet T)) a → a = nonet := by
  suffices ∃ P T, Positive P ∧ Size P T n by
    obtain ⟨P,T,p,s⟩ := this
    exact ⟨P,T,p,s,s.1.irreducible,fun _ r => r.unique s.1.1.2⟩
  by_cases eq : n = 2
  · subst n
    exact ⟨skip,{1},skip_pos,(pair skip_pos).mpr ⟨skip_lag,rfl⟩⟩
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  let t := k+k/2
  exact ⟨alt,cut t,alt_pos,(arity alt_pos k).mpr ⟨alt_two,t,rfl,by unfold t; omega⟩⟩

theorem unbounded_for_one_positive (n : ℕ) :
    ∃ T, Size alt T (n+3) ∧ Irreducible (insert alt (signedSet T)) nonet := by
  let t := n+n/2
  exact ⟨cut t,(arity alt_pos n).mpr ⟨alt_two,t,rfl,by unfold t; omega⟩,
    (finite_model t).irreducible⟩

theorem actual_infinite :
    (insert alt (signedSet points)).Infinite ∧
      Irreducible (insert alt (signedSet points)) nonet :=
  ⟨((infinite_iff alt_pos).mpr ⟨alt_two,rfl⟩).2,infinite_model.irreducible⟩

theorem three_forms :
    insert alt (signedSet {1,4}) =
      ({alt,front 1 (by decide),front 4 (by decide)} : Set Form) := by
  have up : ∀ h ∈ ({1,4} : Set ℤ), 0 < h := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro h (rfl|rfl) <;> decide
  ext Q
  rw [Set.mem_insert_iff,member_iff up,Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨h,m,e,rfl⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
    rcases m with rfl|rfl
    · exact Or.inl rfl
    exact Or.inr rfl
  rintro (rfl|rfl)
  · exact ⟨1,by simp,by decide,rfl⟩
  exact ⟨4,by simp,by decide,rfl⟩

theorem mixed_triple :
    Irreducible {alt,front 1 (by decide),front 4 (by decide)} nonet ∧
      Exact (Occurs nonet) 2 9 r9 := by
  rw [← three_forms]
  exact ⟨((triple alt_pos).mpr ⟨alt_two,rfl⟩).1.irreducible,nonet_exact⟩

end Greedy.Many
