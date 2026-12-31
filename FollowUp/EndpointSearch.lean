module

public import FollowUp.HarmonicFinite

/-!
# Certified pruning of the finite interval search
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic.EndPoint
open Finset

/-- On the branch containing i, every member of s up through i has
already been selected. All short consecutive sums ending at i are forced. -/
def banned (s : Finset ℕ) (i : ℕ) : Finset ℕ :=
  (s.filter (· ≤ i)).biUnion fun j =>
    let u := (Icc j i) ∩ s
    if 2 ≤ u.card ∧ u.card ≤ 4 then {∑ x ∈ u, x} else ∅

def search (price : ℕ → ℕ) (budget : ℕ) : ℕ → ℕ → Finset ℕ → Bool
  | 0, _, s => decide ((∑ x ∈ s, price x) ≤ budget)
  | f+1, i, s =>
    if (∑ x ∈ s, price x) ≤ budget then true else
    if i ∈ s then
      search price budget f (i+1) (s.erase i) &&
      search price budget f (i+1) (s \ banned s i)
    else search price budget f (i+1) s

structure Tracks (A s : Finset ℕ) (i : ℕ) : Prop where
  sub : A ⊆ s
  early : ∀ x ∈ s, x < i → x ∈ A

variable {A s : Finset ℕ} {i : ℕ}

theorem Tracks.keep (t : Tracks A s i) (free : ShortFree A) (selected : i ∈ A) :
    Tracks A (s \ banned s i) (i+1) := by
  have old (x : ℕ) (h : x ∈ s) (l : x ≤ i) : x ∈ A := by
    rcases l.eq_or_lt with e|e
    · exact e.symm ▸ selected
    · exact t.early _ h e
  constructor
  · intro x hx
    refine mem_sdiff.mpr ⟨t.sub hx,?_⟩
    intro hb
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hb
    have e : Icc j i ∩ s = Icc j i ∩ A := by
      ext z
      rw [mem_inter,mem_inter]
      exact ⟨fun p => ⟨p.1,old _ p.2 (mem_Icc.mp p.1).2⟩,fun p => ⟨p.1,t.sub p.2⟩⟩
    dsimp only at h
    rw [e] at h
    split at h
    · next c =>
        exact free j i c.1 c.2 ((mem_singleton.mp h) ▸ hx)
    · exact notMem_empty _ h
  · intro x hx h
    exact old x (mem_sdiff.mp hx).1 (by omega)

theorem Tracks.skip (t : Tracks A s i) (no : i ∉ A) :
    Tracks A (s.erase i) (i+1) := by
  constructor
  · intro x hx
    exact mem_erase.mpr ⟨fun e => no (e ▸ hx),t.sub hx⟩
  · intro x hx h
    obtain ⟨ne,p⟩ := mem_erase.mp hx
    exact t.early x p (by omega)

theorem search_sound {price : ℕ → ℕ} {budget fuel : ℕ}
    (free : ShortFree A) (track : Tracks A s i)
    (ok : search price budget fuel i s = true) : ∑ x ∈ A, price x ≤ budget := by
  induction fuel generalizing i s with
  | zero =>
    rw [search,decide_eq_true_eq] at ok
    exact (sum_le_sum_of_subset track.sub).trans ok
  | succ f ih =>
    rw [search] at ok
    split at ok
    · next small => exact (sum_le_sum_of_subset track.sub).trans small
    split at ok
    · rw [Bool.and_eq_true] at ok
      by_cases h : i ∈ A
      · exact ih (track.keep free h) ok.2
      · exact ih (track.skip h) ok.1
    · next e =>
        have h := track.skip (fun h => e (track.sub h))
        rw [erase_eq_of_notMem e] at h
        exact ih h ok

theorem search_interval {price : ℕ → ℕ} {budget fuel X N : ℕ}
    (free : ShortFree A) (sub : A ⊆ Icc X N)
    (ok : search price budget fuel X (Icc X N) = true) : ∑ x ∈ A, price x ≤ budget :=
  search_sound free ⟨sub,fun _ h e => False.elim ((mem_Icc.mp h).1.not_gt e)⟩ ok

end Greedy.Harmonic.EndPoint
