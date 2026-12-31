module

public import FollowUp.SpacingOne

/-!
# A criterion for equality using one consecutive block per rule
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spacing
open Finset Several Many

def Aligned (L : List Form) (a : ℕ → ℤ) (x : ℤ) :=
  ∀ (U : List Form) (F : Form) (V : List Form), L = U ++ F::V →
    ∃ k, ∀ i < 2^U.length, F.value a (k+i) = site x V i

variable {L : List Form} {F : Form} {a : ℕ → ℤ} {x : ℤ}

theorem Aligned.split (s : Aligned (F::L) a x) :
    Output F a (x+scale L) ∧ Aligned L a x ∧ Aligned L a (x+scale L) := by
  obtain ⟨k,v⟩ := s [] F L rfl
  refine ⟨⟨k,by simpa [site] using v 0 (by decide)⟩,?_,?_⟩
  · intro U G V e
    obtain ⟨j,q⟩ := s (F::U) G V (by rw [List.cons_append,e])
    refine ⟨j,fun i t => q i ?_⟩
    rw [List.length_cons,pow_succ]
    omega
  intro U G V e
  obtain ⟨j,q⟩ := s (F::U) G V (by rw [List.cons_append,e])
  refine ⟨j+2^U.length,?_⟩
  intro i t
  rw [Nat.add_assoc,q _ (by rw [List.length_cons,pow_succ]; omega),e,
    scale_append,scale_cons,site,site]
  unfold scale
  push_cast
  ring

theorem Aligned.full (s : Aligned L a x) : Filled L a x (x+scale L) := by
  induction L generalizing x with
  | nil =>
    intro z lo hi
    have : scale [] = 1 := rfl
    omega
  | cons F L ih =>
    obtain ⟨m,l,r⟩ := s.split
    rw [scale_cons]
    intro z lo hi
    rw [marked_cons]
    rcases lt_trichotomy z (x+scale L) with lt|eq|gt
    · exact Or.inr (ih l z lo lt)
    · exact Or.inl (eq.symm ▸ m)
    exact Or.inr (ih r z gt (by omega))

theorem filled_iff (h : Admissible L) (inc : StrictMono a) :
    Filled L a x (x+scale L) ↔ Aligned L a x := by
  refine ⟨?_,Aligned.full⟩
  rintro full U F V rfl
  exact forced_windows h inc full

theorem equality_iff (h : Admissible L) (r : Generates {F | F ∈ L} a) (i : ℕ) :
    a (i+1)-a i = scale L ↔ Aligned L a (a i) := by
  rw [← filled_iff h r.inc]
  constructor
  · intro eq
    rw [show a i+scale L = a (i+1) by omega]
    exact marked_of_gap h r i
  intro full
  have le : a (i+1)-a i ≤ scale L := gap h r i
  by_contra ne
  obtain ⟨F,m,k,e⟩ := full (a (i+1)) (r.inc (by omega)) (by omega)
  exact r.omit (F := F) m (h.positive F m).wide k ⟨i+1,e.symm⟩

theorem excess_criterion (U V : List Form) (a : ℕ → ℤ) (F : Form) (x : ℤ) (k : ℕ) :
    (∀ i < 2^U.length, F.value a (k+i) = site x V i) ↔
    F.value a k = x + scale V ∧
      ∀ i, i+1 < 2^U.length →
        ∑ j ∈ range (F.d+1), fee F a (k+i) j = 2*scale V - F.slope := by
  constructor
  · intro w
    refine ⟨by simpa [site] using w 0 (by positivity),?_⟩
    intro i hi
    rw [fee_sum,Nat.add_assoc,w _ hi,w i (by omega),site_succ]
    omega
  rintro ⟨e,t⟩ i hi
  induction i with
  | zero => simpa [site] using e
  | succ i ih =>
    have u := t i hi
    rw [fee_sum,Nat.add_assoc,ih (by omega)] at u
    rw [site_succ]
    omega

end Greedy.Spacing
