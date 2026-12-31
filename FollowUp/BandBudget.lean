module

public import FollowUp.BandCross

/-!
# Counting crossings with an upper bound on their sum

For a sum z with mz ≤ N, a block of length k starting above aN/scale
requires mka < scale. Thus only a subset of cuts can contribute to
the later stages of repair.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

def lengths : List ℕ := [2,3,4,5,6,7]

def expense (m : ℕ) (s : Band) : List ℕ → ℕ
  | [] => 0
  | k::ks => (if m*k*s.lo < scale then k-1 else 0) + expense m s ks

noncomputable def rowSums (A : Finset ℕ) (N m : ℕ) (s : Band) : List ℕ → Finset ℕ
  | [] => ∅
  | k::ks => (if m*k*s.lo < scale then across A (threshold s.hi N) k else ∅) ∪
      rowSums A N m s ks

theorem rowSums_bound (A : Finset ℕ) (N m : ℕ) (s : Band) (ks : List ℕ) :
    (rowSums A N m s ks).card ≤ expense m s ks := by
  induction ks with
  | nil => simp [rowSums,expense]
  | cons k ks ih =>
    rw [rowSums,expense]
    refine le_trans (card_union_le _ _) (Nat.add_le_add ?_ ih)
    split
    · exact across_bound _ _ _
    simp

theorem rowSums_has {A W : Finset ℕ} {N m : ℕ} {s : Band} {ks : List ℕ}
    (hw : Block A W) (hc : Crosses W (threshold s.hi N))
    (ha : m*W.card*s.lo < scale) (hk : W.card ∈ ks) :
    total W ∈ rowSums A N m s ks := by
  induction ks with
  | nil => simp at hk
  | cons k ks ih =>
    rw [rowSums,mem_union]
    rcases List.mem_cons.mp hk with rfl|ht
    · rw [ite_eq_left ha]
      exact Or.inl (across_has hw hc rfl)
    exact Or.inr (ih ht)

def budget (m : ℕ) : List Band → ℕ
  | [] => 0
  | s::T => expense m s lengths + budget m T

noncomputable def charges (A : Finset ℕ) (N m : ℕ) : List Band → Finset ℕ
  | [] => ∅
  | s::T => rowSums A N m s lengths ∪ charges A N m T

theorem charges_bound (A : Finset ℕ) (N m : ℕ) (T : List Band) :
    (charges A N m T).card ≤ budget m T := by
  induction T with
  | nil => simp [charges,budget]
  | cons s T ih =>
    rw [charges,budget]
    exact le_trans (card_union_le _ _) (Nat.add_le_add (rowSums_bound _ _ _ _ _) ih)

theorem charges_has {A W : Finset ℕ} {N m : ℕ} {s : Band} {T : List Band}
    (hs : s ∈ T) (hw : Block A W) (hc : Crosses W (threshold s.hi N))
    (ha : m*W.card*s.lo < scale) (hk : 2 ≤ W.card) (hk' : W.card ≤ 7) :
    total W ∈ charges A N m T := by
  have len : W.card ∈ lengths := by
    simp only [lengths,List.mem_cons,List.not_mem_nil]
    omega
  induction T with
  | nil => simp at hs
  | cons d T ih =>
    rw [charges,mem_union]
    rcases List.mem_cons.mp hs with rfl|ht
    · exact Or.inl (rowSums_has hw hc ha len)
    exact Or.inr (ih ht)

noncomputable def descendants (A I : Finset ℕ) (k : ℕ) : Finset ℕ :=
  I.biUnion (fun c => across A c k)

theorem descendants_bound (A I : Finset ℕ) (k : ℕ) :
    (descendants A I k).card ≤ I.card*(k-1) := by
  unfold descendants
  refine le_trans card_biUnion_le ?_
  calc
    _ ≤ ∑ _i ∈ I, (k-1) := sum_le_sum (fun c _ => across_bound A c k)
    _ = _ := by simp

noncomputable def allCharges (A : Finset ℕ) (N : ℕ) (T : List Band) : Finset ℕ :=
  charges A N 1 T ∪ descendants A (charges A N 2 T) 2 ∪ descendants A (charges A N 3 T) 3

def repairCost (T : List Band) : ℕ := budget 1 T + budget 2 T + 2*budget 3 T

theorem allCharges_bound (A : Finset ℕ) (N : ℕ) (T : List Band) :
    (allCharges A N T).card ≤ repairCost T := by
  have h₁ := charges_bound A N 1 T
  have h₂ := charges_bound A N 2 T
  have h₃ := charges_bound A N 3 T
  have d₂ := descendants_bound A (charges A N 2 T) 2
  have d₃ := descendants_bound A (charges A N 3 T) 3
  have c := card_union_le (charges A N 1 T) (descendants A (charges A N 2 T) 2)
  rw [allCharges,repairCost]
  apply le_trans (card_union_le _ _)
  omega

end Greedy.Bands
