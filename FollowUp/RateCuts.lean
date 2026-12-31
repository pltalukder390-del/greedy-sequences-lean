module

public import FollowUp.RateTransport

/-!
# Counting grid boundaries

Each change of a nondecreasing integer index consumes at least one
unit of its range. Counting changes separately for every multiplier
and length bounds the cost of partitioning a finite interval.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def changes (W M g k : ℕ) : Finset ℕ :=
  (Icc 1 M).filter fun i => index W (k*(i-1)) g < index W (k*i) g

def cuts (b : Box) (W M K : ℕ) : Finset ℕ :=
  b.F.biUnion fun g => (Icc 1 K).biUnion fun k => changes W M g k

theorem changes_increase {W M g k i j : ℕ} (hj : j ∈ changes W M g k) (lt : i < j) :
    index W (k*i) g < index W (k*j) g :=
  lt_of_le_of_lt (index_mono (Nat.mul_le_mul_left k (show i ≤ j-1 by omega))) (mem_filter.mp hj).2

theorem changes_bound (W M g k : ℕ) :
    (changes W M g k).card ≤ index W (k*M) g := by
  have bound : (changes W M g k).card ≤ (Icc 1 (index W (k*M) g)).card := by
    apply card_le_card_of_injOn (fun i => index W (k*i) g)
    · intro i hi
      have le := (mem_Icc.mp (mem_filter.mp hi).1).2
      have := (mem_filter.mp hi).2
      exact mem_Icc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) this,index_mono (Nat.mul_le_mul_left k le)⟩
    intro i hi j hj e
    rcases lt_trichotomy i j with l|r|l
    · exact False.elim ((changes_increase hj l).ne e)
    · exact r
    exact False.elim ((changes_increase hi l).ne e.symm)
  simpa [Nat.card_Icc] using bound

theorem changes_size {W M g K k : ℕ} (pg : 1 ≤ g) (hk : k ∈ Icc 1 K) :
    W*(changes W M g k).card ≤ K*M := by
  have le : W ≤ g*W := by simpa using Nat.mul_le_mul_right W pg
  calc
    _ ≤ g*W*index W (k*M) g := Nat.mul_le_mul le (changes_bound _ _ _ _)
    _ ≤ k*M := index_lower _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (mem_Icc.mp hk).2

theorem union_scaled {α : Type} {H : Finset α} {D : α → Finset ℕ} {W m : ℕ}
    (bd : ∀ i ∈ H, W*(D i).card ≤ m) : W*(H.biUnion D).card ≤ H.card*m := by
  apply le_trans (Nat.mul_le_mul_left W card_biUnion_le)
  rw [mul_sum]
  calc
    _ ≤ ∑ _i ∈ H, m := sum_le_sum bd
    _ = _ := by simp

theorem Smooth.cut_size {b : Box} {K L : ℕ} (h : Smooth b K L) (W M : ℕ) :
    W*(cuts b W M K).card ≤ b.G*K^2*M := by
  have q : b.F ⊆ Icc 1 b.G := fun g hg => mem_Icc.mpr (h.bounds g hg)
  have size : b.F.card ≤ b.G := by simpa [Nat.card_Icc] using card_le_card q
  unfold cuts
  calc
    _ ≤ b.F.card*((Icc 1 K).card*(K*M)) := by
      apply union_scaled
      intro g hg
      exact union_scaled (fun k hk => changes_size (h.bounds g hg).1 hk)
    _ ≤ b.G*((Icc 1 K).card*(K*M)) := Nat.mul_le_mul_right _ size
    _ = _ := by rw [Nat.card_Icc,Nat.add_sub_cancel];ring

theorem flat_if_uncut {b : Box} {W K M x y : ℕ} (le : x ≤ y) (lim : y ≤ M)
    (none : ∀ c ∈ cuts b W M K, x < c → y < c) : Flat b W K x y := by
  intro g hg k hk
  induction y,le using Nat.le_induction with
  | base => rfl
  | succ y hy ih =>
    have r := ih (by omega) (fun c h l => by have := none c h l; omega)
    rw [r]
    apply le_antisymm (index_mono (Nat.mul_le_mul_left k (by omega)))
    by_contra! bad
    have m : y+1 ∈ changes W M g k := by
      apply mem_filter.mpr
      rw [Nat.add_sub_cancel]
      exact ⟨mem_Icc.mpr ⟨by omega,lim⟩,bad⟩
    have u := none (y+1) (mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr ⟨k,hk,m⟩⟩) (by omega)
    omega

end Greedy.Rates
