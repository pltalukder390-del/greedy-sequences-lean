module

public import FollowUp.RateCopy

/-!
# A single shift for all multipliers

We average over u before choosing any priorities. The common choice
keeps the translations compatible with sums even when a source block
and its destination use different multipliers.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def feasible (b : Box) (A : Finset ℕ) (W N M u x : ℕ) : Finset ℕ :=
  b.F.filter fun g => translate W N M u g x ∈ A

theorem mem_feasible {b : Box} {A : Finset ℕ} {W N M u x g : ℕ} :
    g ∈ feasible b A W N M u x ↔ g ∈ b.F ∧ translate W N M u g x ∈ A := mem_filter

theorem raw_feasible (b : Box) (A : Finset ℕ) (W N M u x : ℕ) :
    b.raw (feasible b A W N M u x) =
      ∑ g ∈ b.F, if translate W N M u g x ∈ A then b.w g else 0 := by
  rw [Box.raw,inter_eq_right.mpr (show feasible b A W N M u x ⊆ b.F from filter_subset _ _),
    feasible,sum_filter]

theorem placements_sum (A : Finset ℕ) (K W N M g a : ℕ) :
    (∑ u ∈ range (W*N), ∑ x ∈ arena K M,
      if translate W N M u g x ∈ A then a else 0) = (placements A K W N M g).card*a := by
  rw [← sum_product',← sum_filter]
  simp [placements]

theorem raw_sum (b : Box) (A : Finset ℕ) (K W N M : ℕ) :
    (∑ u ∈ range (W*N), ∑ x ∈ arena K M, b.raw (feasible b A W N M u x)) =
    ∑ g ∈ b.F, (placements A K W N M g).card*b.w g := by
  simp only [raw_feasible]
  simp_rw [sum_comm (s := arena K M) (t := b.F)]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  exact placements_sum _ _ _ _ _ _ _

theorem Smooth.shift {b : Box} {K L W N M : ℕ} (s : Smooth b K L) (A : Finset ℕ)
    (pw : 0 < W) (pk : 0 < K) (bn : large K b.G W N) (bm : large K b.G W M) :
    ∃ u ∈ range (W*N), M*b.mass*(Rates.inner A K N).card ≤
      N*(∑ x ∈ arena K M, b.raw (feasible b A W N M u x)) := by
  have pn := lt_of_lt_of_le pk (bn.le s.top pw)
  have pm := lt_of_lt_of_le pk (bm.le s.top pw)
  have ne : (range (W*N)).Nonempty := ⟨0,mem_range.mpr (Nat.mul_pos pw pn)⟩
  have key : (Rates.inner A K N).card*(W*M)*b.mass ≤
      ∑ g ∈ b.F, (placements A K W N M g).card*b.w g := by
    rw [Box.mass,mul_sum]
    apply sum_le_sum
    intro g hg
    obtain ⟨pg,ug⟩ := s.bounds g hg
    exact Nat.mul_le_mul_right _ (placements_lower pw pg pk pn pm
      (bn.margin pg ug) (bm.margin pg ug))
  apply exists_le_of_sum_le (f := fun _ => M*b.mass*(Rates.inner A K N).card) ne
  rw [sum_const,card_range,← mul_sum,raw_sum]
  calc
    _ = N*((Rates.inner A K N).card*(W*M)*b.mass) := by simp; ring
    _ ≤ _ := Nat.mul_le_mul_left _ key

end Greedy.Rates
