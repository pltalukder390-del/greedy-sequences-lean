module

public import FollowUp.SuccessiveHoles

/-!
# The count and sum of the selected middle terms

The interval (b(k), b(k+r)] is the disjoint union of the two holes
and the r inputs to the short window at index k+1.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Successive
open Finset

variable {r : ℕ} {b : ℤ → ℤ} {k x y z l t : ℤ}

theorem interval_sum (h : l ≤ t) :
    2 * (∑ i ∈ Ioc l t, i) = (t-l)*(l+t+1) := by
  have rev : ∑ i ∈ Ioc l t, (l+t+1-i) = ∑ i ∈ Ioc l t, i := by
    apply sum_bij' (fun i _ => l+t+1-i) (fun i _ => l+t+1-i)
    · intro i hi; rw [mem_Ioc] at *; omega
    · intro i hi; rw [mem_Ioc] at *; omega
    · intro i _; omega
    · intro i _; omega
    · intro _ _; rfl
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Int.card_Ioc_of_le _ _ h] at rev
  omega

def inner (b : ℤ → ℤ) (k : ℤ) (i : ℕ) := b (k+1+i)
def middle (r : ℕ) (b : ℤ → ℤ) (k : ℤ) := (range r).image (inner b k)

theorem inner_inj (inc : StrictMono b) (k : ℤ) : Function.Injective (inner b k) := by
  intro i j eq
  have h := inc.injective eq
  omega

theorem middle_iff (inc : StrictMono b) : z ∈ middle r b k ↔
    b k < z ∧ z ≤ b (k+r) ∧ Selected b z := by
  constructor
  · intro h
    obtain ⟨i,v,rfl⟩ := mem_image.mp h
    have := mem_range.mp v
    exact ⟨inc (by omega),inc.monotone (by omega),k+1+i,rfl⟩
  rintro ⟨l,h,i,rfl⟩
  have := inc.lt_iff_lt.mp l
  have := inc.le_iff_le.mp h
  refine mem_image.mpr ⟨(i-k-1).toNat,mem_range.mpr (by omega),?_⟩
  rw [inner,show k+1+((i-k-1).toNat:ℤ)=i by omega]

namespace Two
variable (p : Two r b k x y)
include p

theorem partition : Ioc (b k) (b (k+r))=insert x (insert y (middle r b k)) := by
  ext z
  rw [mem_Ioc,mem_insert,mem_insert,middle_iff p.inc]
  constructor
  · rintro ⟨lo,hi⟩
    by_cases v : Selected b z
    · exact Or.inr (Or.inr ⟨lo,hi,v⟩)
    rcases p.cover z lo hi v with h|h
    · exact Or.inl h
    exact Or.inr (Or.inl h)
  rintro (rfl|rfl|⟨lo,hi,_⟩)
  · exact ⟨p.one.1,p.one.2.1⟩
  · exact ⟨p.two.1,p.two.2.1⟩
  exact ⟨lo,hi⟩

theorem misses : x ∉ insert y (middle r b k) ∧ y ∉ middle r b k := by
  simp only [mem_insert,middle_iff p.inc]
  exact ⟨fun h => p.one.2.2 (h.resolve_left p.diff).2.2,fun h => p.two.2.2 h.2.2⟩

theorem size : b (k+r)-b k = r+2 := by
  have v := Int.card_Ioc_of_le _ _ (p.one.1.trans_le p.one.2.1).le
  rw [p.partition,card_insert_of_notMem p.misses.1,card_insert_of_notMem p.misses.2,
    middle,card_image_of_injective _ (inner_inj p.inc _),card_range] at v
  omega

theorem balance : 2*(x+y+win r b (k+1)) = (b (k+r)-b k)*(b k+b (k+r)+1) := by
  have v := interval_sum (p.one.1.trans_le p.one.2.1).le
  rw [p.partition,sum_insert p.misses.1,sum_insert p.misses.2,middle,
      sum_image (inner_inj p.inc k).injOn,← add_assoc] at v
  exact v

end Two
end Greedy.Successive
