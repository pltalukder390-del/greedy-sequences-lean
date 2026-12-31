module

public import FollowUp.BilateralSlice

/-!
# Enlarging a finite central interval

New windows ending at the new right endpoint have only positive
inputs, hence their outputs are still farther to the right.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral.Slice

variable {d e j l r m : ℕ} {b : ℤ → ℤ}

theorem grow (s : Slice d e j l r b) (le : j ≤ e) (pos : 0 < r) (fd : d ≤ r) (ge : e ≤ r) :
    ∃ c, Slice d e j l (r+1) c ∧ ∀ i : ℤ, -↑l ≤ i → i < r → c i=b i := by
  obtain ⟨y,gt,free,fill⟩ := s.next le pos
  let c := fun i : ℤ => if i=r then y else b i
  have old (i : ℤ) (h : i < r) : c i=b i := ite_eq_right h.ne
  have new : c r=y := ite_eq_left rfl
  have inc (i k : ℤ) (lo : -↑l ≤ i) (lt : i < k) (hi : k < ↑(r+1:ℕ)) : c i < c k := by
    rw [old i (by omega)]
    rcases (show k ≤ (r:ℤ) by omega).eq_or_lt with rfl|t
    · rw [new]; exact (s.at_most _ lo (by omega)).trans_lt gt
    rw [old _ t]
    exact s.inc i k lo lt t
  have right : 0 < c 0 := by rw [old _ (by omega)]; exact s.right
  have positive (k : ℤ) (lo : 0 ≤ k) (hi : k ≤ r) : 0 < c k := by
    rcases lo.eq_or_lt with u|u
    · rwa [← u]
    exact right.trans (inc _ _ (by omega) u (by omega))
  refine ⟨c,⟨inc,by rw [old _ (by omega)]; exact s.left,right,?_,?_⟩,fun _ _ t => old _ t⟩
  · intro i lo hi
    have bound : c i ≤ y := by
      rcases (show i ≤ (r:ℤ) by omega).eq_or_lt with rfl|t
      · exact new.le
      rw [old _ t]
      exact ((s.at_most _ lo t).trans_lt gt).le
    have impossible : ¬ Hit d e j l r c (c i) := by
      intro v
      have u := v.later le le_rfl le_rfl (fun k _ h => old k h)
      rcases (show i ≤ (r:ℤ) by omega).eq_or_lt with rfl|t
      · exact free (new ▸ u)
      exact s.avoid i lo t ((old i t) ▸ u)
    rintro (⟨k,low,last,eq⟩|⟨k,low,last,eq⟩)
    · rcases (show k+d ≤ (r:ℤ) by omega).eq_or_lt with h|h
      · have := positive k (by omega) (by omega)
        rw [leftSum,h,new] at eq
        omega
      exact impossible (Or.inl ⟨k,low,h,eq⟩)
    rcases (show k+e ≤ (r:ℤ) by omega).eq_or_lt with h|h
    · have := positive k (by omega) (by omega)
      have := positive (k+j) (by omega) (by omega)
      rw [rightSum,h,new] at eq
      omega
    exact impossible (Or.inr ⟨k,low,h,eq⟩)
  intro i lo hi x lb ub
  have v : Hit d e j l r b x := by
    rw [old i (by omega)] at lb
    rcases (show i+1 ≤ (r:ℤ) by omega).eq_or_lt with h|h
    · rw [h,new] at ub
      rw [show i=(r:ℤ)-1 by omega] at lb
      exact fill _ lb ub
    rw [old _ h] at ub
    exact s.cover _ lo h x lb ub
  exact v.later le le_rfl (by omega) (fun k _ t => (old k t).symm)

theorem enlarge (s : Slice d e j m m b) (le : j ≤ e) (pos : 0 < m) (fd : d ≤ m) (ge : e ≤ m) :
    ∃ c, Slice d e j (m+1) (m+1) c ∧ ∀ i : ℤ, -↑m ≤ i → i < m → c i=b i := by
  obtain ⟨u,hu,eq⟩ := s.grow le pos fd ge
  obtain ⟨v,hv,eq'⟩ := (hu.reverse le).grow (Nat.sub_le ..) pos fd ge
  have q := hv.reverse (Nat.sub_le ..)
  rw [Nat.sub_sub_self le] at q
  refine ⟨reflect v,q,?_⟩
  intro i lo hi
  rw [reflect,eq' _ (by omega) (by omega),reflect,sub_sub_cancel,neg_neg,eq _ lo hi]

end Greedy.Bilateral.Slice
