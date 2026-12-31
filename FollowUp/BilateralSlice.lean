module

public import FollowUp.BilateralUnique

/-!
# Finite intervals with internal avoidance and coverage

Use the half-open index interval [-l,r). Only windows entirely inside
the interval may contribute to a hit. Neither a period nor any information
about the sequence outside the interval is assumed.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral

def Hit (d e j l r : ℕ) (b : ℤ → ℤ) (x : ℤ) : Prop :=
  (∃ k : ℤ, -↑l ≤ k ∧ k+d < r ∧ leftSum d b k = x) ∨
  (∃ k : ℤ, -↑l ≤ k ∧ k+e < r ∧ rightSum e j b k = x)

structure Slice (d e j l r : ℕ) (b : ℤ → ℤ) : Prop where
  inc : ∀ i k : ℤ, -↑l ≤ i → i < k → k < r → b i < b k
  left : b (-1) < 0
  right : 0 < b 0
  avoid : ∀ i : ℤ, -↑l ≤ i → i < r → ¬ Hit d e j l r b (b i)
  cover : ∀ i : ℤ, -↑l ≤ i → i+1 < r → ∀ x, b i < x → x < b (i+1) → Hit d e j l r b x

variable {d e j l r v w : ℕ} {b c : ℤ → ℤ} {x : ℤ}

theorem Hit.reflect_iff (le : j ≤ e) :
    Hit d e (e-j) r l (reflect b) x ↔ Hit d e j l r b (-x) := by
  constructor
  · rintro (⟨k,lo,hi,h⟩|⟨k,lo,hi,h⟩)
    · rw [reflF] at h
      exact Or.inl ⟨-1-k-d,by omega,by omega,by omega⟩
    rw [reflG le] at h
    exact Or.inr ⟨-1-k-e,by omega,by omega,by omega⟩
  rintro (⟨k,lo,hi,h⟩|⟨k,lo,hi,h⟩)
  · refine Or.inl ⟨-1-k-d,by omega,by omega,?_⟩
    rw [reflF,show -1-(-1-k-d)-d=k by omega,h,neg_neg]
  refine Or.inr ⟨-1-k-e,by omega,by omega,?_⟩
  rw [reflG le,show -1-(-1-k-e)-e=k by omega,h,neg_neg]

theorem Hit.later (u : Hit d e j l r b x) (le : j ≤ e) (lv : l ≤ v) (rw' : r ≤ w)
    (same : ∀ i : ℤ, -↑l ≤ i → i < r → b i = c i) : Hit d e j v w c x := by
  rcases u with ⟨k,lo,hi,h⟩|⟨k,lo,hi,h⟩
  · refine Or.inl ⟨k,by omega,by omega,?_⟩
    rw [leftSum,← same k lo (by omega),← same _ (by omega) hi]
    exact h
  refine Or.inr ⟨k,by omega,by omega,?_⟩
  rw [rightSum,← same k lo (by omega),← same (k+j) (by omega) (by omega),
    ← same _ (by omega) hi]
  exact h

namespace Slice

variable (s : Slice d e j l r b)
include s

theorem reverse (le : j ≤ e) : Slice d e (e-j) r l (reflect b) := by
  refine ⟨?_,by simpa [reflect] using s.right,by simpa [reflect] using s.left,?_,?_⟩
  · intro i k lo lt hi
    exact neg_lt_neg (s.inc _ _ (by omega) (by omega) (by omega))
  · intro i lo hi
    rw [Hit.reflect_iff le,reflect,neg_neg]
    exact s.avoid _ (by omega) (by omega)
  intro i lo hi x a z
  rw [Hit.reflect_iff le]
  unfold reflect at a z
  exact s.cover (-1-(i+1)) (by omega) (by omega) (-x) (by omega)
    (by rw [show -1-(i+1)+1= -1-i by omega]; omega)

theorem at_most (i : ℤ) (lo : -↑l ≤ i) (hi : i < r) : b i ≤ b (r-1) := by
  rcases (show i ≤ (r:ℤ)-1 by omega).eq_or_lt with u|u
  · rw [u]
  exact (s.inc _ _ lo u (by omega)).le

theorem next (le : j ≤ e) (pos : 0 < r) :
    ∃ y, b (r-1) < y ∧ ¬ Hit d e j l r b y ∧
      ∀ x, b (r-1) < x → x < y → Hit d e j l r b x := by
  classical
  let z := b ((r:ℤ)-1)
  have pz : 0 < z := s.right.trans_le (s.at_most 0 (by omega) (by omega))
  let good : ℕ → Prop := fun n => 0 < n ∧ ¬ Hit d e j l r b (z+n)
  have ex : ∃ n, good n := by
    refine ⟨(2*z+1).toNat,by omega,?_⟩
    rintro (⟨k,lo,hi,h⟩|⟨k,lo,hi,h⟩)
    · have : b k ≤ z := s.at_most _ lo (by omega)
      have : b (k+d) ≤ z := s.at_most _ (by omega) hi
      unfold leftSum at h
      omega
    have : b k ≤ z := s.at_most _ lo (by omega)
    have : b (k+j) ≤ z := s.at_most _ (by omega) (by omega)
    have : b (k+e) ≤ z := s.at_most _ (by omega) hi
    unfold rightSum at h
    omega
  have h : good (Nat.find ex) := Nat.find_spec ex
  refine ⟨z+Nat.find ex,show z < z+Nat.find ex by have := h.1; omega,h.2,?_⟩
  intro x hx ht
  change z < x at hx
  by_contra bad
  have u : good (x-z).toNat := by
    refine ⟨by omega,?_⟩
    rwa [show z+((x-z).toNat:ℤ)=x by omega]
  have := Nat.find_min' ex u
  omega

end Slice
end Greedy.Bilateral
