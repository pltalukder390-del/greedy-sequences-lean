module

public import Conjectures.Spectral.Machine

/-!
# Exact spectrum of the transition sum

The operator averages nothing: each digit contributes one copy of its
child value. The proof works over any characteristic-zero field.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Spectral

open Mark
variable {t : ℕ} {K : Type} [Field K]

def act (t : ℕ) (v : Mark → K) (m : Mark) : K :=
  ∑ r ∈ range (radix t), v (step t m r)

def Eigen (t : ℕ) (z : K) : Prop :=
  ∃ v : Mark → K, v ≠ 0 ∧ ∀ m, act t v m = z * v m

/-- Rows are indexed by both, before, miss in that order. -/
theorem rows (ht : 2 ≤ t) (v : Mark → K) :
    act t v both = ((radix t:K)-2)*v both + v before + v miss ∧
    act t v before = ((radix t:K)-1)*v both + v before ∧
    act t v miss = ((radix t:K)-1)*v both + v miss := by
  have hb := base_lb ht
  have h0 : 0 ∈ range (radix t) := mem_range.mpr (by omega)
  have h1 : radix t - 1 ∈ range (radix t) := mem_range.mpr (by omega)
  have hu : t-1 ∈ range (radix t) := mem_range.mpr (by unfold radix; omega)
  have hv : t ∈ range (radix t) := mem_range.mpr (by unfold radix; omega)
  have a (r : ℕ) : v (step t both r) = v both +
      (if r = t-1 then v before-v both else 0) + (if r = t then v miss-v both else 0) := by
    unfold step
    split_ifs <;> first | omega | ring
  have b (r : ℕ) : v (step t before r) = v both +
      (if r = radix t-1 then v before-v both else 0) := by
    unfold step
    split_ifs <;> first | omega | ring
  have c (r : ℕ) : v (step t miss r) = v both +
      (if r = 0 then v miss-v both else 0) := by
    unfold step
    split_ifs <;> ring
  simp only [act,a,b,c,sum_add_distrib,sum_ite_eq',h0,h1,hu,hv,↓reduceIte,
    sum_const,card_range,nsmul_eq_mul]
  exact ⟨by ring,by ring,by ring⟩

theorem spectrum [CharZero K] (ht : 2 ≤ t) (z : K) :
    Eigen t z ↔ z = (radix t:K) ∨ z = 1 ∨ z = -1 := by
  constructor
  · rintro ⟨v,hv,eq⟩
    obtain ⟨p,q,r⟩ := rows ht v
    rw [eq] at p q r
    by_cases he : z = 1
    · exact Or.inr (Or.inl he)
    have same : v before = v miss := by
      have hh : (z-1)*(v before-v miss) = 0 := by
        rw [show (z-1)*(v before-v miss) = z*v before - z*v miss - (v before-v miss) by ring,
          q,r]
        ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr he))
    rw [← same] at p
    have va : v both ≠ 0 := by
      intro h0
      have hb : v before = 0 := by
        rw [h0,mul_zero,zero_add] at q
        have hz : (z-1)*v before = 0 := by rw [sub_mul,one_mul,q,sub_self]
        exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr he)
      apply hv
      funext m
      cases m <;> simp [h0,hb,← same]
    have zero : (z-(radix t:K))*(z+1)*v both = 0 := by
      calc
        _ = (z-1)*(z*v both-(((radix t:K)-2)*v both+v before+v before)) +
             2*(z*v before-(((radix t:K)-1)*v both+v before)) := by ring
        _ = 0 := by rw [p,q]; ring
    rcases mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right va) with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))
  rintro (rfl|rfl|rfl)
  · let v : Mark → K := fun _ => 1
    obtain ⟨a,b,c⟩ := rows ht v
    refine ⟨v,fun hn => one_ne_zero (congrFun hn both),?_⟩
    rintro (_|_|_) <;> simp only [a,b,c,v] <;> ring
  · let v : Mark → K := fun m => match m with
      | both => 0
      | before => 1
      | miss => -1
    obtain ⟨a,b,c⟩ := rows ht v
    refine ⟨v,fun hn => one_ne_zero (congrFun hn before),?_⟩
    rintro (_|_|_) <;> simp only [a,b,c,v] <;> ring
  · let v : Mark → K := fun m => match m with
      | both => 2
      | before | miss => 1-(radix t:K)
    obtain ⟨a,b,c⟩ := rows ht v
    refine ⟨v,fun hn => (by norm_num : (2:K) ≠ 0) (congrFun hn both),?_⟩
    rintro (_|_|_) <;> simp only [a,b,c,v] <;> ring

end Greedy.Spectral
