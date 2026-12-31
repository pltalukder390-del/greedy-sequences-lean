module

public import FollowUp.DefectBuild

/-!
# Extremal inputs at every size, including the three short constructions
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

variable {n : ℕ}

theorem attained_large (h : 6 ≤ n) : Attained n := by
  refine ⟨target n,target_inc h,base n-n-3,?_⟩
  intro z l r
  rcases lt_or_ge z (base n-((n:ℤ)+1)) with b|b
  · apply family_mark.mpr
    left
    obtain ⟨u,v⟩ := two_left h
    rcases (show z=base n-n-3 ∨ z=base n-n-2 by omega) with e|e
    · exact e.symm ▸ u
    exact e.symm ▸ v
  rcases lt_or_ge z (base n) with t|t
  · exact center_block n z b t
  apply family_mark.mpr
  obtain ⟨u,v⟩ := two_right h
  rcases (show z=base n ∨ z=base n+1 ∨ z=base n+2 by omega) with e|e|e
  · exact Or.inl (e.symm ▸ u)
  · exact Or.inl (e.symm ▸ v)
  exact Or.inr (Or.inl (e.symm ▸ tail_special n))

def sampleInput (A : List ℤ) (i : ℕ) : ℤ :=
  if h : i < A.length then A[i] else (i:ℤ)+1000

theorem finite_attain (n : ℕ) (A : List ℤ) (x : ℤ)
    (h : ∀ i < A.length, sampleInput A i < sampleInput A (i+1))
    (w : ∀ i < n+6, ∃ F ∈ family n, ∃ j < A.length, F.value (sampleInput A) j = x+i) :
    Attained n := by
  have inc : StrictMono (sampleInput A) := by
    apply strictMono_nat_of_lt_succ
    intro i
    by_cases g : i < A.length
    · exact h i g
    simp only [sampleInput,dite_eq_right g,dite_eq_right (show ¬i+1<A.length by omega)]
    omega
  refine ⟨_,inc,x,?_⟩
  intro t l r
  obtain ⟨F,f,j,_,v⟩ := w (t-x).toNat (by omega)
  exact ⟨F,f,j,v.trans (by omega)⟩

theorem attained_three : Attained 3 :=
  finite_attain 3 [26,27,28,29,130,132,135,137] 399 (by decide +kernel) (by decide +kernel)

theorem attained_four : Attained 4 :=
  finite_attain 4 [30,31,32,33,182,183,185,188] 551 (by decide +kernel) (by decide +kernel)

theorem attained_five : Attained 5 :=
  finite_attain 5 [45,46,47,48,317,319,320,322,323] 957 (by decide +kernel) (by decide +kernel)

theorem attained_all (n : ℕ) : Attained n := by
  rcases (show n ≤ 2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ 6 ≤ n by omega) with l|e|e|e|h
  · exact attained_small l
  · exact e.symm ▸ attained_three
  · exact e.symm ▸ attained_four
  · exact e.symm ▸ attained_five
  exact attained_large h

theorem exact_uniform (n : ℕ) :
    IsLeast {N : ℤ | Uniform (family n) N} ((n:ℤ)+7) := by
  refine ⟨exact_width_upper n,?_⟩
  intro N u
  obtain ⟨a,inc,x,w⟩ := attained_all n
  have := u a inc _ _ w
  omega

end Greedy.Defect
