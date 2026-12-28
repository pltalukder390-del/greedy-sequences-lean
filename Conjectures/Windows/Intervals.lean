module

public import Conjectures.Windows.Blocks

/-!
# Passing from aligned blocks to arbitrary intervals

At most 2N+1 block origins can lie in the exceptional region and at most
two blocks can be cut by the endpoints. All bounds use exact integers.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Strip
open Finset

variable {N B : ℕ} {a w : ℤ} {f : ℤ → ℤ}

private theorem exceptional (N : ℕ) (q : ℤ) (t : ℕ) :
    (∑ i ∈ range t, if |q+(i:ℤ)| < N then (1:ℤ) else 0) ≤ 2*N+1 := by
  rw [sum_boole]
  have bound : ((range t).filter fun i : ℕ => |q+(i:ℤ)| < N).card ≤
      (Icc (-(N:ℤ)) (N:ℤ)).card := by
    apply card_le_card_of_injOn (fun i : ℕ => q+(i:ℤ))
    · intro i hi
      exact mem_Icc.mpr (abs_le.mp (le_of_lt (mem_filter.mp hi).2))
    · intro i _ j _ he
      change q+(i:ℤ) = q+(j:ℤ) at he
      omega
  rw [Int.card_Icc] at bound
  omega

private theorem grouped (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ha : 0 ≤ a) (hw : 0 ≤ w) (hab : a+w ≤ B)
    (blocks : ∀ q : ℤ, (N:ℤ) ≤ |q| → a ≤ tally f (B*q) B ∧ tally f (B*q) B ≤ a+w)
    (q : ℤ) (t : ℕ) :
    |tally f (B*q) (B*t)-t*a| ≤ t*w + (2*N+1:ℤ)*B := by
  have localBound (i : ℕ) :
      |tally f (B*(q+i)) B - a| ≤ w + (if |q+(i:ℤ)| < N then (1:ℤ) else 0)*B := by
    split
    · have := tally_bounds hf (B*(q+i)) B
      rw [one_mul]
      exact abs_le.mpr (by omega)
    · rename_i hi
      have := blocks _ (le_of_not_gt hi)
      rw [zero_mul]
      exact abs_le.mpr (by omega)
  have diff : tally f (B*q) (B*t)-t*a =
      ∑ i ∈ range t, (tally f (B*(q+i)) B - a) := by
    rw [partition_tally,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [diff]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => localBound i)).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (exceptional N q t) (by omega)) _

private theorem cover_interval (hp : 0 < B) (x : ℤ) (n : ℕ) :
    ∃ (q : ℤ) (t j k : ℕ), x = B*q+j ∧ j < B ∧ k < B ∧ B*t = j+n+k := by
  let j := (x%B).toNat
  have jp : 0 ≤ x%B := Int.emod_nonneg _ (by omega)
  have jl : j < B := by have := Int.emod_lt_of_pos x (show (0:ℤ) < B by omega); unfold j; omega
  let t := (j+n+B-1)/B
  have m := Nat.div_add_mod (j+n+B-1) B
  have h := Nat.mod_lt (j+n+B-1) hp
  have lo : j+n ≤ B*t := by unfold t; omega
  have hi : B*t < j+n+B := by unfold t; omega
  refine ⟨x/B,t,j,B*t-(j+n),?_,jl,by omega,by omega⟩
  change x = (B:ℤ)*(x/B)+↑(x%B).toNat
  rw [Int.toNat_of_nonneg jp,add_comm,Int.emod_add_mul_ediv]

/-- A common approximation a/B for all long intervals. -/
theorem interval_bound (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hp : 0 < B) (ha : 0 ≤ a) (hw : 0 ≤ w) (hab : a+w ≤ B)
    (blocks : ∀ q : ℤ, (N:ℤ) ≤ |q| → a ≤ tally f (B*q) B ∧ tally f (B*q) B ≤ a+w)
    (x : ℤ) (n : ℕ) :
    |B*tally f x n - a*n| ≤ w*n + (2*N+7:ℤ)*B^2 := by
  obtain ⟨q,t,j,k,hx,hj,hk,eq⟩ := cover_interval hp x n
  have eq' : (B:ℤ)*t = j+n+k := by exact_mod_cast eq
  have g := abs_le.mp (grouped hf ha hw hab blocks q t)
  rw [eq,tally_add,tally_add,← hx] at g
  have h1 := tally_bounds hf (B*q) j
  have h2 := tally_bounds hf (B*q+↑(j+n:ℕ)) k
  have bound : |tally f x n - t*a| ≤ t*w + (2*N+3:ℤ)*B := by
    rw [add_mul,show (3:ℤ) = 1+2 by rfl,add_mul]
    have hl : (j:ℤ) < B := by exact_mod_cast hj
    have hr : (k:ℤ) < B := by exact_mod_cast hk
    apply abs_le.mpr
    constructor <;> linarith
  have large := mul_le_mul_of_nonneg_left (show (j:ℤ)+k ≤ 2*B by omega)
    (show (0:ℤ) ≤ B by omega)
  have shift : 0 ≤ (j:ℤ)+k := by omega
  have ca := mul_le_mul_of_nonneg_left (show a ≤ (B:ℤ) by omega) shift
  have cb := mul_le_mul_of_nonneg_left (show w ≤ (B:ℤ) by omega) shift
  have small := mul_nonneg shift ha
  have both := abs_le.mp bound
  have p := mul_le_mul_of_nonneg_left both.1 (Int.natCast_nonneg B)
  have r := mul_le_mul_of_nonneg_left both.2 (Int.natCast_nonneg B)
  have e₁ := congrArg (fun z : ℤ => z*a) eq'
  have e₂ := congrArg (fun z : ℤ => z*w) eq'
  apply abs_le.mpr
  constructor <;> linarith only [large,ca,cb,small,p,r,e₁,e₂]

end Greedy.Strip
