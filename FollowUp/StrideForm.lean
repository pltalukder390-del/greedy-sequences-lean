module

public import FollowUp.OrderBound

/-!
# A single prefix sum above one, viewed at a fixed lag
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

def coef (Q : Form) (j : ℕ) : ℤ :=
  if j<Q.d then pref Q (Q.d-1-j) else 0

structure Focus (Q : Form) (s N : ℕ) : Prop where
  pos : 0<s
  short : s<Q.d
  gain : 0<N
  main : coef Q s = (N:ℤ)+1
  rest : ∀ j, 0<j → j≠s → coef Q j≤1

def fee (Q : Form) (s j : ℕ) := 1-coef Q (s*(j+2))

variable {Q : Form} {s N i k l T : ℕ} {a : ℕ → ℤ}

theorem Focus.fee_nonneg (f : Focus Q s N) (j : ℕ) : 0≤fee Q s j := by
  have h : s<s*(j+2) := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1<j+2 by omega) f.pos
  exact sub_nonneg.mpr (f.rest _ (f.pos.trans h) h.ne')

theorem cost_nonneg (f : Focus Q s N) (inc : StrictMono a) {b : ℕ} (hb : b<i) :
    0≤(1-coef Q (i-b)+(if b=i-s then (N:ℤ) else 0))*diff a b := by
  apply mul_nonneg _ (sub_nonneg.mpr (inc.monotone (show b≤b+1 by omega)))
  by_cases e : i-b=s
  · rw [e,f.main,ite_eq_left (show b=i-s by omega)]
    omega
  have h := f.rest _ (show 0<i-b by omega) e
  split <;> omega

theorem padded (Q : Form) (a : ℕ → ℤ) (wide : 0<Q.d)
    (left : l≤k) (eq : k+Q.d=i+1) :
    loadSum Q a k (Q.d-1)=∑ b ∈ Ico l i, coef Q (i-b)*diff a b := by
  calc
    _ = ∑ b ∈ Ico k i, coef Q (i-b)*diff a b := by
      rw [sum_Ico_eq_sum_range,show i-k=Q.d-1 by omega,loadSum]
      refine sum_congr rfl ?_
      intro j hj
      have h := mem_range.mp hj
      rw [coef,ite_eq_left (show i-(k+j)<Q.d by omega),
        show Q.d-1-(i-(k+j))=j by omega]
    _ = _ := by
      apply sum_subset
      · intro b hb
        rw [mem_Ico] at *
        omega
      intro b hb out
      rw [mem_Ico] at hb out
      rw [coef,ite_eq_right (show ¬i-b<Q.d by omega),zero_mul]

def residual (Q : Form) (a : ℕ → ℤ) (s N i b : ℕ) : ℤ :=
  (1-coef Q (i-b)+(if b=i-s then (N:ℤ) else 0))*diff a b

theorem total (f : Focus Q s N) (a : ℕ → ℤ) (left : l≤k)
    (eq : k+Q.d=i+1) :
    ∑ b ∈ Ico l i, residual Q a s N i b =
       (a i-a l)-loadSum Q a k (Q.d-1)+N*diff a (i-s) := by
  have hs := f.pos
  have hd := f.short
  rw [padded _ _ (by omega) left eq]
  have v : ∑ b ∈ Ico l i, diff a b = a i-a l := sum_Ico_sub _ (by omega)
  have j : i-s ∈ Ico l i := mem_Ico.mpr ⟨by omega,by omega⟩
  simp only [residual,add_mul,sub_mul,one_mul,ite_mul,zero_mul,
    sum_add_distrib,sum_sub_distrib,v,sum_ite_eq',ite_eq_left j]

end Greedy.Mixed.Stride
