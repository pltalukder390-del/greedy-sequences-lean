module

public import FollowUp.BitMachine
public import Mathlib.Data.Nat.ModEq

/-!
# Quantifying the effect of a synchronizing word

The number of nonconstant suffix maps among strings of length d*j
is at most (2^d−1)^j if one word of length d is synchronizing.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Binary

theorem split_blocks (f : ℕ → ℤ) (a b : ℕ) :
    (∑ i ∈ range (a*b), f i) =
      ∑ u ∈ range b, ∑ v ∈ range a, f (a*u+v) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [mul_add,mul_one,sum_range_add,ih,sum_range_succ]

theorem affine_sum (f : ℕ → ℤ) {m d : ℕ} (pos : 0 < m) (co : m.Coprime d) (b : ℕ) :
    (∑ i ∈ range m, f ((d*i+b)%m)) = ∑ i ∈ range m, f i := by
  let g (i : Fin m) : Fin m := ⟨(d*i.val+b)%m,Nat.mod_lt _ pos⟩
  have inj : Function.Injective g := by
    intro i j equal
    have eq : d*i.val+b ≡ d*j.val+b [MOD m] := congrArg Fin.val equal
    have rem : i.val ≡ j.val [MOD m] :=
      Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_right_cancel (Nat.ModEq.refl b) eq)
    exact Fin.ext (rem.eq_of_lt_of_lt i.isLt j.isLt)
  refine sum_bij (fun i _ => (d*i+b)%m) (fun _ _ => mem_range.mpr (Nat.mod_lt _ pos))
    ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj e
    exact congrArg Fin.val (inj (a₁ := ⟨i,mem_range.mp hi⟩) (a₂ := ⟨j,mem_range.mp hj⟩)
      (Fin.ext e))
  intro j hj
  obtain ⟨i,e⟩ := Finite.surjective_of_injective inj ⟨j,mem_range.mp hj⟩
  exact ⟨i.val,mem_range.mpr i.isLt,congrArg Fin.val e⟩

namespace Machine
variable {Q : Type} (M : Machine Q)

theorem join (k l t r : ℕ) (hr : r < 2^k) (i : Q) :
    M.suffix (k+l) (2^k*t+r) i = M.suffix k r (M.suffix l t i) := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero] at hr
    rw [Nat.zero_add,pow_zero,one_mul,show r=0 by omega,Nat.add_zero,suffix]
  | succ k ih =>
    rw [pow_succ] at hr
    rw [Nat.succ_add,suffix,suffix,pow_succ',mul_assoc]
    rw [show (2*(2^k*t)+r)%2=r%2 by omega,
      show (2*(2^k*t)+r)/2=2^k*t+r/2 by omega,ih (r/2) (by omega)]

def Reset (d : ℕ) := ∃ t, t < 2^d ∧ ∃ q, ∀ i, M.suffix d t i = q

noncomputable def mixed (k r : ℕ) : ℤ := by
  classical
  exact if ∀ i, M.suffix k r i = M.suffix k r M.root then 0 else 1

noncomputable def exceptional (k : ℕ) : ℤ := ∑ r ∈ range (2^k), M.mixed k r

theorem nonneg (k r : ℕ) : 0 ≤ M.mixed k r := by unfold mixed; split <;> omega

theorem exceptional_bounds (k : ℕ) :
    0 ≤ M.exceptional k ∧ M.exceptional k ≤ (2:ℤ)^k := by
  refine ⟨sum_nonneg (fun _ _ => M.nonneg _ _),?_⟩
  calc
    M.exceptional k ≤ ∑ _ ∈ range (2^k), (1:ℤ) :=
      sum_le_sum (fun _ _ => by unfold mixed; split <;> omega)
    _ = _ := by simp

theorem shrink (k d t r : ℕ) (hr : r < 2^k) :
    M.mixed (k+d) (2^k*t+r) ≤ M.mixed k r := by
  classical
  by_cases c : ∀ i, M.suffix k r i = M.suffix k r M.root
  · have both : ∀ i, M.suffix (k+d) (2^k*t+r) i = M.suffix (k+d) (2^k*t+r) M.root := by
      intro i
      rw [M.join k d t r hr,M.join k d t r hr]
      exact (c _).trans (c _).symm
    unfold mixed
    rw [ite_eq_left c,ite_eq_left both]
  unfold mixed
  rw [ite_eq_right c]; split <;> omega

theorem reduction {d : ℕ} (z : M.Reset d) (k : ℕ) :
    M.exceptional (k+d) ≤ ((2:ℤ)^d-1)*M.exceptional k := by
  classical
  obtain ⟨t,lt,q,e⟩ := z
  unfold exceptional
  rw [pow_add,split_blocks]
  let B := M.exceptional k
  calc
    _ ≤ ∑ s ∈ range (2^d), (B - if t=s then B else 0) := by
      refine sum_le_sum ?_
      intro s _
      by_cases v : t=s
      · subst s
        rw [ite_eq_left rfl,sub_self]
        apply le_of_eq
        apply sum_eq_zero
        intro r hr
        unfold mixed
        apply ite_eq_left
        intro i
        rw [M.join k d t r (mem_range.mp hr),M.join k d t r (mem_range.mp hr),e,e]
      rw [ite_eq_right v,sub_zero]
      exact sum_le_sum (fun r hr => M.shrink k d s r (mem_range.mp hr))
    _ = _ := by
      rw [sum_sub_distrib,sum_const,sum_ite_eq_of_mem _ t (fun _ => B) (mem_range.mpr lt),
        card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,sub_mul,one_mul]
      rfl

theorem exponential {d : ℕ} (z : M.Reset d) (t : ℕ) :
    M.exceptional (d*t) ≤ ((2:ℤ)^d-1)^t := by
  induction t with
  | zero => simpa using (M.exceptional_bounds 0).2
  | succ t ih =>
    rw [mul_add,mul_one,pow_succ']
    exact (M.reduction z _).trans (mul_le_mul_of_nonneg_left ih
      (sub_nonneg.mpr (one_le_pow₀ (by decide))))

theorem scaled {d : ℕ} (z : M.Reset d) (t : ℕ) :
    (t:ℤ)*M.exceptional (d*t) ≤ (2:ℤ)^d * 2^(d*t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have c := M.reduction z (d*t)
    have e := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (one_le_pow₀
      (n := d) (show (1:ℤ) ≤ 2 by decide)))
    have g := mul_le_mul_of_nonneg_left c (show (0:ℤ) ≤ t by omega)
    have f := ((M.exceptional_bounds (d*t+d)).2)
    rw [pow_add] at f
    rw [Nat.cast_succ,mul_add,mul_one,pow_add]
    linarith

theorem sparse {d : ℕ} (z : M.Reset d) (K : ℕ) :
    ∃ k : ℕ, (K:ℤ)*M.exceptional k ≤ (2:ℤ)^k := by
  refine ⟨d*(2^d*K),?_⟩
  have g := M.scaled z (2^d*K)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] at g
  exact le_of_mul_le_mul_left g (by positivity)

end Machine
end Greedy.Binary
