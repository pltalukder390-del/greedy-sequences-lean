module

public import FollowUp.Stationary

/-!
# Uniform bounds on progressions of odd step

One full block of length 2^k visits each k-bit suffix exactly once,
regardless of the starting point or the size of the odd step.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Binary.Machine

variable {Q : Type} (M : Machine Q)

def errorAt (p q : ℤ) (d b j : ℕ) : ℤ := q*M.mark (M.atNum (d*j+b))-p

variable {M} [Fintype Q] [DecidableEq Q] {w : Q → ℤ} {p q : ℤ} {d : ℕ}

theorem Balanced.reference (bal : M.Balanced w p q) (odd : Nat.Coprime 2 d)
    (k b : ℕ) : (∑ i ∈ range (2^k), M.mass w M.mark k ((d*i+b)%2^k)) =
      ∑ _ ∈ range (2^k), p := by
  rw [affine_sum _ (by positivity) (odd.pow_left k),M.over_suffixes w bal.2.2.2,
    bal.2.2.1,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem Balanced.block (bal : M.Balanced w p q) (odd : Nat.Coprime 2 d)
    (k b : ℕ) : |∑ i ∈ range (2^k), M.errorAt p q d b i| ≤ q*M.exceptional k := by
  unfold errorAt
  rw [sum_sub_distrib,← bal.reference odd k b,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (2^k), q*M.mixed k ((d*i+b)%2^k) :=
      sum_le_sum (fun i _ => bal.compare _ _)
    _ = _ := by rw [← mul_sum,affine_sum _ (by positivity) (odd.pow_left k)]; rfl

theorem Balanced.offset (bal : M.Balanced w p q) (odd : Nat.Coprime 2 d)
    (k b n : ℕ) : |∑ i ∈ range (2^k), M.errorAt p q d b (n+i)| ≤ q*M.exceptional k := by
  have e : (fun i => M.errorAt p q d b (n+i)) = M.errorAt p q d (d*n+b) := by
    funext i
    unfold errorAt
    rw [show d*(n+i)+b=d*i+(d*n+b) by ring]
  rw [e]
  exact bal.block odd k _

theorem Balanced.segment (bal : M.Balanced w p q) (d b n t : ℕ) :
    |∑ i ∈ range t, M.errorAt p q d b (n+i)| ≤ (t:ℤ)*q := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range t, q := by
      refine sum_le_sum ?_
      intro i _
      obtain ⟨l,u⟩ := bal.bounds
      unfold errorAt mark
      split <;> simp only [mul_zero,mul_one] <;> exact abs_le.mpr ⟨by omega,by omega⟩
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem Balanced.pieces (bal : M.Balanced w p q) (odd : Nat.Coprime 2 d)
    (k b m t : ℕ) : |∑ i ∈ range (2^k*m+t), M.errorAt p q d b i| ≤
      (m:ℤ)*(q*M.exceptional k) + t*q := by
  rw [sum_range_add,split_blocks]
  refine (abs_add_le _ _).trans (add_le_add ?_ (bal.segment _ _ _ _))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range m, q*M.exceptional k :=
      sum_le_sum (fun i _ => bal.offset odd k b _)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem Balanced.explicit {s : ℕ} (bal : M.Balanced w p q) (sync : M.Reset s)
    (odd : Nat.Coprime 2 d) (b j m t : ℕ) :
    |∑ i ∈ range (2^(s*j)*m+t), M.errorAt p q d b i| ≤
      (m:ℤ)*(q*((2:ℤ)^s-1)^j)+t*q := by
  have pos := bal.bounds.1.trans bal.bounds.2
  refine (bal.pieces odd _ _ _ _).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (M.exponential sync j) pos) (by omega)) le_rfl

theorem Balanced.length_bound {s : ℕ} (bal : M.Balanced w p q) (sync : M.Reset s)
    (K : ℕ) : ∃ N : ℕ, ∀ n, N ≤ n → ∀ d, Nat.Coprime 2 d → ∀ b,
      (K:ℤ)*|∑ i ∈ range n, M.errorAt p q d b i| ≤ n := by
  have qp := bal.bounds.1.trans bal.bounds.2
  obtain ⟨k,h⟩ := M.sparse sync (2*K*q.toNat)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg qp] at h
  refine ⟨2*K*2^k*q.toNat,?_⟩
  intro n lo d co b
  let m := n/2^k
  let t := n%2^k
  have decomp : 2^k*m+t=n := Nat.div_add_mod _ _
  have top : (2:ℤ)^k*m+t = n := by exact_mod_cast decomp
  have tmax : (t:ℤ) ≤ (2:ℤ)^k := by
    exact_mod_cast (Nat.mod_lt n (show 0 < 2^k by positivity)).le
  have lo' := Int.ofNat_le.mpr lo
  push_cast at lo'
  rw [Int.toNat_of_nonneg qp] at lo'
  have left := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg m)
  have right := mul_le_mul_of_nonneg_left tmax (show 0 ≤ (2:ℤ)*K*q by positivity)
  have err := bal.pieces co k b m t
  rw [decomp] at err
  have main := mul_le_mul_of_nonneg_left err (show (0:ℤ) ≤ K by omega)
  have tt := Int.natCast_nonneg t
  linarith

end Greedy.Binary.Machine
