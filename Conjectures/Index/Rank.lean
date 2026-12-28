module

public import Conjectures.Index.Recognition
public import Conjectures.Index.Weights

/-! # From word counts to the index of an actual term -/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Index

/-- Number of terms in the half-open interval [0,n). -/
def rank : ℕ → ℕ
  | 0 => 0
  | n+1 => rank n + if bit n then 1 else 0

theorem rank_step (n : ℕ) : rank (n+1) = rank n + if bit n then 1 else 0 := rfl

theorem total_eq (n : ℕ) : total 0 n = 3*(n:ℤ)-4*rank n := by
  induction n with
  | zero => simp [rank,total]
  | succ n ih =>
    rw [total_succ,loss,rank_step,bit,ih]
    split <;> omega

variable {a : ℕ → ℤ}

private theorem eq_nat {u v : ℕ} (h : ∀ i, i < u ↔ i < v) : u = v := by
  have := h u
  have := h v
  omega

theorem rank_lt (h : form.Run a) (n i : ℕ) :
    i < rank n ↔ a i < n := by
  induction n generalizing i with
  | zero =>
    have := h.pos i
    rw [rank]
    omega
  | succ n ih =>
    rw [rank_step]
    by_cases b : bit n = true
    · obtain ⟨j,hj⟩ := (correct h n).mp b
      have idx : rank n = j := by
        apply eq_nat
        intro k
        rw [ih,← hj,h.inc.lt_iff_lt]
      have lt := (ih i)
      have eq : i = j ↔ a i = n := by rw [← hj,h.inc.injective.eq_iff]
      rw [ite_eq_left b]
      omega
    · have ne : a i ≠ n := fun e => b ((correct h n).mpr ⟨i,e⟩)
      rw [ite_eq_right b,add_zero,ih]
      omega

theorem rank_eq (h : form.Run a) {n i : ℕ} (hn : a i = n) : rank n = i := by
  apply eq_nat
  intro j
  rw [rank_lt h,← hn,h.inc.lt_iff_lt]

theorem at_rank (h : form.Run a) {n : ℕ} (hn : bit n = true) :
    a (rank n) = n := by
  obtain ⟨i,hi⟩ := (correct h n).mp hn
  rw [rank_eq h hi,hi]

theorem count_eq (h : form.Run a) (n : ℕ) : countTerms a n = rank (n+1) := by
  have eq : (Finset.range (n:ℤ).toNat).filter (fun i => a i ≤ n) =
      Finset.range (rank (n+1)) := by
    ext i
    have := h.growth i
    simp only [Finset.mem_filter,Finset.mem_range,rank_lt h]
    omega
  rw [countTerms,eq,Finset.card_range]

theorem remainder (n j : ℕ) :
    |total 0 (n+j) - total 0 n| ≤ 3*(j:ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,total_succ,loss]
    rw [abs_le] at ih ⊢
    split <;> omega

theorem initial_bound (q : ℕ) : total 17 q ≤ 2^17*(q:ℤ) := by
  induction q with
  | zero => simp [total]
  | succ q ih =>
    have := (bounds17 (Q q)).2.1
    rw [total_succ]
    norm_num at *
    omega

theorem small_total {K k : ℕ} (hk : 38*K ≤ k) (q : ℕ) :
    2*(K:ℤ)*total (17+k) q ≤ 2^(17+k)*(q:ℤ) := by
  have p := (total_growth (17+k) (by omega) q).1
  have b := slow 17 le_rfl k q
  have eq := mul_le_mul_of_nonneg_left (initial_bound q)
    (by positivity : (0:ℤ) ≤ 19*2^k)
  have le := mul_le_mul_of_nonneg_right (show 38*(K:ℤ) ≤ 19+k by omega) p
  rw [pow_add]
  nlinarith

theorem prefix_estimate (K n : ℕ) (hn : 6*K*2^(17+38*K) ≤ n) :
    (K:ℤ) * |total 0 n| ≤ n := by
  let k := 17+38*K
  let B := 2^k
  let q := n/B
  let r := n%B
  have hB : 0 < B := by unfold B; positivity
  have hr : r < B := Nat.mod_lt _ hB
  have ht : B*q+r = n := Nat.div_add_mod n B
  have hsize : 6*K*B ≤ n := hn
  have rem := remainder (B*q) r
  rw [ht,show B=2^k from rfl,aligned,abs_le] at rem
  have ⟨lo,_⟩ := total_growth k (by dsimp [k]; omega) q
  have hi : 2*(K:ℤ)*total k q ≤ (↑B:ℤ)*q := by
    have hh := small_total (k := 38*K) le_rfl q
    simpa [B,k] using hh
  have half : 2*(K:ℤ)*(3*r) ≤ n := by
    have x : 6*K*r ≤ n := (Nat.mul_le_mul_left (6*K) hr.le).trans hsize
    rw [show 2*(K:ℤ)*(3*r) = 6*K*r by ring]
    exact_mod_cast x
  have rest : (B:ℤ)*q ≤ n := by
    exact_mod_cast (show B*q ≤ n by omega)
  have upper : |total 0 n| ≤ total k q+3*r := abs_le.mpr (by omega)
  have := mul_le_mul_of_nonneg_left upper (Int.natCast_nonneg K)
  linarith

/-- Natural density 3/4, with any prescribed inverse-integer tolerance. -/
theorem density (h : form.Run a) (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (K:ℤ) * |4*countTerms a (n:ℤ) - 3*n| ≤ n := by
  refine ⟨6*(2*K)*2^(17+38*(2*K))+8*K+1, fun n hn => ?_⟩
  have p := prefix_estimate (2*K) n (by omega)
  rw [count_eq h,rank_step]
  rw [total_eq] at p
  have u : |4*(rank n:ℤ)-3*n| = |3*(n:ℤ)-4*rank n| := abs_sub_comm _ _
  have aux (t : ℕ) (ht : t ≤ 1) :
      |4*(↑(rank n+t):ℤ)-3*n| ≤ |3*(n:ℤ)-4*rank n| + 4 := by
    rw [← u]
    have := le_abs_self (4*(rank n:ℤ)-3*n)
    have := neg_le_abs (4*(rank n:ℤ)-3*n)
    rw [abs_le]
    omega
  have step := mul_le_mul_of_nonneg_left
    (aux (if bit n then 1 else 0) (by split <;> omega)) (Int.natCast_nonneg K)
  have sz : 8*(K:ℤ) ≤ n := by omega
  push_cast at p step ⊢
  linarith

end Greedy.Index
