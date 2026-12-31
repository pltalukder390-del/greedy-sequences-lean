module

public import FollowUp.OddDensity

/-!
# Densities for every fixed binary suffix

Appending a fixed string of digits changes only the output map.
Inside that progression every odd-step sample has the same density.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Binary

def Fiber (a : ℕ → ℤ) (k r p q : ℕ) :=
  0 < q ∧ ∀ K : ℕ, 0 < K → ∃ N : ℕ, ∀ n, N ≤ n → ∀ d, Nat.Coprime 2 d → ∀ b,
    (K:ℤ)*|(q:ℤ)*samples a (2^k*d) (2^k*b+r) n - p*n| ≤ n

namespace Machine

variable {Q : Type} (M : Machine Q)

def post (k r : ℕ) : Machine Q :=
  { M with output := fun i => M.output (M.suffix k r i) }

theorem post_word {k r : ℕ} (lt : r < 2^k) (y : ℕ) :
    (M.post k r).word y = M.word (2^k*y+r) := by
  rw [word,word,M.append k y r lt]
  rfl

theorem post_suffix (k r t v : ℕ) (i : Q) :
    (M.post k r).suffix t v i = M.suffix t v i := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    rw [suffix,suffix,ih]
    rfl

theorem Reset.post {M : Machine Q} {d : ℕ} (z : M.Reset d) (k r : ℕ) :
    (M.post k r).Reset d := by
  obtain ⟨t,lt,i,eq⟩ := z
  exact ⟨t,lt,i,fun j => by rw [post_suffix,eq]⟩

variable {a : ℕ → ℤ} {p q k r : ℕ}

theorem post_error (ok : ∀ i : ℕ, Occurs a i ↔ M.word i = true)
    (lt : r < 2^k) (p q : ℤ) (d b n : ℕ) :
    (∑ i ∈ range n, (M.post k r).errorAt p q d b i) =
    q*samples a (2^k*d) (2^k*b+r) n - p*n := by
  classical
  unfold errorAt samples
  rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_comm (n:ℤ)]
  congr 2
  exact sum_congr rfl fun i _ => by
    change (if (M.post k r).word (d*i+b) then (1:ℤ) else 0) = _
    simp only [M.post_word lt,ok,show 2^k*(d*i+b)+r=2^k*d*i+(2^k*b+r) by ring]

variable [Fintype Q] [DecidableEq Q]

theorem fiber (w : Q → ℤ) {s f : ℕ} {t u : ℤ}
    (ok : ∀ i : ℕ, Occurs a i ↔ M.word i = true) (lt : r < 2^k)
    (bal : M.Balanced w t u) (sync : M.Reset s) (pos : 0 < q) (fp : 0 < f)
    (den : u = (f:ℤ)*q) (num : M.mass w M.mark k r = (f:ℤ)*p) :
    Fiber a k r p q := by
  have shifted : (M.post k r).Balanced w ((f:ℤ)*p) ((f:ℤ)*q) :=
    ⟨bal.1,bal.2.1.trans den,num,bal.2.2.2⟩
  refine ⟨pos,?_⟩
  intro K _
  obtain ⟨N,v⟩ := shifted.length_bound (sync.post k r) K
  refine ⟨N,?_⟩
  intro n lo d odd b
  have h := v n lo d odd b
  rw [post_error M ok lt,mul_assoc,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg
    (Int.natCast_nonneg f),mul_left_comm] at h
  exact (le_mul_of_one_le_left (by positivity) (show (1:ℤ) ≤ f by omega)).trans h

omit [DecidableEq Q] in
theorem mass_nonneg (w : Q → ℤ) (ge : ∀ i, 0 ≤ w i) (k r : ℕ) :
    0 ≤ M.mass w M.mark k r :=
  sum_nonneg fun i _ => mul_nonneg (ge i) (by simp only [mark]; split <;> omega)

theorem all_fibers (w : Q → ℤ) {s : ℕ} {t u : ℤ}
    (ok : ∀ i : ℕ, Occurs a i ↔ M.word i = true)
    (bal : M.Balanced w t u) (sync : M.Reset s) (pos : 0 < u) (lt : r < 2^k) :
    Fiber a k r (M.mass w M.mark k r).toNat u.toNat := by
  exact M.fiber w (f := 1) ok lt bal sync (by omega) (by decide)
    (by omega) (by have := M.mass_nonneg w bal.1 k r; omega)

end Machine
end Greedy.Binary
