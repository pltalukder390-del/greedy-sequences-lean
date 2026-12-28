module

public import Conjectures.Index.Rank

/-!
# Executable selection by rank

A plan of depth k counts all possible suffixes of k bits at each state.
It also stores the descent procedure for these counts, so evaluation
needs one pass to build the tables and one pass to recover the digits.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Index

structure Plan where
  counts : Vector ℕ 89
  pick : ℕ → State → ℕ → ℕ

def Plan.size (t : Plan) (s : State) : ℕ := t.counts[s.val]

def base : Plan :=
  ⟨Vector.ofFn (fun s => if lit s then 1 else 0),fun p _ _ => p⟩

def Plan.extend (t : Plan) : Plan :=
  ⟨Vector.ofFn (fun s => t.size (go s 0) + t.size (go s 1)),
    fun p s j =>
      let left := t.size (go s 0)
      if j < left then t.pick (2*p) (go s 0) j
      else t.pick (2*p+1) (go s 1) (j-left)⟩

def build : ℕ → Plan
  | 0 => base
  | k+1 => (build k).extend

theorem size_zero (s : State) : (build 0).size s = if lit s then 1 else 0 := by
  simp [build,Plan.size,base]

theorem size_succ (k : ℕ) (s : State) :
    (build (k+1)).size s = (build k).size (go s 0) + (build k).size (go s 1) := by
  simp only [build,Plan.size,Plan.extend,Vector.getElem_ofFn,Fin.eta]

theorem pick_succ (k p : ℕ) (s : State) (j : ℕ) :
    (build (k+1)).pick p s j =
    if j < (build k).size (go s 0) then (build k).pick (2*p) (go s 0) j
    else (build k).pick (2*p+1) (go s 1) (j-(build k).size (go s 0)) := rfl

theorem block_size (k p : ℕ) :
    rank (2^k*(p+1)) = rank (2^k*p) + (build k).size (Q p) := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero,one_mul,one_mul,size_zero,rank_step]
    rfl
  | succ k ih =>
    have e : Q (2*p) = go (Q p) 0 := digit p 0 (by decide)
    rw [pow_succ,mul_assoc,mul_assoc,Nat.mul_succ,
      show 2*p+2=2*p+1+1 by omega,ih (2*p+1),ih (2*p),size_succ,e,
      digit p 1 (by decide),Nat.add_assoc]

variable {a : ℕ → ℤ}

theorem pick_correct (h : form.Run a) (k p i : ℕ)
    (lo : rank (2^k*p) ≤ i) (hi : i < rank (2^k*(p+1))) :
    a i = ↑((build k).pick p (Q p) (i-rank (2^k*p))) := by
  induction k generalizing p with
  | zero =>
    simp only [pow_zero,one_mul,rank_lt h] at hi
    have lower : ¬ a i < p := by
      rw [← rank_lt h]
      simpa using lo
    change a i = (p:ℤ)
    omega
  | succ k ih =>
    rw [pow_succ,mul_assoc] at lo hi ⊢
    rw [Nat.mul_succ,show 2*p+2=2*p+1+1 by omega] at hi
    have mid := block_size k (2*p)
    have eq : Q (2*p) = go (Q p) 0 := digit p 0 (by decide)
    rw [eq] at mid
    rw [pick_succ]
    split
    next small =>
      rw [← eq]
      exact ih _ lo (by omega)
    next big =>
      rw [← digit p 1 (by decide),
        show i-rank (2^k*(2*p))-(build k).size (go (Q p) 0) =
          i-rank (2^k*(2*p+1)) by omega]
      exact ih _ (by omega) hi

/-- Input n is one-based. -/
def term (n : ℕ) : ℕ :=
  (build ((Nat.log 2 (3*n))+1)).pick 0 0 (n-1)

theorem term_eq (h : form.Run a) (n : ℕ) (hn : 0 < n) : (term n:ℤ) = a (n-1) := by
  let k := Nat.log 2 (3*n)+1
  have high : 3*n < 2^k := Nat.lt_pow_succ_log_self (by decide) _
  have inc := Form.rise (p := a) (x := 0) (B := 3) (n-1) (fun i _ _ => gap h i)
  rw [zero_add] at inc
  have start : a 0 = 1 := h.init 0 (by decide)
  have enough : n-1 < rank (2^k*(0+1)) := by
    rw [rank_lt h,zero_add,mul_one]
    omega
  have sel := pick_correct h k 0 (n-1) (by simp [rank]) enough
  rw [Q_zero,mul_zero,rank,Nat.sub_zero] at sel
  exact sel.symm

end Greedy.Index
