module

public import FollowUp.Centered

/-!
# Forbidding consecutive sums at two successive lengths

Indices start at zero on the greedy run and range over all integers
on a putative two-sided solution. No normalization at zero is imposed.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Successive
open Several Finset

def consecutive (r : ℕ) : Form where
  d := r-1
  c _ := 1
  last := 1
  last_ne := by decide

def win (r : ℕ) (b : ℤ → ℤ) (k : ℤ) := ∑ i ∈ range r, b (k+i)
def rev (b : ℤ → ℤ) (k : ℤ) := -b (-k)
def Selected (b : ℤ → ℤ) (x : ℤ) := ∃ i, b i=x
def Generated (r : ℕ) (b : ℤ → ℤ) (x : ℤ) := ∃ i, win r b i=x

structure System (r : ℕ) (b : ℤ → ℤ) : Prop where
  size : 2 ≤ r
  inc : StrictMono b
  avoid : ∀ k i, win r b k ≠ b i
  avoid' : ∀ k i, win (r+1) b k ≠ b i
  cover : ∀ x, ¬ Selected b x → Generated r b x ∨ Generated (r+1) b x

variable {a : ℕ → ℤ} {b : ℤ → ℤ} {r : ℕ} {i k : ℤ}

theorem is_rule (h : 2 ≤ r) : Rule (consecutive r) := by
  refine ⟨by simp [consecutive]; omega,by simp [consecutive],by simp [consecutive],?_⟩
  simp [Form.slope,consecutive]
  omega

theorem eval (h : 0 < r) (a : ℕ → ℤ) (k : ℕ) :
    (consecutive r).value a k=∑ i ∈ range r, a (k+i) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  simp [consecutive,Form.value,Form.trial,sum_range_succ]

theorem win_last (r : ℕ) (b : ℤ → ℤ) (k : ℤ) :
    win (r+1) b k = win r b k + b (k+r) := by
  exact sum_range_succ _ r

theorem win_first (r : ℕ) (b : ℤ → ℤ) (k : ℤ) :
    win (r+1) b k = b k + win r b (k+1) := by
  unfold win
  rw [sum_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,add_comm k 1]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [show k+(i+1)=1+k+(i:ℤ) by omega]

theorem slide (r : ℕ) (b : ℤ → ℤ) (k : ℤ) :
    win r b (k+1) = win r b k + b (k+r) - b k := by
  have h := win_first r b k
  rw [win_last] at h
  omega

theorem ordered (h : StrictMono b) (p : 0 < r) : StrictMono (win r b) := by
  intro i k v
  apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr p.ne')
  intro j _
  exact h (by omega)

theorem mirror (r : ℕ) (b : ℤ → ℤ) (k : ℤ) :
    win r (rev b) k = -win r b (1-k-r) := by
  induction r generalizing k with
  | zero => simp [win]
  | succ r ih =>
    rw [win_first,ih,rev,win_last (b := b),Nat.cast_succ,
      show 1-(k+1)-(r:ℤ)=1-k-(r+1) by omega,
      show 1-k-((r:ℤ)+1)+r= -k by omega]
    omega

theorem System.reverse (p : System r b) : System r (rev b) := by
  refine ⟨p.size,fun i k lt => neg_lt_neg (p.inc (by omega)),?_,?_,?_⟩
  · intro k i
    rw [mirror,rev,Ne,neg_inj]
    exact p.avoid _ _
  · intro k i
    rw [mirror,rev,Ne,neg_inj]
    exact p.avoid' _ _
  intro x no
  have miss : ¬ Selected b (-x) := by
    rintro ⟨i,h⟩
    exact no ⟨-i,by simp [rev,h]⟩
  rcases p.cover _ miss with ⟨k,h⟩|⟨k,h⟩
  · exact Or.inl ⟨1-k-r,by rw [mirror,show 1-(1-k-r)-r=k by omega,h,neg_neg]⟩
  exact Or.inr ⟨1-k-↑(r+1:ℕ),by rw [mirror,show 1-(1-k-↑(r+1:ℕ))-↑(r+1:ℕ)=k by omega,
    h,neg_neg]⟩

end Greedy.Successive
