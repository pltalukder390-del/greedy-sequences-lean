module

public import FollowUp.MixedSum
public import FollowUp.MixedPack

/-!
# Counting windows whose marks extend beyond a given threshold
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed
open Finset Several

def live (Q : Form) (a : ℕ → ℤ) (n : ℕ) (H : ℤ) : Finset ℕ :=
  (range (n+1)).filter fun k => k+Q.d ≤ n ∧ a n+H ≤ Q.value a k

variable {Q : Form} {a : ℕ → ℤ} {p H G : ℤ} {n m i : ℕ}

theorem mem_live : i ∈ live Q a n H ↔ i+Q.d ≤ n ∧ a n+H ≤ Q.value a i := by
  simp only [live,mem_filter,mem_range]
  exact ⟨And.right,fun t => ⟨by omega,t⟩⟩

theorem count_live (inc : StrictMono a) (unit : Q.slope=1)
    (hp : 0<p) (low : ∀ j<Q.d, -p≤pref Q j)
    (past : ∀ j<n, diff a j≤G) (cap : p^m * (p*(Q.d*G)) < (p+1)^m*H) :
    (live Q a n H).card ≤ Q.d*m := by
  let X (i : ℕ) := a n + H - a (i+Q.d)
  have up (j : ℕ) (hj : j ∈ live Q a n H) : X j ≤ p*(a (j+Q.d)-a j) := by
    have := (mem_live.mp hj).2.trans (spanned inc unit low j)
    unfold X
    omega
  refine packing (X:=X) hp ?_ ?_ ?_ cap
  · intro j hj
    have := inc.monotone (mem_live.mp hj).1
    unfold X
    omega
  · intro j hj
    refine (up j hj).trans (mul_le_mul_of_nonneg_left (Form.rise Q.d ?_) hp.le)
    intro t _ lt
    exact past t (lt.trans_le (mem_live.mp hj).1)
  · intro i _ j hj far
    have v := mul_le_mul_of_nonneg_left (inc.monotone far) hp.le
    have u := up j hj
    unfold X at *
    linarith

end Greedy.Mixed
