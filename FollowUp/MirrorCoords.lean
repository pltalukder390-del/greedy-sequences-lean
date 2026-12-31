module

public import FollowUp.MirrorRows

/-!
# Linear coordinates for the two forbidden values
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

/-- A local claim about a rejected trial, in unnormalized coordinates. -/
def Hit (q i t k : ℤ) := Blocked (2*q) (grid q) (loc q i t) (loc q i (t+k))

variable {q i t j u d k g : ℤ}

theorem left_coord (h b : ℤ) (hd : d = 2*h+b) :
    loc q i t - 2*q*(loc q i (t+d)-loc q i t) = loc q (i-h) (t+h-2*q*b) := by
  rw [hd]
  unfold loc
  ring

theorem right_coord (h b : ℤ) (hd : d = 2*h+b) :
    loc q i (t+d) + 2*q*(loc q i (t+d)-loc q i t) = loc q (i+h) (t+h+(2*q+1)*b) := by
  rw [hd]
  unfold loc
  ring

theorem sound (edge : Jump q i t d) (bound : d ≤ 2*q+2) (h b : ℤ) (hd : d = 2*h+b)
    (lo : ¬ grid q (loc q (i-h) (t+h-2*q*b)))
    (hi : ¬ grid q (loc q (i+h) (t+h+(2*q+1)*b)))
    (fill : ∀ k, 0 < k → k < d → Hit q i t k) : Good q i t d := by
  refine ⟨⟨edge,?_,?_,?_⟩,bound⟩
  · rw [left_coord h b hd]
    exact lo
  · rw [right_coord h b hd]
    exact hi
  intro z hz hy
  let k := z-loc q i t
  have hk : 0 < k ∧ k < d := by dsimp [k,loc] at *; omega
  have eq : z = loc q i (t+k) := by dsimp [k,loc]; omega
  rw [eq]
  exact fill _ hk.1 hk.2

theorem leftHit (h b : ℤ) (hk : k = 2*h+b)
    (r : grid q (loc q (i-h) (t+h-2*q*b))) : Hit q i t k := by
  left
  rw [left_coord h b hk]
  exact r

theorem rightHit (a : Jump q j u g)
    (e : loc q j u + (2*q+1)*g = loc q i (t+k)) : Hit q i t k := by
  right
  refine ⟨_,_,a,?_⟩
  rw [← e]
  unfold loc
  ring

theorem unitJump (r : Row q i t) (s : Row q i (t+1)) : Jump q i t 1 := by
  refine ⟨r.mem,s.mem,by unfold loc; omega,?_⟩
  intro z hz hy
  unfold loc at hz hy
  omega

/-- Both endpoints of the unit window may lie in the preceding row. -/
theorem unitHit (j : ℤ) (a : Row q (i+j) (t+k-(2*q+1)-j*(4*q+1)))
    (b : Row q (i+j) (t+k-(2*q+1)-j*(4*q+1)+1)) : Hit q i t k := by
  apply rightHit (unitJump a b)
  unfold loc
  ring

end Greedy.Mirror
