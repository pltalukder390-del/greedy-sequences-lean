module

public import FollowUp.ScaleArithmetic

/-!
# When the remaining modulus lacks a factor of four

With the right prefix the i-th offset hits a seed, whereas every
lower offset has even 2-adic order. No coprimality of p and q is
needed in this case.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.TwoScales
open Several

variable {p q C w c : ℕ} {a : ℕ → ℤ}

def evenBound (p N : ℕ) := 4*p^(N+2)*4^N

def evenOffset (p t N i : ℕ) := (4*p)^t*(4*p^(N+2)*4^i)

theorem even_expand (e : C*w=4*c) (p t N i v : ℕ) :
    (4*p)^t*C*(w*p^(N+2)*v)+evenOffset p t N i =
      4^(t+1)*p^(t+N+2)*(c*v+4^i) := by
  unfold evenOffset
  rw [show (4*p)^t*C*(w*p^(N+2)*v) = (4*p)^t*(C*w)*p^(N+2)*v by ring, e]
  simp only [mul_pow,pow_add,pow_one]
  ring

theorem align_four (oc : Odd c) (N i : ℕ) :
    ∃ v u, c*v+4^i=2*4^N*(9+16*u) := by
  have co := (((Nat.coprime_two_right.mpr oc).mul_right
    ((four_coprime oc).pow_right N)).mul_right (coprime16 oc)).symm
  obtain ⟨v,u,e⟩ := align co (4^i) (r := 2*4^N*9)
    (Nat.mul_lt_mul_of_pos_left (by decide) (by positivity))
  exact ⟨v,u,by rw [e]; ring⟩

theorem Pair.high_hole (h : Pair p q a) (t N u : ℕ) :
    Hole a (4^(t+1)*p^(t+N+2)*(2*4^N*(9+16*u))) := by
  rw [show 4^(t+1)*p^(t+N+2)*(2*4^N*(9+16*u)) =
      2*4^(t+N+1)*p^(t+N+1+1)*(1+8*(1+2*u)) by ring]
  exact h.sufficient _ (odd_step u)

theorem Pair.low_chosen (h : Pair p q a) (t N j y : ℕ) (d : 4^(j+1) ∣ y) :
    Occurs a ↑(4^(t+1)*p^(t+N+2)*(y+4^j)) := by
  obtain ⟨z,rfl⟩ := d
  rw [show 4^(t+1)*p^(t+N+2)*(4^(j+1)*z+4^j) =
    4^(t+1+j)*(p^(t+N+2)*(4*z+1)) by ring]
  exact h.always _ (h.left.pow.mul (show Odd (4*z+1) by rw [Nat.odd_iff]; omega))

theorem Pair.even_separation (h : Pair p q a)
    (t N : ℕ) (room : evenBound p N < C) (nd : ¬ 4 ∣ C) :
    Separated (fun x => Occurs a x) ((4*p)^t*C) N := by
  obtain ⟨w,c,oc,e⟩ := reduce_four nd
  have pp := h.left.pos
  refine ⟨evenOffset p t N,?_,?_⟩
  · intro i hi
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi.le)) room
  intro i j ji hi
  obtain ⟨v,u,eq⟩ := align_four oc N i
  refine ⟨w*p^(N+2)*v,?_⟩
  rw [even_expand e,even_expand e,eq]
  intro same
  apply (h.high_hole t N u).2
  apply same.mpr
  apply h.low_chosen
  rw [Nat.dvd_add_iff_left (pow_dvd_pow 4 ji),eq]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (pow_dvd_pow _ (show j+1 ≤ N by omega)) _) _

end Greedy.TwoScales
