module

public import FollowUp.StairBlank

/-!
# The gap theorem and the impossibility of an automatic unbounded branch
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {a : ℕ → ℕ} {b w p T K : ℕ}

theorem blank_in_gap (inc : StrictMono a) (u : ¬Bounded a) (h : 0 < w) :
    ∃ p, Blank (Hit a) w p := by
  obtain ⟨i,g⟩ : ∃ i, 2*w < gap a i := by
    by_contra! t
    exact u ⟨2*w,t⟩
  obtain ⟨k,t,r,e⟩ := alignment h (a i+1)
  have v := gap_add inc i
  refine ⟨k,?_⟩
  intro j l
  exact no_term inc (by omega : a i < w*k+j) (by omega)

theorem no_near_blank (inc : StrictMono a) (q : ∀ i, gap a i ^ 2 ≤ K*(i+1))
    (large : K*T < w) (late : a 0 < w) (t : p ≤ T) (h : Blank (Hit a) w p) : False := by
  have pp : 0 < p := by
    by_contra! le
    rw [show p=0 by omega] at h
    exact h (a 0) late ⟨0,by simp⟩
  have l : a 0 < w*p := late.trans_le (Nat.le_mul_of_pos_right _ pp)
  obtain ⟨i,u,v⟩ := before inc l
  have r : w*p+w ≤ a (i+1) := by
    by_contra! bad
    exact h (a (i+1)-w*p) (by omega) ⟨i+1,by omega⟩
  have f := start_le inc i
  have g := gap_add inc i
  have bad : w*w < w*w := by
    calc
      _ = w^2 := by ring
      _ ≤ gap a i ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := q i
      _ ≤ K*(w*T) := Nat.mul_le_mul_left _ ((show i+1 ≤ w*p by omega).trans
        (Nat.mul_le_mul_left _ t))
      _ = (K*T)*w := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right large (by omega)
  omega

theorem large_width (hb : 2 ≤ b) (L : ℕ) : L < b^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have := Nat.mul_le_mul (show L+1 ≤ b^L by omega) hb
    rw [pow_succ]
    omega

theorem Quadratic.automatic_bounded (q : Quadratic a) (inc : StrictMono a)
    (aut : Automatic b (Hit a)) : Bounded a := by
  obtain ⟨K,g⟩ := q
  obtain ⟨T,rep⟩ := aligned aut
  let k := K*T+a 0
  have h := large_width aut.1 k
  have wide : K*T < b^k := by unfold k at *; omega
  have far : a 0 < b^k := by unfold k at *; omega
  by_contra u
  obtain ⟨p,m⟩ := blank_in_gap inc u (show 0 < b^k by omega)
  obtain ⟨r,l,v⟩ := rep _ p m
  exact no_near_blank inc g wide far l v

/-- Volume 1, §1.9.6, Question 6 for an arbitrary staircase and seed. -/
theorem Run.no_base {s d c : ℕ} {f : ℕ → ℕ} (h : Run s d c f a)
    (u : ¬Bounded a) (b : ℕ) : ¬Automatic b (Hit a) :=
  fun aut => u (h.quadratic.automatic_bounded h.inc aut)

end Greedy.Stair
