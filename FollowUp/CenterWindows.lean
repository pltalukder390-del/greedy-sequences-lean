module

public import FollowUp.Centered

/-!
# Pulling a large forbidden value into the finite interval at the centre

A positive unit at each endpoint ensures that an output in the recentered
interval must arise from a window wholly contained in that interval.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Centers.Frame
open Several Finset

variable {a : ℕ → ℤ} {F G : Form} {m i j : ℕ} {x : ℤ}

theorem eval (b : Frame a m) (F : Form) (j k : ℕ) :
    F.value a (b.u+b.h*k+j) = F.value b.w j + F.slope*(b.c*((k:ℤ)+1)) := by
  have u : ∀ i, a (b.u+b.h*k+j+i) = b.w (j+i)+b.c*((k:ℤ)+1) := by
    intro i
    rw [Nat.add_assoc (b.u+b.h*k),b.translated]
  unfold Form.value Form.trial Form.slope
  simp only [u,mul_add,sum_add_distrib,← sum_mul]
  ring

theorem disjoint (b : Frame a m) (h : Run F G a) (f : Rule F) (i j : ℕ) :
    F.value b.w j ≠ b.w i := by
  intro hit
  let k := (F.slope-1).toNat
  have s : (k:ℤ)+1=F.slope := by unfold k; have := f.large; omega
  have y := b.eval F j 0
  have z := b.translated i k
  apply h.avoids f.wide (b.u+b.h*0+j) (b.u+b.h*k+i)
  rw [y,z,s,hit]
  ring

theorem inside (b : Frame a m) (h : Run F G a) (f : Rule F) (head : 0 < F.c 0)
    (cap : F.d ≤ m) (k : ℕ) (lo : b.w 0 ≤ x) (hi : x ≤ b.w (2*m-1))
    (hit : Output F a (x + F.slope*(b.c*((k:ℤ)+1)))) :
    ∃ j, j+F.d < 2*m ∧ F.value b.w j = x := by
  let u := b.u+b.h*k
  let c := b.c*((k:ℤ)+1)
  obtain ⟨i,eq⟩ := hit
  change F.value a i = x+F.slope*c at eq
  have tr (j : ℕ) : a (u+j) = b.w j+c := b.translated j k
  have sz := f.wide
  obtain ⟨l,r⟩ := LocalFactors.endpoints f head h.inc i
  have non : 0 ≤ F.slope-1 := by have := f.large; omega
  have left : u ≤ i := by
    by_contra! lt
    have one := h.inc (show i < u+0 by omega)
    rw [tr] at one
    have two : a (i+F.d) ≤ c := by
      have := h.inc.monotone (show i+F.d ≤ u+(m-1) by omega)
      have := tr (m-1)
      have := b.low
      omega
    have le := mul_le_mul_of_nonneg_left two non
    linarith only [eq,r,one,le,lo]
  have right : i+F.d < u+2*m := by
    by_contra! ge
    have one := h.inc (show u+(2*m-1) < i+F.d by omega)
    rw [tr] at one
    have two : c ≤ a i := by
      have := h.inc.monotone (show u+m ≤ i by omega)
      have := tr m
      have := b.high
      omega
    have le := mul_le_mul_of_nonneg_left two non
    linarith only [eq,l,one,le,hi]
  refine ⟨i-u,by omega,?_⟩
  have e := b.eval F (i-u) k
  change F.value a (u+(i-u)) = F.value b.w (i-u)+F.slope*c at e
  rw [Nat.add_sub_of_le left,eq] at e
  exact (add_right_cancel e).symm

theorem omitted (b : Frame a m) (h : Run F G a) (lo : b.w i < x)
    (hi : x < b.w (i+1)) (k : ℕ) :
    ¬ Occurs a (x+b.c*((k:ℤ)+1)) := by
  apply h.between (i := b.u+b.h*k+i)
  · rw [b.translated]; omega
  rw [Nat.add_assoc (b.u+b.h*k),b.translated]
  omega

end Greedy.Centers.Frame
