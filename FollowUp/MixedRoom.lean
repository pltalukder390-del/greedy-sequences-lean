module

public import FollowUp.Forward
public import Conjectures.Positive.Model

/-!
# A sparse first rule leaves a trial in each short interval
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed
open Finset Several

/-- The first rule leaves at least one legal choice in every w consecutive
trials lying strictly above the current term. -/
def Room (F : Form) (w : ℕ) :=
  ∀ a : ℕ → ℤ, StrictMono a → (∀ i, 0<a i) →
  ∀ n x, a n<x → ∃ j : ℕ, j<w ∧ Allowed F a (n+1) (x+j)

variable {F Q : Form} {a : ℕ → ℤ} {k i j n : ℕ}

theorem separated (p : Positive F) (h : StrictMono a) (l : i<j) :
    F.value a i+2≤F.value a j := by
  have more (u : ℕ) : a (i+u)+1≤a (j+u) := h (by omega)
  have s := sum_le_sum (s:=range F.d) fun u hu =>
    mul_le_mul_of_nonneg_left (more u) (p.nonneg u (mem_range.mp hu))
  have t := mul_le_mul_of_nonneg_left (more F.d) p.last.le
  have b := p.large
  simp only [mul_add,mul_one,sum_add_distrib] at s t
  unfold Form.value Form.trial
  unfold Form.slope at b
  linarith

theorem positive_room (p : Positive F) : Room F 2 := by
  intro a h pos n x l
  have u : Forward F := ⟨p.wide,fun _ t _ _ b => p.above t _ b⟩
  by_cases one : Fresh F a (n+1) x
  · exact ⟨0,by decide,by simpa using (u.allowed h pos l).mpr one⟩
  have plus : a n<x+↑(1:ℕ) := by omega
  refine ⟨1,by decide,(u.allowed h pos plus).mpr ?_⟩
  unfold Fresh at one
  push Not at one
  obtain ⟨i,_,e⟩ := one
  intro j _ t
  rcases lt_trichotomy i j with ij|rfl|ji
  · have := separated p h ij
    omega
  · omega
  have := separated p h ji
  omega

end Greedy.Mixed
