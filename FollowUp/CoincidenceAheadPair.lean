module

public import FollowUp.CoincidenceAhead
public import FollowUp.CoincidenceGenuine

/-!
# No genuine coincidence with a forward target
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Coincidence
open Finset Several Mirror

variable {F : Form} {h : ℕ} {hh : 0 < h} {i : ℕ}
    {a : ℕ → ℤ} {c k : ℤ} {hc : 0 < c}

theorem separate_pair (p : Positive F) (inc : StrictMono a) {x : ℤ}
    (left : ∃ i, F.value a i = x) (right : ∃ j, F.value a j = x+1) : False := by
  obtain ⟨i,l⟩ := left
  obtain ⟨j,r⟩ := right
  rcases lt_trichotomy i j with lo|rfl|hi
  · have := Mixed.separated p inc lo; omega
  · omega
  have := Mixed.separated p inc hi
  omega

theorem front_same (p : Positive F) (s : (Ahead h hh).Run a) (two : 2 ≤ h)
    (r : Several.Run F (front c hc) a) : c = (h : ℤ) := by
  have ah := front_initial s (le_refl h)
  have an := long_gap s
  have v0 : (front c hc).value a 0 = c+2 := by
    have a0 := front_start s
    have a1 : a 1 = 2 := by simpa using front_initial s (i := 1) (by omega)
    rw [front_value,a0,Nat.zero_add,a1]
    ring
  have out := r.swap.avoids (show 0 < (1 : ℕ) by omega)
  by_cases lt : c < (h : ℤ)
  · have := out 0 (c+1).toNat
    have := front_initial s (i := (c+1).toNat) (by omega)
    omega
  by_contra! ne
  by_cases mid : c = (h : ℤ)+1
  · have value := out (h-1) (h+1)
    rw [front_value,Nat.sub_add_cancel (by omega),front_initial s (i := h-1) (by omega),
      ah, show (h : ℤ)+1-((↑(h-1) : ℤ)+1) = 1 by omega,mul_one] at value
    omega
  have fst : ∃ i, F.value a i = (h : ℤ)+2 := by
    rcases missing p r (z := (h : ℤ)+2) h (by omega) (by omega) with y|⟨i,e⟩
    · exact y
    have := front_min r i
    omega
  apply separate_pair p r.inc fst
  rcases missing p r (z := (h : ℤ)+2+1) h (by omega) (by omega) with y|⟨i,e⟩
  · exact y
  have := front_min r i
  omega

theorem local_bound (p : Positive F) (r : Several.Run F (back c hc) a)
    (hi : a i ≤ c*k) (hk : 0 < k) : a (i+1) ≤ a i+k+1 := by
  obtain ⟨j,hj,ok⟩ := Mixed.positive_room p a r.inc r.pos i (a i+k) (by omega)
  let z := a i+k+j
  have lo : a i < z := by unfold z; omega
  have hem := mul_le_mul_of_nonneg_left (show k ≤ z-a i by unfold z; omega) hc.le
  suffices a (i+1) ≤ z by unfold z at *; omega
  apply r.least i z lo ok
  apply (short (F := back c hc) rfl _ _ _).mpr
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [back_value]
    have := mul_pos hc (sub_pos.mpr (r.inc (show t < t+1 by omega)))
    have := r.inc ht
    omega
  · rw [back_trial]
    have := r.pos i
    omega
  intro t _
  rw [back_trial]
  have := r.pos t
  omega

theorem no_backward_ahead (p : Positive F) (s : (Ahead h hh).Run a) (two : 2 ≤ h)
    (r : Several.Run F (back c hc) a) : False := by
  have low : (h : ℤ) ≤ c := by
    by_contra! bad
    have m : Move a (c+1) 1 := by
      refine ⟨c.toNat,?_,?_⟩
      · rw [front_initial s (by omega)]
        omega
      rw [front_initial s (by omega)]
      omega
    exact m.incompatible r ⟨0,by rw [front_start s]; omega⟩
  have ah := front_initial s (le_refl h)
  have an := long_gap s
  have b := local_bound p r (i := h) (k := 2) (by omega) (by omega)
  have hh2 : h = 2 := by omega
  subst h
  by_cases eq : c = 2
  · subst c
    obtain ⟨⟨i,e,f⟩,w⟩ := two_exception s
    have no := r.swap.avoids (show 0 < (1 : ℕ) by omega) i 1
    rw [back_value,e,f,w] at no
    omega
  have := local_bound p r (i := 2) (k := 1) (by omega) (by omega)
  omega

end Greedy.Coincidence
