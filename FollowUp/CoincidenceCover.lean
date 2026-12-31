module

public import FollowUp.CoincidenceForcing

/-!
# Two exact coverage tests for prescribed enumerations
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Coincidence
open Finset Several Mirror

variable {a : ℕ → ℤ} {F : Form} {h : ℕ} {c x : ℤ} {hc : 0 < c}

def Images (F : Form) (c : ℤ) (hc : 0 < c) (a : ℕ → ℤ) (x : ℤ) :=
  (∃ i, F.value a i = x) ∨ ∃ i, (front c hc).value a i = x

theorem images_iff (p : Positive F) (r : Several.Run F (front c hc) a) (pos : 0 < x) :
    ¬ Occurs a x ↔ Images F c hc a x := by
  constructor
  · intro absent
    obtain ⟨i,l,u⟩ := r.bracket pos
    exact missing p r i (lt_of_le_of_ne l (fun eq => absent ⟨i,eq⟩)) u
  rintro (⟨j,rfl⟩|⟨j,rfl⟩) ⟨i,e⟩
  · exact r.avoids p.wide j i e.symm
  exact r.swap.avoids (show 0 < (1 : ℕ) by omega) j i e.symm

theorem of_coverage (p : Positive F) (hc : 0 < c) (first : a 0 = 1)
    (inc : StrictMono a) (avoids : ∀ i, ¬ Occurs a (F.value a i))
    (out : ∀ i, ¬ Occurs a ((front c hc).value a i))
    (full : ∀ z, 0 < z → ¬ Occurs a z → Images F c hc a z) :
    Several.Run F (front c hc) a := by
  have pos (j : ℕ) : 0 < a j := lt_of_lt_of_le (by rw [first]; omega)
    (inc.monotone (Nat.zero_le j))
  have u := positive_forward p
  have v := outward hc
  refine ⟨first,inc,?_,?_⟩
  · intro n hn
    obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
    have lo := inc (show i < i+1 by omega)
    exact ⟨(u.allowed inc pos lo).mpr (fun j _ e => avoids j ⟨_,e.symm⟩),
      (v.allowed inc lo).mpr (fun j _ e => out j ⟨_,e.symm⟩)⟩
  intro i z low okF okQ
  by_contra! high
  have nz : ¬Occurs a z := by
    rintro ⟨k,rfl⟩
    have := inc.lt_iff_lt.mp low
    have := inc.lt_iff_lt.mp high
    omega
  rcases full z ((pos i).trans low) nz with ⟨j,rfl⟩|⟨j,rfl⟩
  · have hi : a (j+F.d) < F.value a j := p.above pos j (pos _)
    exact (u.allowed inc pos low).mp okF j (inc.lt_iff_lt.mp (hi.trans high)) rfl
  have hi : a (j+1) < (front c hc).value a j := by
    rw [front_value]
    have := mul_pos hc (sub_pos.mpr (inc (show j < j+1 by omega)))
    omega
  exact (v.allowed inc low).mp okQ j (inc.lt_iff_lt.mp (hi.trans high)) rfl

theorem of_backward (hh : 0 < h) (first : a 0 = 1) (inc : StrictMono a)
    (avoids : ∀ i, ¬ Occurs a (a i-(h : ℤ)*(a (i+1)-a i)))
    (full : ∀ i z, a i < z → z < a (i+1) → Occurs a (a i-(h : ℤ)*(z-a i))) :
    (Target h hh).Run a := by
  have hp : 0 < (h : ℤ) := by omega
  refine ⟨?_,by omega,inc,?_,?_⟩
  · intro i hi
    change i < 1 at hi
    simp [show i = 0 by omega,first]
  · intro i
    change (Target h hh).Legal a i (a (i+1))
    refine ⟨?_,?_,?_⟩
    · intro j _ e
      rw [back_value] at e
      exact avoids j ⟨_,e.symm⟩
    · rw [back_trial]
      have := mul_pos hp (sub_pos.mpr (inc (show i < i+1 by omega)))
      have := inc (show i < i+1 by omega)
      omega
    intro j _ e
    rw [back_trial] at e
    exact avoids i ⟨_,e.symm⟩
  intro i z lo ok
  have low : a i < z := by simpa [Target,back] using lo
  change a (i+1) ≤ z
  by_contra! high
  obtain ⟨j,e⟩ := full i z low high
  have := mul_pos hp (sub_pos.mpr low)
  have lt := inc.lt_iff_lt.mp (show a j < a i by omega)
  apply ok.2.2 j (Nat.lt_succ_of_lt lt)
  rw [back_trial,e]

end Greedy.Coincidence
