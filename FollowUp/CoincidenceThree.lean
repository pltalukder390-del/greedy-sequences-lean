module

public import FollowUp.CoincidenceCover

/-!
# The redundant coincidences of the period-three word
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Coincidence
open Finset Several Mirror

def three (i : ℕ) : ℤ := (i : ℤ)+1+(i : ℤ)/2

variable {F : Form} {a : ℕ → ℤ} {c : ℤ} {hc : 0 < c}

theorem three_inc : StrictMono three := by intro i j l; unfold three; omega

theorem three_spec (z : ℤ) : Occurs three z ↔ 0 < z ∧ z%3 ≠ 0 := by
  constructor
  · rintro ⟨i,rfl⟩
    unfold three
    by_cases e : i%2 = 0 <;> omega
  rintro ⟨lo,ne⟩
  by_cases e : z%3 = 1
  · exact ⟨2*(z/3).toNat,by unfold three; omega⟩
  exact ⟨2*(z/3).toNat+1,by unfold three; omega⟩

theorem three_back : (Target 1 (by decide)).Run three := by
  apply of_backward _ (by decide) three_inc
  · intro i
    rw [three_spec]
    unfold three
    by_cases e : i%2 = 0 <;> omega
  intro i z l r
  rw [three_spec]
  unfold three at *
  by_cases e : i%2 = 0 <;> omega

theorem three_single (hd : F.d = 1) (high : ∀ i, three (i+1) < F.value three i)
    (avoid : ∀ i, F.value three i % 3 = 0)
    (fill : ∀ z, 0 < z → z%3 = 0 → ∃ j, F.value three j = z) : F.Run three := by
  have mono := three_inc
  refine ⟨?_,by decide,mono,?_,?_⟩
  · intro i l
    rw [show i = 0 by omega]
    decide
  · intro i
    have h := high i
    change three (i+1) < F.trial three i (three (i+F.d)) at h
    refine ⟨?_,by rw [hd] at h ⊢; exact h.ne',?_⟩
    · intro k _ eq
      have := ((three_spec _).mp ⟨i+F.d,rfl⟩).2
      rw [← eq] at this
      exact this (avoid k)
    intro k l
    have lt := mono (show k < i+1 by omega)
    exact (lt.trans h).ne'
  intro i z low legal
  rw [hd] at low ⊢
  simp only [Nat.add_sub_cancel,show ¬i+1=0 by omega,ite_false] at low
  by_contra! bad
  have miss : ¬ Occurs three z := by
    rintro ⟨j,rfl⟩
    have := mono.lt_iff_lt.mp low
    have := mono.lt_iff_lt.mp bad
    omega
  rw [three_spec] at miss
  have pos := ((three_spec _).mp ⟨i,rfl⟩).1.trans low
  obtain ⟨j,e⟩ := fill z pos (by omega)
  have h := high j
  rw [e] at h
  have := mono.lt_iff_lt.mp (h.trans bad)
  exact legal.1 j (by omega) e

theorem three_front : (front 1 (by decide)).Run three := by
  apply three_single rfl
  · intro i
    rw [front_value]
    have := three_inc (show i < i+1 by omega)
    omega
  · intro i
    rw [front_value]
    unfold three
    by_cases e : i%2 = 0 <;> omega
  intro z pos e
  exact ⟨2*((z-3)/3).toNat,by rw [front_value]; unfold three; omega⟩

theorem three_sum (p : Positive F) (fst : F.value three 0 = 3) : F.Run three := by
  have positive (i : ℕ) : 0 < three i := ((three_spec _).mp ⟨i,rfl⟩).1
  have h : three (0+F.d) < F.value three 0 := p.above positive _ (positive _)
  have w := p.wide
  have hd : F.d = 1 := by rw [fst] at h; unfold three at h; omega
  have f := p.first
  have l := p.last
  have c : F.c 0 + 2*F.last = 3 := by
    simp [Form.value,Form.trial,hd,three] at fst
    omega
  have out (i : ℕ) : F.value three i = 3*(i : ℤ)+3 := by
    simp [Form.value,Form.trial,hd,show F.c 0 = 1 by omega,show F.last = 1 by omega,three]
    omega
  apply three_single hd
  · intro i; rw [out]; unfold three; omega
  · intro i; rw [out]; omega
  intro z pos eq
  exact ⟨((z-3)/3).toNat,by rw [out]; omega⟩

end Greedy.Coincidence
