module

public import FollowUp.LagGrid

/-!
# Two successive membership bits at lag one
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

variable {t : ℕ} {a : ℕ → ℤ} {m z j : ℤ}

theorem Law.zero (p : Law t t 1 a) : Hole a 0 := by
  rintro ⟨i,h⟩
  have := p.pos i
  omega

theorem Law.one (p : Law t t 1 a) : Occurs a 1 := by
  apply p.initial (by decide)
  have h := p.left
  norm_num
  omega

theorem Law.unit0 (p : Law t t 1 a) (l : 0 ≤ m) : Hole a (t*(2*m)) ↔ Hole a m := by
  by_cases z : m=0
  · simp [z]
  have h := p.left
  rw [p.odd0 (by omega) (k := 0) (by omega) (by omega),p.simple (by omega)]
  constructor
  · rintro ⟨_,w,r,u,no⟩
    exact (show w=m by omega) ▸ no
  · intro g
    have : m ≠ 1 := fun e => g (e.symm ▸ p.one)
    exact ⟨by omega,m,by omega,by omega,g⟩

theorem Law.unit1 (p : Law t t 1 a) (l : 0 ≤ m) :
    Hole a (t*(2*m+1)) ↔ ¬ Hole a m ∧ ¬ Hole a (m+1) := by
  have h := p.left
  rw [p.odd1 (by omega) (k := 0) (by omega) l,Clean]
  constructor
  · intro no
    exact ⟨fun g => no ⟨m,by omega,by omega,g⟩,fun g => no ⟨m+1,by omega,by omega,g⟩⟩
  · rintro ⟨h₀,h₁⟩ ⟨w,r,u,g⟩
    rcases (show w=m ∨ w=m+1 by omega) with rfl|rfl
    · exact h₀ g
    exact h₁ g

theorem Law.no_two (p : Law t t 1 a) (l : 0 ≤ m) (h : Hole a m) : ¬ Hole a (m+1) := by
  have := p.left
  by_cases z : m=0
  · rw [z,zero_add]
    exact fun u => u p.one
  intro g
  have := p.far (by omega) (by omega) h g
  omega

theorem Law.between (p : Law t t 1 a) (l : 0 ≤ z) (r : 0 < j) (u : j < t) :
    ¬ Hole a (t*z+j) := by
  intro m
  have g := mul_nonneg (Int.natCast_nonneg t) l
  have dv := dvd_sub (p.grid (by omega) m) (dvd_mul_right (t:ℤ) z)
  rw [add_sub_cancel_left] at dv
  exact u.not_ge (Int.le_of_dvd r dv)

theorem Law.unitbits (p : Law t t 1 a) (l : 0 ≤ z) (r : 0 ≤ j) (u : j < t) :
    bit a (t*z+j) = (decide (j=0) && bit a (t*z)) ∧
    bit a (t*z+j+1) = (decide (j+1=t) && bit a (t*(z+1))) := by
  constructor <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [bit_eq,Bool.and_eq_true,decide_eq_true_eq]
  · by_cases e : j=0
    · simp [e]
    simp [p.between l (by omega : 0 < j) u,e]
  by_cases e : j+1=t
  · rw [add_assoc,e,mul_add,mul_one]
    simp
  rw [add_assoc]
  simp [p.between l (by omega : 0 < j+1) (by omega),e]

end Greedy.Lag
