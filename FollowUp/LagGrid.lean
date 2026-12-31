module

public import FollowUp.LagCenter

/-!
# Four adjacent multiples suffice to read every local test
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

/-- The two end sites of a half block, and their two outside neighbors. -/
structure Box where
  prev : Bool
  left : Bool
  right : Bool
  next : Bool
  deriving DecidableEq, Repr

structure Band (t : ℕ) (a : ℕ → ℤ) (y : ℤ) (q : Box) : Prop where
  wide : 2 ≤ t
  large : 2*(t:ℤ) ≤ y
  read : ∀ z : ℤ, y-2*t < z → z < y+3*t →
    (Hole a z ↔
      (z=y-t ∧ q.prev=true) ∨ (z=y ∧ q.left=true) ∨
      (z=y+t ∧ q.right=true) ∨ (z=y+2*t ∧ q.next=true))

noncomputable def bit (a : ℕ → ℤ) (x : ℤ) : Bool := by
  classical
  exact decide (Hole a x)

@[simp] theorem bit_eq (a : ℕ → ℤ) (x : ℤ) : bit a x = true ↔ Hole a x := by
  classical
  simp [bit]

variable {a : ℕ → ℤ} {t d : ℕ} {y z r : ℤ} {q : Box}

theorem Law.band (p : Law t t d a) (pt : 2 ≤ t) (ly : 2*(t:ℤ) ≤ y)
    (hy : (t:ℤ) ∣ y) :
    Band t a y ⟨bit a (y-t),bit a y,bit a (y+t),bit a (y+2*t)⟩ := by
  refine ⟨pt,ly,?_⟩
  intro w l u
  simp only [bit_eq]
  constructor
  · intro miss
    obtain ⟨b,f⟩ := dvd_sub (p.grid (by omega : 0 < w) miss) hy
    have h : (0:ℤ)<t := by omega
    have s : (-2:ℤ)<b := (mul_lt_mul_iff_right₀ h).mp (by omega)
    have e : b<3 := (mul_lt_mul_iff_right₀ h).mp (by omega)
    have it : b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases it with rfl|rfl|rfl|rfl <;> try simp only [mul_neg,mul_one,mul_zero] at f
    · exact Or.inl ⟨by omega,by rwa [show y-(t:ℤ)=w by omega]⟩
    · exact Or.inr (Or.inl ⟨by omega,by rwa [show y=w by omega]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by rwa [show y+(t:ℤ)=w by omega]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,by rwa [show y+2*(t:ℤ)=w by omega]⟩))
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩) <;> exact h

theorem Band.some (b : Band t a y q) {l u : ℤ}
    (lo : y-2*t < l) (hi : u < y+3*t) :
    Any a l u ↔
      (l ≤ y-t ∧ y-t ≤ u ∧ q.prev=true) ∨ (l ≤ y ∧ y ≤ u ∧ q.left=true) ∨
      (l ≤ y+t ∧ y+t ≤ u ∧ q.right=true) ∨ (l ≤ y+2*t ∧ y+2*t ≤ u ∧ q.next=true) := by
  constructor
  · rintro ⟨w,h,k,m⟩
    rcases (b.read _ (lo.trans_le h) (k.trans_lt hi)).mp m with
      ⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩
    · exact Or.inl ⟨h,k,g⟩
    · exact Or.inr (Or.inl ⟨h,k,g⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h,k,g⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,k,g⟩))
  · rintro (⟨h,k,g⟩|⟨h,k,g⟩|⟨h,k,g⟩|⟨h,k,g⟩) <;>
      refine ⟨_,h,k,(b.read _ (lo.trans_le h) (k.trans_lt hi)).mpr ?_⟩
    · exact Or.inl ⟨rfl,g⟩
    · exact Or.inr (Or.inl ⟨rfl,g⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,g⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,g⟩))

theorem Band.site (b : Band t a y q) (l : 0 ≤ r) (u : r < t) :
    Hole a (y+r) ↔ q.left=true ∧ r=0 := by
  have := b.wide
  rw [b.read _ (by omega) (by omega)]
  grind

end Greedy.Lag
