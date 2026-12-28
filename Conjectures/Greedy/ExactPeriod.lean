module

public import Conjectures.Greedy.Model

/-!
# Recognizing least gap periods by a unique marker
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy

/-- First-index convention: a 0 = 1. The gap at index L-1 ends
the first period. Its length p occurs exactly once in that period. -/
def ExactPeriod (a : ℕ → ℤ) (p : ℤ) (L : ℕ) (V : ℤ) : Prop :=
  0 < L ∧
  (∀ i, a (i+L) = a i+V) ∧
  (∀ i, a (i+L+1)-a (i+L) = a (i+1)-a i) ∧
  (∀ i < L, a (i+1)-a i = p ↔ i+1 = L) ∧
  ∀ l : ℕ, (∀ i, a (i+l+1)-a (i+l) = a (i+1)-a i) → L ∣ l

theorem divides_of_marker {a : ℕ → ℤ} {L : ℕ} {p : ℤ} (hp : 0 < L)
    (rep : ∀ i, a (i+L+1)-a (i+L) = a (i+1)-a i)
    (mark : ∀ i < L, a (i+1)-a i = p ↔ i+1 = L)
    (l : ℕ) (hl : ∀ i, a (i+l+1)-a (i+l) = a (i+1)-a i) : L ∣ l := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases he : l = 0
    · rw [he]
      exact dvd_zero _
    by_cases hge : L ≤ l
    · have hd : L ∣ l-L := by
        apply ih (l-L) (by omega)
        intro i
        have hh := rep (i+(l-L))
        rw [show i+(l-L)+L = i+l by omega] at hh
        exact hh.symm.trans (hl i)
      simpa only [Nat.sub_add_cancel hge] using dvd_add hd (dvd_refl L)
    have hm := (mark (i := L-1) (show L-1 < L by omega)).mpr
      (show L-1+1 = L by omega)
    have h1 := hl (L-1)
    have h2 := rep (l-1)
    rw [show l-1+L = L-1+l by omega] at h2
    have hh := (mark (i := l-1) (show l-1 < L by omega)).mp
      (h2.symm.trans (h1.trans hm))
    change l-1+1 = L at hh
    omega

end Greedy
