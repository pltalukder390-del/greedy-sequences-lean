module

public import Conjectures.Unit.Theorem

/-!
# Binary containment in a finite Pascal triangle

Tri e r k means that 0 ≤ r,k < 2^e and every one-bit of r is also a
one-bit of k. The definition by low digits applies to integer coordinates,
so indices below zero automatically fail the predicate.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Pascal

def Tri : ℕ → ℤ → ℤ → Prop
  | 0, r, k => r = 0 ∧ k = 0
  | e+1, r, k => r%2 ≤ k%2 ∧ Tri e (r/2) (k/2)

theorem bounds {e : ℕ} {r k : ℤ} (h : Tri e r k) :
    0 ≤ r ∧ r ≤ k ∧ k < (2:ℤ)^e := by
  induction e generalizing r k with
  | zero => rw [Tri] at h; rw [pow_zero]; omega
  | succ e ih =>
    rw [Tri] at h
    have := ih h.2
    rw [pow_succ]
    omega

theorem top {e : ℕ} {k : ℤ} (hl : 0 ≤ k) (hk : k < (2:ℤ)^e) :
    Tri e 0 k := by
  induction e generalizing k with
  | zero => rw [pow_zero] at hk; rw [Tri]; omega
  | succ e ih =>
    rw [pow_succ] at hk
    rw [Tri]
    exact ⟨by omega,ih (by omega) (by omega)⟩

theorem diagonal {e : ℕ} {r : ℤ} (hl : 0 ≤ r) (hr : r < (2:ℤ)^e) :
    Tri e r r := by
  induction e generalizing r with
  | zero => rw [pow_zero] at hr; rw [Tri]; omega
  | succ e ih =>
    rw [pow_succ] at hr
    rw [Tri]
    exact ⟨le_rfl,ih (by omega) (by omega)⟩

theorem edge {e : ℕ} {r : ℤ} (hl : 0 ≤ r) (hr : r < (2:ℤ)^e) :
    Tri e r ((2:ℤ)^e-1) := by
  induction e generalizing r with
  | zero => rw [pow_zero] at hr; rw [Tri,pow_zero]; omega
  | succ e ih =>
    rw [pow_succ] at hr
    rw [Tri,pow_succ,show ((2:ℤ)^e * 2-1)/2 = 2^e-1 by omega]
    exact ⟨by omega,ih (by omega) (by omega)⟩

/-- The next point on a row is exactly as far away as the length
of the occupied vertical run ending here. This is the decisive fact. -/
theorem staircase {e : ℕ} {r k : ℤ} (h : Tri e r k) (hk : k < (2:ℤ)^e-1) :
    ∃ g : ℤ, 0 < g ∧ g ≤ r+1 ∧ k+g < (2:ℤ)^e ∧
      (∀ t : ℤ, 0 < t → t ≤ g → (Tri e r (k+t) ↔ t = g)) ∧
      (∀ t : ℤ, 0 ≤ t → t ≤ g → (Tri e (r-t) k ↔ t < g)) := by
  induction e generalizing r k with
  | zero => rw [Tri] at h; rw [pow_zero] at hk; omega
  | succ e ih =>
    have hr := bounds h
    rw [Tri] at h
    rw [pow_succ] at hk ⊢
    by_cases he : k%2 = 0
    · refine ⟨1,by omega,by omega,by omega,?_,?_⟩
      · intro t ht ht'
        rw [Tri,show (k+t)/2 = k/2 by omega]
        exact iff_of_true ⟨by omega,h.2⟩ (by omega)
      · intro t ht ht'
        rw [Tri]
        by_cases hx : t = 0
        · rw [hx,sub_zero]; exact iff_of_true h (by omega)
        · omega
    obtain ⟨m,hm,hlo,hhi,hrow,hcol⟩ := ih h.2 (by omega)
    let g := 2*m-1+r%2
    refine ⟨g,by unfold g; omega,by unfold g; omega,by unfold g; omega,?_,?_⟩
    · intro t ht ht'
      let u := (t+1)/2
      have hu : 0 < u := by unfold u; omega
      have hu' : u ≤ m := by unfold u g at *; omega
      rw [Tri,show (k+t)/2 = k/2+u by unfold u; omega,hrow u hu hu']
      unfold g u at *
      omega
    · intro t ht ht'
      let u := r/2-(r-t)/2
      have hu : 0 ≤ u := by unfold u; omega
      have hu' : u ≤ m := by unfold u g at *; omega
      rw [Tri,show (r-t)/2 = r/2-u by unfold u; omega,hcol u hu hu']
      unfold g u at *
      omega

end Greedy.Pascal
