module

public import FollowUp.MirrorLaw

/-!
# Certifying all eventual periods and all possible starting points
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

def Repeats (A : ℤ → Prop) (c d : ℤ) := ∀ x, c ≤ x → (A x ↔ A (x+d))

def Primitive (T : ℤ → Prop) (m : ℤ) :=
  ∀ d, 0 < d → d < m → ¬ ∀ u, 0 ≤ u → (T (u%m) ↔ T ((u+d)%m))

/-- The onset is least even among descriptions with a nonminimal period. -/
structure Exact (A : ℤ → Prop) (b m : ℤ) (T : ℤ → Prop) : Prop where
  pos : 0 < m
  tail : ∀ x, b ≤ x → (A x ↔ T (x%m))
  periods : ∀ c d, 0 < d → (Repeats A c d ↔ b ≤ c ∧ m ∣ d)

variable {A T : ℤ → Prop} {b c d m : ℤ}

theorem forced_period (hm : 0 < m) (prim : Primitive T m)
    (tail : ∀ x, b ≤ x → (A x ↔ T (x%m))) (hd : 0 < d) (h : Repeats A c d) : m ∣ d := by
  apply Int.dvd_of_emod_eq_zero
  by_contra ne
  have h0 := Int.emod_nonneg d hm.ne'
  apply prim (d%m) (by omega) (Int.emod_lt_of_pos _ hm)
  intro u hu
  let k := max (max b c) 0
  have hk : k ≤ k*m := le_mul_of_one_le_right (by dsimp [k]; omega) (by omega)
  have ⟨l,r⟩ : b ≤ u+k*m ∧ c ≤ u+k*m := by dsimp [k] at *; omega
  have e := h (u+k*m) r
  rw [tail _ l,tail _ (by omega),Int.add_mul_emod_self_right,
    show u+k*m+d = u+d+k*m by ring,Int.add_mul_emod_self_right] at e
  rw [Int.add_emod u (d%m),Int.emod_emod,← Int.add_emod u d]
  exact e

theorem exact_from (hm : 0 < m) (prim : Primitive T m)
    (tail : ∀ x, b ≤ x → (A x ↔ T (x%m)))
    (fail : ¬ (A (b-1) ↔ T ((b-1)%m))) : Exact A b m T := by
  refine ⟨hm,tail,?_⟩
  intro c d hd
  have periodic (h : m ∣ d) (u : ℤ) : (u+d)%m = u%m := by
    rw [Int.add_emod,Int.emod_eq_zero_of_dvd h,add_zero,Int.emod_emod]
  constructor
  · intro h
    have div := forced_period hm prim tail hd h
    refine ⟨?_,div⟩
    by_contra! bad
    apply fail
    have e := h (b-1) (by omega)
    rwa [tail (b-1+d) (by omega),periodic div] at e
  rintro ⟨hc,div⟩ x hx
  rw [tail _ (by omega),tail _ (by omega),periodic div]

theorem Exact.congr (e : Exact A b m T) {B : ℤ → Prop}
    (eq : ∀ x, B x ↔ A x) : Exact B b m T := by
  rwa [show B = A from funext fun x => propext (eq x)]

theorem wrap {u : ℤ} (hu : m ≤ u) (h : u < 2*m) : u%m = u-m := by
  calc
    _ = (u-m+m)%m := by rw [sub_add_cancel]
    _ = (u-m)%m := Int.add_emod_right _ _
    _ = _ := Int.emod_eq_of_lt (by omega) (by omega)

end Greedy.Mirror
