module

public import FollowUp.ManyModel

/-!
# Dyadic exclusion lengths for separated value sequences
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spacing
open Finset Several Many

def scale (L : List Form) : ℤ := 2^L.length

def Admissible : List Form → Prop
  | [] => True
  | F :: L => Positive F ∧ scale L < F.slope ∧ Admissible L

def Marked (L : List Form) (a : ℕ → ℤ) (x : ℤ) : Prop := ∃ F ∈ L, Output F a x

def Filled (L : List Form) (a : ℕ → ℤ) (x y : ℤ) : Prop :=
  ∀ z, x < z → z < y → Marked L a z

variable {F : Form} {L : List Form} {a : ℕ → ℤ} {x y z : ℤ}

theorem scale_pos (L : List Form) : 0 < scale L := by unfold scale; positivity

theorem scale_cons (F : Form) (L : List Form) : scale (F::L) = 2*scale L := by
  simp [scale,pow_succ,mul_comm]

theorem Admissible.positive (h : Admissible L) : ∀ F ∈ L, Positive F := by
  induction L with
  | nil => simp
  | cons f L ih =>
    rw [Admissible] at h
    intro F m
    rcases List.mem_cons.mp m with rfl|e
    · exact h.1
    exact ih h.2.2 _ e

theorem separation (p : Positive F) (inc : StrictMono a)
    (u : Output F a x) (v : Output F a y) (l : x < y) : x+F.slope ≤ y := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := v
  apply Coincidence.stride p inc
  rcases lt_trichotomy i j with h|rfl|h
  · exact h
  · omega
  have := Mixed.separated p inc h
  omega

theorem marked_cons : Marked (F::L) a z ↔ Output F a z ∨ Marked L a z := by
  simp [Marked]

theorem Filled.sub (m : Filled L a x y) {b c : ℤ} (l : x ≤ b) (r : c ≤ y) :
    Filled L a b c :=
  fun z u v => m z (l.trans_lt u) (v.trans_le r)

/-- The first block of scale L contains an F-mark. The block immediately
after that mark cannot contain another F-mark. -/
theorem width (h : Admissible L) (inc : StrictMono a) (full : Filled L a x y) :
    y-x ≤ scale L := by
  induction L generalizing x y with
  | nil =>
    by_contra! bad
    have : scale [] = 1 := rfl
    obtain ⟨f,m,_⟩ := full (x+1) (by omega) (by omega)
    simp at m
  | cons f L ih =>
    rw [Admissible] at h
    obtain ⟨p,g,q⟩ := h
    rw [scale_cons]
    have u := scale_pos L
    by_contra! big
    have first : ∃ t, x < t ∧ t ≤ x+scale L ∧ Output f a t := by
      by_contra! none
      have b : Filled L a x (x+scale L+1) := by
        intro z l r
        exact (marked_cons.mp (full z l (by omega))).resolve_left (none z l (by omega))
      have := ih q b
      omega
    obtain ⟨t,lo,hi,v⟩ := first
    have b : Filled L a t (t+scale L+1) := by
      intro z l r
      apply (marked_cons.mp (full z (by omega) (by omega))).resolve_left
      intro w
      have := separation p inc v w l
      omega
    have := ih q b
    omega

end Greedy.Spacing
