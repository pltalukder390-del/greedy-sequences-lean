module

public import FollowUp.WeightedTests

/-!
# Two-sided solutions for a pair of nonnegative forms

The gap bound follows from spacing of the two output streams.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Weighted
open Several Thirds Successive

structure Line (F G : Form) (b : ℤ → ℤ) : Prop where
  inc : StrictMono b
  avoid : ∀ i j, At F b i ≠ b j
  avoid' : ∀ i j, At G b i ≠ b j
  cover : ∀ x, ¬ Selected b x → Produces F b x ∨ Produces G b x

variable {a : ℕ → ℤ} {b : ℤ → ℤ} {F G : Form} {i j x y : ℤ}

theorem separated (p : Rule F) (inc : StrictMono b) (lt : i < j) :
    At F b i + F.slope ≤ At F b j := by
  have h := score_mono (v := fun k : ℕ => b (i+k)+1) (w := fun k : ℕ => b (j+k))
    p (fun k _ => inc (show i+k < j+k by omega))
  rw [score_add,score_const,mul_one] at h
  exact h

theorem increasing (p : Rule F) (inc : StrictMono b) : StrictMono (At F b) := by
  intro i j lt
  have := separated p inc lt
  have := p.large
  omega

theorem distance (p : Rule F) (inc : StrictMono b) (u : Produces F b x)
    (v : Produces F b y) (lt : x < y) : x+F.slope ≤ y := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := v
  exact separated p inc ((increasing p inc).lt_iff_lt.mp lt)

theorem close_int (p : Rule F) (inc : StrictMono b) (u : Produces F b x)
    (v : Produces F b y) (lo : -F.slope < x-y) (hi : x-y < F.slope) : x=y := by
  rcases lt_trichotomy x y with t|t|t
  · have := distance p inc u v t
    omega
  · exact t
  have := distance p inc v u t
  omega

theorem close_nat (p : Rule F) (inc : StrictMono a) (u : Output F a x)
    (v : Output F a y) (lo : -F.slope < x-y) (hi : x-y < F.slope) : x=y := by
  rcases lt_trichotomy x y with t|t|t
  · have := p.distance inc u v t
    omega
  · exact t
  have := p.distance inc v u t
  omega

theorem Line.gap (q : Line F G b) (p : Test F G) (i : ℤ) : b (i+1) ≤ b i+3 := by
  by_contra! large
  have hole (x : ℤ) (lo : b i < x) (hi : x < b (i+1)) :
      Produces F b x ∨ Produces G b x := by
    apply q.cover
    rintro ⟨j,rfl⟩
    have := q.inc.lt_iff_lt.mp lo
    have := q.inc.lt_iff_lt.mp hi
    omega
  have a := hole (b i+1) (by omega) (by omega)
  have z := hole (b i+2) (by omega) (by omega)
  have w := hole (b i+3) (by omega) (by omega)
  have := p.slopes
  rcases a with h|h
  · have t := z.resolve_left (fun y => by have := distance p.f q.inc h y (by omega); omega)
    have u := w.resolve_left (fun y => by have := distance p.f q.inc h y (by omega); omega)
    have := distance p.g q.inc t u (by omega)
    omega
  have t := z.resolve_right (fun y => by have := distance p.g q.inc h y (by omega); omega)
  have u := w.resolve_right (fun y => by have := distance p.g q.inc h y (by omega); omega)
  have := distance p.f q.inc t u (by omega)
  omega

end Greedy.Weighted
