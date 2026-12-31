module

public import FollowUp.CoincidenceResult
public import FollowUp.MixedExist

/-!
# What the first twelve integer positions reveal
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Twelve
open Finset Several Mirror Coincidence

/-- Actual support on the positive integer positions through the given bound. -/
def Seen (a : ℕ → ℤ) (x y z bound : ℤ) : Prop :=
  ∀ n : ℤ, 0 < n → n ≤ bound →
    (Occurs a n ↔ n = 1 ∨ n = 2 ∨ n = x ∨ n = y ∨ n = z ∨ n = 11)

abbrev View (a : ℕ → ℤ) (x y z : ℤ) := Seen a x y z 12

def Two (P : Form) (f l : ℤ) := P.d = 1 ∧ P.c 0 = f ∧ P.last = l

/-- Six accepted terms and their immediate consequence for the next term. -/
structure Head (a : ℕ → ℤ) (x y z : ℤ) : Prop where
  a0 : a 0 = 1
  a1 : a 1 = 2
  a2 : a 2 = x
  a3 : a 3 = y
  a4 : a 4 = z
  a5 : a 5 = 11
  last : 11 < a 6

abbrev Eight (a : ℕ → ℤ) := Head a 3 6 7
abbrev Nine (a : ℕ → ℤ) := Head a 4 7 8

def LagTwo (P : Form) := P.d = 2 ∧ P.c 0 = 1 ∧ P.c 1 = 0 ∧ P.last = 1

variable {a : ℕ → ℤ} {P Q : Form} {x y z c : ℤ} {i : ℕ} {hc : 0 < c}

theorem next_point (inc : StrictMono a) (present : Occurs a z) (lo : a i < z)
    (holes : ∀ t, a i < t → t < z → ¬Occurs a t) : a (i+1) = z := by
  obtain ⟨j,rfl⟩ := present
  have := inc.lt_iff_lt.mp lo
  have u := inc.monotone (show i+1 ≤ j by omega)
  have l := inc (show i < i+1 by omega)
  exact le_antisymm u (le_of_not_gt fun h => holes _ l h ⟨_,rfl⟩)

theorem read_head (r : Several.Run P Q a) (ord : 2 < x ∧ x < y ∧ y < z ∧ z < 11)
    {u : ℤ} (hu : 11 ≤ u) (v : Seen a x y z u) : Head a x y z := by
  have a0 := r.first
  have a1 : a 1 = 2 := by
    apply next_point r.inc ((v _ (by omega) (by omega)).mpr (by omega)) (by omega)
    intro t l h; omega
  have a2 : a 2 = x := by
    apply next_point r.inc ((v _ (by omega) (by omega)).mpr (by omega)) (by omega)
    intro t l h; rw [v t (by omega) (by omega)]; omega
  have a3 : a 3 = y := by
    apply next_point r.inc ((v _ (by omega) (by omega)).mpr (by omega)) (by omega)
    intro t l h; rw [v t (by omega) (by omega)]; omega
  have a4 : a 4 = z := by
    apply next_point r.inc ((v _ (by omega) (by omega)).mpr (by omega)) (by omega)
    intro t l h; rw [v t (by omega) (by omega)]; omega
  have a5 : a 5 = 11 := by
    apply next_point r.inc ((v _ (by omega) (by omega)).mpr (by omega)) (by omega)
    intro t l h; rw [v t (by omega) (by omega)]; omega
  have lt := r.inc (show 5 < 6 by omega)
  exact ⟨a0,a1,a2,a3,a4,a5,by omega⟩

theorem leaves_out (r : Several.Run P Q a) (ord : 2 < x ∧ x < y ∧ y < z ∧ z < 11)
    (v : View a x y z) : 12 < a 6 := by
  have l := (read_head r ord (by decide) v).last
  by_contra! fail
  have := (v (a 6) (r.pos _) fail).mp ⟨6,rfl⟩
  omega

theorem before (inc : StrictMono a) (up : x < a i) (lo : a (i-1) < x)
    (hi : 0 < i) : ¬ Occurs a x := by
  rintro ⟨j,rfl⟩
  have := inc.lt_iff_lt.mp up
  have := inc.lt_iff_lt.mp lo
  omega

/-- If the backward value misses, the positive rule must supply the mark. -/
theorem back_mark (p : Positive P) (r : Several.Run P (back c hc) a)
    (i : ℕ) (l : a i < z) (u : z < a (i+1))
    (no : ¬Occurs a (a i-c*(z-a i))) : ∃ j, P.value a j = z := by
  by_contra! none
  apply u.not_ge
  apply r.least i z l
  · exact ((positive_forward p).allowed r.inc r.pos l).mpr fun j _ => none j
  apply (short (F := back c hc) rfl _ _ _).mpr
  refine ⟨?_,?_,?_⟩
  · intro j lt
    rw [back_value]
    have := mul_pos hc (sub_pos.mpr (r.inc (show j < j+1 by omega)))
    have := r.inc lt
    omega
  · rw [back_trial]
    have := mul_pos hc (sub_pos.mpr l)
    omega
  intro j _ e
  rw [back_trial] at e
  exact no ⟨_,e.symm⟩

theorem above_ends (p : Positive P) (r : Several.Run P Q a) (j : ℕ) :
    a j + a (j+P.d) ≤ P.value a j := by
  rw [Form.value,p.split]
  have mid : 0 ≤ ∑ t ∈ Positive.others P, P.c t * a (j+t) :=
    sum_nonneg fun t ht => mul_nonneg (p.nonneg _ (Positive.member ht).2) (r.pos _).le
  have := le_mul_of_one_le_left (r.pos j).le (show 1 ≤ P.c 0 from p.first)
  have := le_mul_of_one_le_left (r.pos (j+P.d)).le (show 1 ≤ P.last from p.last)
  omega

end Greedy.Twelve
