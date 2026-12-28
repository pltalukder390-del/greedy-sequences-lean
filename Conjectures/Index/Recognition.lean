module

public import Conjectures.Index.Model

/-!
# The binary machine recognizes the exact greedy set

The proof is by strong induction on the value z. An earlier gap of
length at least four would contradict the three-letter test. The test
for a candidate image of the form then reads only positions below z.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Index

variable {a : ℕ → ℤ} {z : ℕ}

theorem next_le (h : form.Run a) {i : ℕ} {v : ℤ}
    (larger : a i < v) (sel : Occurs a v) : a (i+1) ≤ v := by
  obtain ⟨j,rfl⟩ := sel
  exact h.inc.monotone (show i+1 ≤ j from h.inc.lt_iff_lt.mp larger)

def Before (a : ℕ → ℤ) (z : ℕ) : Prop := ∀ j < z, bit j = true ↔ Occurs a j

theorem gap_before (h : form.Run a) (ih : Before a z) (i : ℕ) (hi : a (i+1) < z) :
    a (i+1) - a i ≤ 3 := by
  by_contra! large
  have := h.pos i
  have no (j : ℕ) (low : a i < j) (up : (j:ℤ) < a (i+1)) : ¬ bit j = true :=
    fun sel => up.not_ge (next_le h low ((ih j (by omega)).mp sel))
  rcases (rule ((a i).toNat+1)).1 with b|b|b
  all_goals exact no _ (by omega) (by omega) b

theorem bounds_before (h : form.Run a) (ih : Before a z) {i : ℕ}
    (hi : form.value a i = z) :
    2*a i+5 ≤ z ∧ (z:ℤ) ≤ 2*a i+15 := by
  have hp := past h i
  have := h.inc (show i < i+1 by omega)
  have := h.inc (show i+1 < i+2 by omega)
  have := h.inc (show i+2 < i+3 by omega)
  have := gap_before h ih i (by omega)
  have : a (i+2) - a (i+1) ≤ 3 := gap_before h ih (i+1) (show a (i+2) < z by omega)
  have : a (i+3) - a (i+2) ≤ 3 := gap_before h ih (i+2) (show a (i+3) < z by omega)
  rw [value] at hi
  omega

theorem next_term (h : form.Run a) {x u i : ℕ} (hi : a i = ↑(x+u))
    (ih : Before a z) (hu : x+u+3 < z) :
    a (i+1) = ↑(x+advance (fun j => bit (x+j)) u) := by
  have lt := h.inc (show i < i+1 by omega)
  have t1 := ih (x+(u+1)) (by omega)
  have t2 := ih (x+(u+2)) (by omega)
  have t3 := ih (x+(u+3)) (by omega)
  rw [advance]
  split
  next b =>
    have := next_le h (i := i) (by omega) (t1.mp b)
    omega
  next b =>
    have low : ↑(x+(u+1)) < a (i+1) := by
      by_contra! bad
      exact b (t1.mpr ⟨i+1,by omega⟩)
    split
    next bb =>
      have := next_le h (i := i) (by omega) (t2.mp bb)
      omega
    next bb =>
      have mid : ↑(x+(u+2)) < a (i+1) := by
        by_contra! bad
        exact bb (t2.mpr ⟨i+1,by omega⟩)
      have third := (rule (x+(u+1))).1
      rw [show x+(u+1)+1=x+(u+2) by omega,show x+(u+1)+2=x+(u+3) by omega] at third
      have := next_le h (i := i) (by omega)
        (t3.mp ((third.resolve_left b).resolve_left bb))
      omega

theorem walk_terms (h : form.Run a) (ih : Before a z)
    {i x y : ℕ} (hx : x+14 < z) (hy : y < 6) (hi : a i = ↑(x+y))
    (n : ℕ) (hn : n ≤ 3) : a (i+n) = ↑(x+walk (fun j => bit (x+j)) y n) := by
  induction n with
  | zero => exact hi
  | succ n ind =>
    have := walk_bounds (fun j => bit (x+j)) y n
    rw [← Nat.add_assoc,walk]
    exact next_term h (ind (by omega)) ih (by omega)

theorem image_eq (h : form.Run a) (ih : Before a z)
    {i x y : ℕ} (hx : x+14 < z) (hy : y < 6) (hi : a i = ↑(x+y)) :
    form.value a i = 2*(x:ℤ)+imageAt (fun j => bit (x+j)) y := by
  have lt := h.inc (show i+1 < i+2 by omega)
  have one := walk_terms h ih hx hy hi 1 (by decide)
  have two := walk_terms h ih hx hy hi 2 (by decide)
  have three := walk_terms h ih hx hy hi 3 (by decide)
  rw [value,image_walk]
  omega

theorem represented (h : form.Run a) (ih : Before a z)
    {x r : ℕ} (hr : r < 2) (hx : z = 2*x+15+r) :
    hit (fun j => bit (x+j)) (15+r) = true ↔ ∃ i, form.value a i = z := by
  rw [hit_iff]
  constructor
  · rintro ⟨y,hy,sel,eq⟩
    obtain ⟨i,hi⟩ := (ih (x+y) (by omega)).mp sel
    refine ⟨i,?_⟩
    rw [image_eq h ih (by omega) hy hi,eq]
    omega
  rintro ⟨i,hi⟩
  have := bounds_before h ih hi
  obtain ⟨y,hy,hey⟩ : ∃ y : ℕ, y < 6 ∧ a i = ↑(x+y) := by
    exact ⟨(a i-x).toNat,by omega,by omega⟩
  refine ⟨y,hy,(ih (x+y) (by omega)).mpr ⟨i,hey⟩,?_⟩
  rw [image_eq h ih (by omega) hy hey] at hi
  omega

theorem correct (h : form.Run a) (z : ℕ) : bit z = true ↔ Occurs a z := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    by_cases early : z < 15
    · exact seed h z early
    let x := (z-15)/2
    let r := (z-15)%2
    have hr : r < 2 := by unfold r; omega
    have hx : z = 2*x+15+r := by unfold x r; omega
    have law := (rule x).2 r hr
    rw [← hx] at law
    apply not_iff_not.mp
    rw [missing h (by omega),← represented h ih hr hx,← law]
    simp

theorem recognizes (h : form.Run a) (ds : List (Fin 2)) :
    ds ∈ machine.accepts ↔ Occurs a (readDigits ds) := by
  rw [DFA.mem_accepts,eval]
  exact correct h _

theorem gap (h : form.Run a) (i : ℕ) : a (i+1) - a i ≤ 3 :=
  gap_before h (z := (a (i+1)).toNat+1) (fun j _ => correct h j) i (by omega)

end Greedy.Index
