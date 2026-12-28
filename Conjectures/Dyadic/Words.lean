module

public import Conjectures.Greedy.Model

/-!
# A calculus for finite gap words

Positions are measured from the term at the start of the word, in integer
coordinates. An entry g skips the open interval (0,g) and, for coefficients
(1-P,P), places a forbidden point at P*g. We keep the support of these points,
which correctly handles coincidences.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Dyadic

abbrev Word := List ℤ

def rep (w : Word) : ℕ → Word
  | 0 => []
  | n+1 => w ++ rep w n

@[simp] theorem sum_rep (w : Word) (n : ℕ) : (rep w n).sum = (n : ℤ) * w.sum := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep, List.sum_append, ih, Nat.cast_succ]; ring

@[simp] theorem len_rep (w : Word) (n : ℕ) : (rep w n).length = n * w.length := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep, List.length_append, ih]; ring

@[simp] theorem count_rep (g : ℤ) (w : Word) (n : ℕ) :
    (rep w n).count g = n * w.count g := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep, List.count_append, ih]; ring

theorem mem_rep {g : ℤ} {w : Word} {n : ℕ} (h : g ∈ rep w n) : g ∈ w := by
  induction n with
  | zero => simp [rep] at h
  | succ n ih =>
    rw [rep, List.mem_append] at h
    exact h.elim id ih

theorem get_rep {w : Word} {n i : ℕ} (hw : 0 < w.length) (hi : i < (rep w n).length) :
    (rep w n)[i] = w[i % w.length]'(Nat.mod_lt _ hw) := by
  induction n generalizing i with
  | zero => simp [rep] at hi
  | succ n ih =>
    simp only [rep] at hi ⊢
    by_cases h : i < w.length
    · rw [List.getElem_append_left h]
      simp [Nat.mod_eq_of_lt h]
    · rw [List.getElem_append_right (by omega : w.length ≤ i)]
      rw [ih]
      simp only [← Nat.mod_eq_sub_mod (by omega : i ≥ w.length)]

/-- n copies of a set of offsets A, with consecutive origins separated by b. -/
def tiles (n b : ℤ) (A : ℤ → Prop) (x : ℤ) : Prop :=
  ∃ i : ℤ, 0 ≤ i ∧ i < n ∧ A (x-i*b)

theorem tiles_add {n m : ℤ} (hn : 0 ≤ n) (hm : 0 ≤ m) (b : ℤ)
    (A : ℤ → Prop) (x : ℤ) :
    tiles (n+m) b A x ↔ tiles n b A x ∨ tiles m b A (x-n*b) := by
  constructor
  · rintro ⟨i,hi,hi',h⟩
    by_cases h' : i < n
    · exact Or.inl ⟨i,hi,h',h⟩
    · refine Or.inr ⟨i-n,by omega,by omega,?_⟩
      convert h using 1
      ring
  · rintro (⟨i,hi,hi',h⟩ | ⟨i,hi,hi',h⟩)
    · exact ⟨i,hi,by omega,h⟩
    · refine ⟨n+i,by omega,by omega,?_⟩
      convert h using 1
      ring

@[simp] theorem tiles_one (b : ℤ) (A : ℤ → Prop) (x : ℤ) : tiles 1 b A x ↔ A x := by
  constructor
  · rintro ⟨i,hi,hi',h⟩
    simpa [show i = 0 by omega] using h
  · exact fun h => ⟨0, by decide, by decide, by simpa⟩

theorem tiles_or (n b : ℤ) (A D : ℤ → Prop) (x : ℤ) :
    tiles n b (fun y => A y ∨ D y) x ↔ tiles n b A x ∨ tiles n b D x := by
  constructor
  · rintro ⟨i,h,h',ha | hd⟩
    · exact Or.inl ⟨i,h,h',ha⟩
    · exact Or.inr ⟨i,h,h',hd⟩
  · rintro (⟨i,h,h',ha⟩ | ⟨i,h,h',hd⟩)
    · exact ⟨i,h,h',Or.inl ha⟩
    · exact ⟨i,h,h',Or.inr hd⟩

theorem tiles_shift (n b : ℤ) (A : ℤ → Prop) (d x : ℤ) :
    tiles n b (fun y => A (y-d)) x ↔ tiles n b A (x-d) := by
  unfold tiles
  simp only [sub_right_comm x _ d]

/-- Mark f w x means some letter g starting at position s satisfies f g (x-s). -/
def Mark (f : ℤ → ℤ → Prop) : Word → ℤ → Prop
  | [], _ => False
  | g :: w, x => f g x ∨ Mark f w (x-g)

abbrev Skip := Mark (fun g x => 0 < x ∧ x < g)
abbrev Hit (P : ℤ) := Mark (fun g x => x = P*g)

theorem mark_append (f : ℤ → ℤ → Prop) (u v : Word) (x : ℤ) :
    Mark f (u ++ v) x ↔ Mark f u x ∨ Mark f v (x-u.sum) := by
  induction u generalizing x with
  | nil => simp [Mark]
  | cons g u ih =>
    simp only [List.cons_append, Mark, ih, List.sum_cons, or_assoc, sub_add_eq_sub_sub]

theorem mark_rep (f : ℤ → ℤ → Prop) (w : Word) (n : ℕ) (x : ℤ) :
    Mark f (rep w n) x ↔ tiles n w.sum (Mark f w) x := by
  induction n generalizing x with
  | zero =>
    simp only [rep, Mark, Nat.cast_zero, tiles]
    exact iff_of_false id (fun ⟨_,_,_,_⟩ => by omega)
  | succ n ih =>
    rw [rep, mark_append, ih, Nat.cast_succ, add_comm (n : ℤ),
      tiles_add (by decide : (0:ℤ) ≤ 1) (Int.natCast_nonneg _), tiles_one, one_mul]

theorem mark_iff (f : ℤ → ℤ → Prop) (w : Word) (x : ℤ) :
    Mark f w x ↔ ∃ i : ℕ, ∃ hi : i < w.length, f w[i] (x - (w.take i).sum) := by
  induction w generalizing x with
  | nil => simp [Mark]
  | cons g w ih =>
    rw [Mark, ih]
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨0,by simp,by simpa⟩
      · refine ⟨i+1,by simpa using hi,?_⟩
        simpa [sub_add_eq_sub_sub] using h
    · rintro ⟨_ | i,hi,h⟩
      · exact Or.inl (by simpa using h)
      · exact Or.inr ⟨i,by simpa using hi,by simpa [sub_add_eq_sub_sub] using h⟩

/-- Conservation of forbidden positions, including points beyond the end of a word.
All predicates are relative to their own origins. -/
def Balance (P : ℤ) (w : Word) (I O : ℤ → Prop) : Prop :=
  ∀ x, I x ∨ Hit P w x ↔ Skip w x ∨ O (x-w.sum)

theorem Balance.append {P : ℤ} {u v : Word} {I J O : ℤ → Prop}
    (hu : Balance P u I J) (hv : Balance P v J O) : Balance P (u ++ v) I O := by
  intro x
  unfold Hit Skip
  rw [mark_append, mark_append, List.sum_append, sub_add_eq_sub_sub, ← or_assoc,
      hu x, or_assoc, hv (x-u.sum), or_assoc]

end Greedy.Dyadic
