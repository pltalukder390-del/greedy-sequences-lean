module

public import Conjectures.Dyadic.Words

/-!
# One row of the conjectured word

A row of mesh h and multiplicity q has h*q = P+1 and span 2*P-1.
It consumes the notches at multiples of h minus one. Its long jumps
emit exactly the extra notches needed when the mesh is halved.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Dyadic

def comb (w : Word) (g : ℤ) (q : ℕ) : Word :=
  rep (w ++ [g]) (q-1) ++ w

def ones (h : ℕ) : Word := rep [1] (h-2)

def row (h q : ℕ) : Word := comb (ones h) 2 q ++ comb [(h : ℤ)-1] 1 q

private theorem rotate (u v : Word) (n : ℕ) :
    rep (u ++ v) n ++ u = u ++ rep (v ++ u) n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep, rep, List.append_assoc, ih]; simp [List.append_assoc]

/-- This is U in the literal order of the original formula. -/
theorem row_eq (h q : ℕ) :
    row h q = rep (ones h ++ [2]) (q-1) ++ ones h ++ [(h : ℤ)-1] ++
      rep [1,(h : ℤ)-1] (q-1) := by
  unfold row comb
  rw [rotate [(h : ℤ)-1] [1], List.append_assoc _ [(h : ℤ)-1]]
  rfl

theorem sum_ones {h : ℕ} (hh : 2 ≤ h) : (ones h).sum = (h : ℤ)-2 := by
  simp [ones, Nat.cast_sub hh]

theorem sum_comb {q : ℕ} (hq : 1 ≤ q) (w : Word) (g : ℤ) :
    (comb w g q).sum = (q : ℤ) * (w.sum+g) - g := by
  simp [comb, Nat.cast_sub hq]
  ring

variable {h q : ℕ} {P : ℤ}

theorem row_sum (hh : 2 ≤ h) (hq : 1 ≤ q) (hp : (h : ℤ)*q = P+1) :
    (row h q).sum = 2*P-1 := by
  rw [row, List.sum_append, sum_comb hq, sum_comb hq, sum_ones hh]
  simp only [List.sum_cons, List.sum_nil]
  linarith

theorem row_len (hh : 2 ≤ h) (hq : 1 ≤ q) (hp : (h : ℤ)*q = P+1) :
    ((row h q).length : ℤ) = P - 1 + q := by
  simp [row, comb, ones, Nat.cast_sub hq, Nat.cast_sub hh]
  linarith

theorem row_pos (hh : 2 ≤ h) {g : ℤ} (hg : g ∈ row h q) : 0 < g := by
  have hcomb {w : Word} {b : ℤ} (hm : g ∈ comb w b q) : g ∈ w ∨ g = b := by
    rcases List.mem_append.mp hm with hr | hw
    · simpa using mem_rep hr
    · exact .inl hw
  have ho : g ∈ ones h → g = 1 := fun h' => by simpa using mem_rep h'
  rcases List.mem_append.mp hg with ha | hb
  · rcases hcomb ha with hw | rfl
    · rw [ho hw]; decide
    · decide
  · have h' := hcomb hb
    rw [List.mem_singleton] at h'
    omega

private theorem mark_comb (hq : 1 ≤ q) (w : Word) (g : ℤ) (f : ℤ → ℤ → Prop) (x : ℤ) :
    Mark f (comb w g q) x ↔
      tiles q (w.sum+g) (Mark f w) x ∨
      tiles ((q : ℤ)-1) (w.sum+g) (f g) (x-w.sum) := by
  have split : tiles q (w.sum+g) (Mark f w) x ↔
      tiles ((q : ℤ)-1) (w.sum+g) (Mark f w) x ∨ Mark f w (x-((q : ℤ)-1)*(w.sum+g)) := by
    simpa using tiles_add (show 0 ≤ (q : ℤ)-1 by omega)
      (show (0:ℤ) ≤ 1 by decide) (w.sum+g) (Mark f w) x
  have one : Mark f (w ++ [g]) = fun y => Mark f w y ∨ f g (y-w.sum) := by
    funext y
    simp [mark_append, Mark]
  rw [comb, mark_append, mark_rep, one, sum_rep, List.sum_append, Nat.cast_sub hq,
    tiles_or, tiles_shift, split]
  simp only [Nat.cast_one, List.sum_cons, List.sum_nil, add_zero]
  exact or_right_comm

private theorem mark_row (hh : 2 ≤ h) (hq : 1 ≤ q) (hp : (h : ℤ)*q = P+1)
    (f : ℤ → ℤ → Prop) (x : ℤ) :
    Mark f (row h q) x ↔
      (tiles q h (Mark f (ones h)) x ∨ tiles ((q : ℤ)-1) h (f 2) (x-((h : ℤ)-2))) ∨
      (tiles q h (f ((h : ℤ)-1)) (x-(P-1)) ∨
        tiles ((q : ℤ)-1) h (f 1) (x-(P-1)-((h : ℤ)-1))) := by
  rw [row, mark_append, mark_comb hq, mark_comb hq, sum_comb hq, sum_ones hh]
  have mul : (q : ℤ)*h - 2 = P-1 := by linarith
  simp [Mark, mul]

/-- Offsets h-1, 2h-1, ..., (q-1)h-1 in a single row. -/
def notches (h q : ℤ) := tiles (q-1) h (fun y => y = h-1)

/-- Each of the q intervals has h-2 positions. -/
def bands (P h q : ℤ) := tiles q h (fun y => P ≤ y ∧ y < P+h-2)

/-- The odd multiples of m minus one. -/
def extra (m q : ℤ) := tiles q (2*m) (fun y => y = m-1)

private theorem skip_ones (h : ℕ) (x : ℤ) : ¬ Skip (ones h) x := by
  rw [ones, Skip, mark_rep]
  rintro ⟨i,_,_,hi⟩
  simp [Mark] at hi
  omega

private theorem hit_ones (hh : 2 ≤ h) (P x : ℤ) :
    Hit P (ones h) x ↔ P ≤ x ∧ x < P+(h : ℤ)-2 := by
  rw [ones, Hit, mark_rep]
  simp [tiles, Mark, Nat.cast_sub hh]
  constructor
  · rintro ⟨i,_,_,_⟩; omega
  · intro hx; exact ⟨x-P,by omega,by omega,by omega⟩

/-- The skipped positions are precisely the two specified sets. -/
theorem skip_row (hh : 2 ≤ h) (hq : 1 ≤ q) (hp : (h : ℤ)*q = P+1) (x : ℤ) :
    Skip (row h q) x ↔ notches h q x ∨ bands P h q x := by
  rw [Skip, mark_row hh hq hp]
  unfold notches bands tiles
  constructor
  · rintro ((⟨i,_,_,hi⟩ | ⟨i,hi,hi',h1,h2⟩) | (⟨i,hi,hi',h1,h2⟩ | ⟨i,_,_,h1,h2⟩))
    · exact (skip_ones h _ hi).elim
    · exact .inl ⟨i,hi,hi',by omega⟩
    · exact .inr ⟨i,hi,hi',by omega,by omega⟩
    · omega
  · rintro (⟨i,hi,hi',h1⟩ | ⟨i,hi,hi',h1,h2⟩)
    · exact .inl (.inr ⟨i,hi,hi',by omega,by omega⟩)
    · exact .inr (.inl ⟨i,hi,hi',by omega,by omega⟩)

/-- Emissions from a row. The last term lands m rows ahead, with h = 2m. -/
theorem hit_row (hh : 2 ≤ h) (hq : 1 ≤ q) (hp : (h : ℤ)*q = P+1)
    {m : ℤ} (hm : (h : ℤ) = 2*m) (x : ℤ) :
    Hit P (row h q) x ↔ bands P h q x ∨ notches h q (x-(2*P-1)) ∨
      extra m q (x-m*(2*P-1)) := by
  rw [Hit, mark_row hh hq hp]
  unfold notches bands extra tiles
  have hp' : P * ((h : ℤ)-1) = m*(2*P-1) - P + m := by rw [hm]; ring
  have mul (i : ℤ) : i*(h : ℤ) = i*(2*m) := by rw [hm]
  constructor
  · rintro ((⟨i,hi,hi',h1⟩ | ⟨i,hi,hi',h1⟩) | (⟨i,hi,hi',h1⟩ | ⟨i,hi,hi',h1⟩))
    · exact .inl ⟨i,hi,hi',(hit_ones hh _ _).mp h1⟩
    · exact .inr (.inl ⟨i,hi,hi',by omega⟩)
    · rw [hp'] at h1
      exact .inr (.inr ⟨i,hi,hi',by rw [← mul]; omega⟩)
    · rw [mul_one] at h1
      exact .inr (.inl ⟨i,hi,hi',by omega⟩)
  · rintro (⟨i,hi,hi',h1⟩ | ⟨i,hi,hi',h1⟩ | ⟨i,hi,hi',h1⟩)
    · exact .inl (.inl ⟨i,hi,hi',(hit_ones hh _ _).mpr h1⟩)
    · exact .inl (.inr ⟨i,hi,hi',by omega⟩)
    · rw [← mul] at h1
      exact .inr (.inl ⟨i,hi,hi',by rw [hp']; omega⟩)

end Greedy.Dyadic
