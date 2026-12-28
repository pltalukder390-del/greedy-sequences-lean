module

public import Conjectures.Dyadic.Words

/-!
# From a periodic coverage identity to a genuine greedy run

The crucial order check is that a hit strictly inside the gap at index k
must have been produced at an index less than k. It is therefore already
available when the greedy test is performed.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Dyadic

/-- Repetition starting with the very first gap. -/
def letter (w : Word) (i : ℕ) : ℤ :=
  if hw : 0 < w.length then w[i % w.length]'(Nat.mod_lt _ hw) else 0

def offset (w : Word) : ℕ → ℤ
  | 0 => 0
  | i+1 => offset w i + letter w i

def sequence (w : Word) (i : ℕ) : ℤ := 1 + offset w i

def Positive (w : Word) : Prop := ∀ g ∈ w, 0 < g

variable {w : Word} {P : ℤ}

theorem letter_rep (hw : 0 < w.length) {n i : ℕ} (hi : i < (rep w n).length) :
    (rep w n)[i] = letter w i := by
  rw [get_rep hw hi, letter, dite_eq_left hw]

theorem prefix_sum (hw : 0 < w.length) {n i : ℕ} (hi : i ≤ (rep w n).length) :
    ((rep w n).take i).sum = offset w i := by
  induction i with
  | zero => simp [offset]
  | succ i ih =>
    rw [List.take_succ_eq_append_getElem hi, List.sum_append, ih (by omega),
      List.sum_cons, List.sum_nil, add_zero, letter_rep hw hi, offset]

theorem endpoint (hw : 0 < w.length) (n : ℕ) :
    (rep w n).sum = offset w (rep w n).length := by
  simpa only [List.take_length] using prefix_sum hw (le_refl (rep w n).length)

theorem mark_period (hw : 0 < w.length) (n : ℕ) (f : ℤ → ℤ → Prop) (x : ℤ) :
    Mark f (rep w n) x ↔ ∃ i < (rep w n).length, f (letter w i) (x-offset w i) := by
  rw [mark_iff]
  refine exists_congr fun i => ?_
  constructor
  · rintro ⟨hi,h⟩
    rw [letter_rep hw hi, prefix_sum hw hi.le] at h
    exact ⟨hi,h⟩
  · rintro ⟨hi,h⟩
    exact ⟨hi,by rw [letter_rep hw hi, prefix_sum hw hi.le]; exact h⟩

theorem letter_pos (hw : 0 < w.length) (hg : Positive w) (i : ℕ) : 0 < letter w i := by
  rw [letter, dite_eq_left hw]
  exact hg _ (List.getElem_mem _)

theorem increasing (hw : 0 < w.length) (hg : Positive w) : StrictMono (offset w) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [offset]
  exact lt_add_of_pos_right _ (letter_pos hw hg _)

theorem sequence_gap (w : Word) (i : ℕ) :
    sequence w (i+1) - sequence w i = letter w i := by
  simp [sequence, offset]

theorem letter_period (w : Word) (i : ℕ) : letter w (i+w.length) = letter w i := by
  simp [letter, Nat.add_mod_right]

theorem sequence_shift (hw : 0 < w.length) (i : ℕ) :
    sequence w (i+w.length) = sequence w i + w.sum := by
  induction i with
  | zero =>
    have he := endpoint hw 1
    simp at he
    simp [sequence, offset, he]
  | succ i ih =>
    rw [Nat.succ_add, Nat.succ_eq_add_one]
    have h := sequence_gap w (i+w.length)
    rw [letter_period] at h
    have := sequence_gap w i
    omega

/-- The form (1-P,P), with P ≥ 2. -/
def pair (P : ℤ) (hp : 2 ≤ P) : Form :=
  { d := 1, c := fun _ => 1-P, last := P, last_ne := by omega }

theorem pair_trial (hp : 2 ≤ P) (a : ℕ → ℤ) (k : ℕ) (x : ℤ) :
    (pair P hp).trial a k x = a k + P * (x-a k) := by
  simp [pair, Form.trial]
  ring

theorem pair_value (hp : 2 ≤ P) (w : Word) (k : ℕ) :
    (pair P hp).value (sequence w) k = 1 + offset w k + P * letter w k := by
  rw [Form.value, pair_trial]
  change sequence w k + P * (sequence w (k+1) - sequence w k) = _
  rw [sequence_gap]
  rfl

/-- If every term and every skipped position can be tested in a sufficiently
long prefix of repeated copies, that test certifies the original three rules. -/
theorem realize (hp : 2 ≤ P) (hw : 0 < w.length) (hg : Positive w)
    (cert : ∀ (n : ℕ) (x : ℤ), x ≤ (rep w (n+1)).sum →
      (Hit P (rep w (n+1)) x ↔ Skip (rep w (n+1)) x)) :
    (pair P hp).Run (sequence w) := by
  have inc := increasing hw hg
  have inc' : StrictMono (sequence w) := fun _ _ h => add_lt_add_right (inc h) 1
  have enough (k : ℕ) : k+1 ≤ (rep w (k+1)).length := by
    rw [len_rep]
    exact Nat.le_mul_of_pos_right _ hw
  have endpt (k : ℕ) : offset w (k+1) ≤ (rep w (k+1)).sum := by
    rw [endpoint hw]
    exact inc.monotone (enough k)
  have high (k : ℕ) (x : ℤ) (hx : sequence w k < x) :
      x < (pair P hp).trial (sequence w) k x := by
    rw [pair_trial]
    linarith [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hx.le)]
  refine ⟨?_, by simp [sequence, offset], inc', ?_, ?_⟩
  · intro i hi
    change i < 1 at hi
    simp [show i = 0 by omega, sequence, offset]
  · intro k
    have hgt := high k (sequence w (k+1)) (inc' (Nat.lt_succ_self k))
    refine ⟨?_, hgt.ne', ?_⟩
    · intro i hi he
      rw [pair_value] at he
      change 1 + offset w i + P * letter w i = 1 + offset w (k+1) at he
      have hh : Hit P (rep w (k+1)) (offset w (k+1)) := by
        rw [Hit, mark_period hw]
        exact ⟨i,by have := enough k; omega,by omega⟩
      have hs := (cert k _ (endpt k)).mp hh
      rw [Skip, mark_period hw] at hs
      obtain ⟨j,_,lo,up⟩ := hs
      by_cases hj : j < k+1
      · have hu := inc.monotone (show j+1 ≤ k+1 by omega)
        rw [offset] at hu
        omega
      · have := inc.monotone (show k+1 ≤ j by omega)
        omega
    · intro j hj
      exact (lt_trans (inc' (show j < k+1 from hj)) hgt).ne'
  · intro k x hx legal
    change (if k+1 = 0 then 0 else sequence w (k+1-1)) < x at hx
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sequence] at hx
    change 1 + offset w (k+1) ≤ x
    by_contra! bad
    have hs : Skip (rep w (k+1)) (x-1) := by
      rw [Skip, mark_period hw]
      rw [offset] at bad
      exact ⟨k,enough k,by omega,by omega⟩
    have hh := (cert k _ (by have := endpt k; omega)).mpr hs
    rw [Hit, mark_period hw] at hh
    obtain ⟨i,_,hi⟩ := hh
    have earlier : i < k := by
      by_contra! h
      have hu := inc.monotone (show k+1 ≤ i+1 by omega)
      simp only [offset] at hu bad
      have := letter_pos hw hg i
      have hl := mul_le_mul_of_nonneg_right hp (letter_pos hw hg i).le
      omega
    apply legal.1 i earlier
    rw [pair_value]
    omega

end Greedy.Dyadic
