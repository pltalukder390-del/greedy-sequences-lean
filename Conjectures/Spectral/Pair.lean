module

public import Conjectures.Greedy.Automatic
public import Conjectures.Greedy.Counting
public import Conjectures.Greedy.Survival

/-!
# The equal positive pair (t,t), t ≥ 2

The holes are exactly t times the sums of successive terms.  We derive
the dilation rule for membership and the two possible exceptional
residues in a base 2t block, including the boundary at zero.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Spectral

def radix (t : ℕ) : ℕ := 2*t

def pair (t : ℕ) (ht : 2 ≤ t) : Form where
  d := 1
  c _ := t
  last := t
  last_ne := by omega

variable {t : ℕ} {ht : 2 ≤ t} {a : ℕ → ℤ}

theorem base_lb (ht : 2 ≤ t) : 4 ≤ radix t := by unfold radix; omega

theorem slope (ht : 2 ≤ t) : (pair t ht).slope = radix t := by
  simp [Form.slope,pair,radix]
  ring

theorem exists_run (ht : 2 ≤ t) : (pair t ht).Run (pair t ht).compute :=
  Form.survives_of_last _ (by change (t:ℤ) ≠ 1; omega)

theorem first (h : (pair t ht).Run a) : a 0 = 1 := by
  simpa using h.init 0 (show 0 < 1 by decide)

theorem value (ht : 2 ≤ t) (a : ℕ → ℤ) (i : ℕ) :
    (pair t ht).value a i = t*(a i+a (i+1)) := by
  simp [Form.value,Form.trial,pair,mul_add]

theorem ordered (h : (pair t ht).Run a) : StrictMono ((pair t ht).value a) := by
  intro i j hij
  rw [value,value]
  exact mul_lt_mul_of_pos_left (add_lt_add (h.inc hij) (h.inc (by omega))) (by omega)

theorem hole (h : (pair t ht).Run a) {z : ℤ} (hz : 0 < z) :
    ¬ Occurs a z ↔ ∃ i, t*(a i+a (i+1)) = z := by
  constructor
  · intro hn
    obtain ⟨n,lo,hi⟩ := bracket h (by rw [first h]; omega : a 0 ≤ z)
    have hl := lt_of_le_of_ne lo (fun e => hn ⟨n,e⟩)
    by_contra! bad
    have up : z < (pair t ht).trial a n z := by
      simp only [Form.trial,pair,sum_range_one,Nat.add_zero]
      have hx := mul_lt_mul_of_pos_right (show (1:ℤ) < t by omega) hz
      have := mul_pos (show (0:ℤ) < t by omega) (h.pos n)
      linarith
    have ok : (pair t ht).Legal a n z := by
      refine ⟨fun j _ => by rw [value]; exact bad j,up.ne',fun j hj => ?_⟩
      exact (lt_trans (lt_of_le_of_lt (h.inc.monotone (show j ≤ n by
        change j < n+1 at hj; omega)) hl) up).ne'
    exact hi.not_ge (h.least n z (by simpa [pair] using hl) ok)
  · rintro ⟨i,rfl⟩ ⟨j,hj⟩
    exact h.avoids i j (by rw [value,hj])

theorem adjacent (h : (pair t ht).Run a) {z : ℤ} (hz : 0 ≤ z) :
    Occurs a z ∨ Occurs a (z+1) := by
  by_cases he : z = 0
  · exact Or.inr ⟨0,by rw [first h,he]; omega⟩
  by_contra! bad
  obtain ⟨i,hi⟩ := (hole h (show 0 < z by omega)).mp bad.1
  obtain ⟨j,hj⟩ := (hole h (show 0 < z+1 by omega)).mp bad.2
  have dvd : (t:ℤ) ∣ 1 := by
    rw [show (1:ℤ) = t*(a j+a (j+1))-t*(a i+a (i+1)) by omega,← mul_sub]
    exact dvd_mul_right _ _
  have := Int.le_of_dvd (by decide : (0:ℤ) < 1) dvd
  omega

theorem gap (h : (pair t ht).Run a) (i : ℕ) : a (i+1)-a i ≤ 2 := by
  have near : ∀ j, a i < a j → a (i+1) ≤ a j :=
    fun _ hj => h.inc.monotone (h.inc.lt_iff_lt.mp hj)
  have := h.pos i
  rcases adjacent h (z := a i+1) (by omega) with ⟨j,hj⟩|⟨j,hj⟩ <;>
    have := near j (by omega) <;> omega

theorem sum_even (h : (pair t ht).Run a) {x : ℤ} (hx : 0 < x) :
    (∃ i, a i+a (i+1) = 2*x) ↔ ¬ Occurs a x := by
  constructor
  · rintro ⟨i,hi⟩ ⟨j,rfl⟩
    have := h.inc (show i < i+1 by omega)
    rcases le_or_gt j i with hl|hl
    · have := h.inc.monotone hl; omega
    · have := h.inc.monotone (show i+1 ≤ j from hl); omega
  · intro hno
    obtain ⟨i,lo,hi⟩ := bracket h (by rw [first h]; omega : a 0 ≤ x)
    have := gap h i
    have := lt_of_le_of_ne lo (fun he => hno ⟨i,he⟩)
    exact ⟨i,by omega⟩

theorem sum_odd (h : (pair t ht).Run a) (x : ℤ) :
    (∃ i, a i+a (i+1) = 2*x+1) ↔ Occurs a x ∧ Occurs a (x+1) := by
  constructor
  · rintro ⟨i,hi⟩
    have := gap h i
    have := h.inc (show i < i+1 by omega)
    exact ⟨⟨i,by omega⟩,⟨i+1,by omega⟩⟩
  · rintro ⟨⟨i,rfl⟩,⟨j,hj⟩⟩
    have hlt : i < j := h.inc.lt_iff_lt.mp (by omega)
    have := h.inc.monotone (show i+1 ≤ j from hlt)
    have := h.inc (show i < i+1 by omega)
    exact ⟨i,by omega⟩

theorem scale (h : (pair t ht).Run a) {x : ℤ} (hx : 0 ≤ x) :
    Occurs a ((radix t:ℤ)*x) ↔ Occurs a x := by
  by_cases hz : x = 0
  · simp [hz]
  have hx' : 0 < x := by omega
  have ht' : (0:ℤ) < t := by omega
  rw [show (radix t:ℤ)*x = t*(2*x) by simp [radix]; ring]
  apply not_iff_not.mp
  rw [hole h (by positivity),← sum_even h hx']
  simp only [mul_right_inj' ht'.ne']

theorem middle (h : (pair t ht).Run a) {x : ℤ} (hx : 0 ≤ x) :
    ¬ Occurs a ((radix t:ℤ)*x+t) ↔ Occurs a x ∧ Occurs a (x+1) := by
  have ht' : (0:ℤ) < t := by omega
  rw [show (radix t:ℤ)*x+t = t*(2*x+1) by simp [radix]; ring,
    hole h (by positivity),← sum_odd h x]
  simp only [mul_right_inj' ht'.ne']

theorem other (h : (pair t ht).Run a) {x r : ℤ} (hx : 0 ≤ x)
    (lo : 0 < r) (hi : r < radix t) (ne : r ≠ t) : Occurs a ((radix t:ℤ)*x+r) := by
  by_contra bad
  obtain ⟨i,he⟩ := (hole h (by positivity : 0 < (radix t:ℤ)*x+r)).mp bad
  let j := a i+a (i+1)-2*x
  have hm : (t:ℤ)*j = r := by
    unfold j
    simp only [radix,Nat.cast_mul,Nat.cast_ofNat] at he
    linarith
  have hp : 0 < j := pos_of_mul_pos_right (hm ▸ lo : 0 < (t:ℤ)*j) (by omega)
  have hl : j < 2 := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ t by omega)
    rw [hm,mul_comm]
    simpa [radix] using hi
  rw [show j = 1 by omega,mul_one] at hm
  exact ne hm.symm

end Greedy.Spectral
