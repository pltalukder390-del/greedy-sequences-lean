module

public import Conjectures.Greedy.Survival

/-!
# Forbidden sums at equally spaced indices

The shape consists of s ones at 0,d,...,(s-1)d, with s ≥ 2 and d ≥ 1.
Our index 0 is the book's index 1. The threshold associated to the jth
output is its value minus (j+1).
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.AP

structure Shape where
  s : ℕ
  d : ℕ
  hs : 2 ≤ s
  hd : 0 < d

namespace Shape

def width (P : Shape) : ℕ := (P.s-1)*P.d

def form (P : Shape) : Form :=
  { d := P.width
    c := fun i => if P.d ∣ i then 1 else 0
    last := 1
    last_ne := by decide }

def rank (P : Shape) (a : ℕ → ℤ) (i : ℕ) : ℤ :=
  P.form.value a i - ((i : ℤ)+1)

def deviation (P : Shape) (a : ℕ → ℤ) (i : ℕ) : ℤ :=
  P.form.value a i - ((P.s : ℤ)+1)*((i : ℤ)+1)

def eta (a : ℕ → ℤ) (n : ℕ) : ℕ := (a n - ((n : ℤ)+1)).toNat

variable {P : Shape} {a : ℕ → ℤ}

theorem width_add (P : Shape) : P.width + P.d = P.s*P.d := by
  unfold width
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ P.s by have := P.hs; omega)]

theorem width_ge (P : Shape) : P.d ≤ P.width :=
  Nat.le_mul_of_pos_left _ (by have := P.hs; omega)

theorem width_pos (P : Shape) : 0 < P.width := P.hd.trans_le P.width_ge

private theorem spaced {d : ℕ} (hd : 0 < d) (s : ℕ) (u : ℕ → ℤ) :
    (∑ i ∈ range (s*d), (if d ∣ i then (1:ℤ) else 0) * u i)
      = ∑ j ∈ range s, u (j*d) := by
  have eq : (range (s*d)).filter (fun i => d ∣ i) =
      (range s).image (fun j => j*d) := by
    ext i
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hi,⟨j,rfl⟩⟩
      rw [Nat.mul_comm] at hi
      exact ⟨j,Nat.lt_of_mul_lt_mul_right hi,Nat.mul_comm j d⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_right hj hd,dvd_mul_left _ _⟩
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter, eq]
  exact sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hd h)

theorem trial (P : Shape) (a : ℕ → ℤ) (k : ℕ) (x : ℤ) :
    P.form.trial a k x = (∑ j ∈ range (P.s-1), a (k+j*P.d)) + x := by
  unfold Form.trial form width
  simpa only [one_mul] using congrArg (· + x) (spaced P.hd (P.s-1) (fun i => a (k+i)))

theorem value (P : Shape) (a : ℕ → ℤ) (k : ℕ) :
    P.form.value a k = ∑ j ∈ range P.s, a (k+j*P.d) := by
  rw [Form.value, trial]
  have he := sum_range_succ (fun j => a (k+j*P.d)) (P.s-1)
  rw [Nat.sub_add_cancel (show 1 ≤ P.s by have := P.hs; omega)] at he
  exact he.symm

theorem slope (P : Shape) : P.form.slope = (P.s : ℤ) := by
  have h := P.value (fun _ => 1) 0
  simpa [Form.value, Form.trial, Form.slope] using h

theorem trial_gt (P : Shape) (ha : ∀ n, 0 < a n) (k : ℕ) (x : ℤ) :
    x < P.form.trial a k x := by
  rw [trial]
  have hp : 0 < ∑ j ∈ range (P.s-1), a (k+j*P.d) :=
    sum_pos (fun i _ => ha _) ⟨0,mem_range.mpr (by have := P.hs; omega)⟩
  omega

theorem infinite_run (P : Shape) : P.form.Run P.form.compute := by
  have hc := P.form.compute_path
  refine ⟨hc.init,hc.first,hc.inc,fun k => ?_,hc.least⟩
  by_contra bad
  exact (P.trial_gt hc.pos k 0).ne' ((hc.dead_iff k).mp bad).2

theorem eta_eq (h : P.form.Run a) (n : ℕ) :
    (eta a n : ℤ) = a n - ((n : ℤ)+1) := by
  exact Int.toNat_of_nonneg (sub_nonneg.mpr (h.growth _))

theorem eta_mono (h : P.form.Run a) : Monotone (eta a) := by
  apply monotone_nat_of_le_succ
  intro n
  have h1 := eta_eq h n
  have h2 := eta_eq h (n+1)
  have := h.inc (show n < n+1 by omega)
  omega

theorem rank_mono (h : P.form.Run a) : StrictMono (P.rank a) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hdiff : (∑ j ∈ range P.s, (a (i+j*P.d)+1)) ≤
      ∑ j ∈ range P.s, a (i+1+j*P.d) := by
    apply sum_le_sum
    intro j _
    have := h.inc (show i+j*P.d < i+1+j*P.d by omega)
    omega
  rw [sum_add_distrib, sum_const, card_range, Int.nsmul_eq_mul, mul_one] at hdiff
  unfold rank
  rw [value, value]
  have := P.hs
  omega

/-- The first and last summands alone give a useful lower bound. -/
theorem rank_lb (h : P.form.Run a) (j : ℕ) :
    (j : ℤ) + 1 + P.width ≤ P.rank a j := by
  have h0 : a j ≤ ∑ i ∈ range (P.s-1), a (j+i*P.d) := by
    have he : 0 ∈ range (P.s-1) := mem_range.mpr (by have := P.hs; omega)
    simpa using single_le_sum (f := fun i => a (j+i*P.d)) (fun i _ => (h.pos _).le) he
  rw [rank, Form.value, trial]
  change _ ≤ _ + a (j+P.width) - _
  have := h.growth j
  have := h.growth (j+P.width)
  omega

/-- Missing integers strictly inside any gap are old forbidden values.
This argument also handles the initial interval. -/
theorem between (h : P.form.Run a) {n : ℕ} {x : ℤ} (lo : a n < x) (hi : x < a (n+1)) :
    ∃ i, P.form.value a i = x := by
  by_cases he : n+1 < P.form.d
  · rw [h.init (n+1) he] at hi
    rw [h.init n (by omega)] at lo
    omega
  let k := n+1-P.form.d
  have hk : k+P.form.d = n+1 := Nat.sub_add_cancel (by omega)
  by_contra! hno
  have ht := P.trial_gt h.pos k x
  have ok : P.form.Legal a k x := by
    refine ⟨fun j _ => hno j,ht.ne',fun j hj => ?_⟩
    have := h.inc.monotone (show j ≤ n by omega)
    omega
  have hh := h.least k x (by simpa [hk] using lo) ok
  rw [hk] at hh
  omega

theorem gap_two (h : P.form.Run a) (n : ℕ) : a (n+1)-a n ≤ 2 := by
  by_contra! bad
  obtain ⟨i,hi⟩ := between h (show a n < a n+1 by omega) (by omega)
  obtain ⟨j,hj⟩ := between h (show a n < a n+2 by omega) (by omega)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have h' := rank_mono h hlt
    unfold rank at h'
    omega
  · omega
  · have h' := rank_mono h hgt
    unfold rank at h'
    omega

end Shape
end Greedy.AP
