module

public import Conjectures.Traps.Theorem
public import Conjectures.Greedy.Counting

/-!
# Nonnegative coefficient vectors with positive endpoints

We isolate the first coefficient. The remaining mass bounds the change
in the tail contribution when two gap windows are compared.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy

structure Positive (F : Form) : Prop where
  wide : 0 < F.d
  first : 0 < F.c 0
  last : 0 < F.last
  nonneg : ∀ i < F.d, 0 ≤ F.c i

namespace Positive

def others (F : Form) := (range F.d).erase 0

def mass (F : Form) := (∑ i ∈ others F, F.c i) + F.last

variable {F : Form} {a : ℕ → ℤ} {i j : ℕ}

theorem member (e : i ∈ others F) : 0 < i ∧ i < F.d := by
  obtain ⟨ne,hi⟩ := mem_erase.mp e
  exact ⟨by omega,mem_range.mp hi⟩

theorem split_slope (p : Positive F) : F.slope = F.c 0 + mass F := by
  unfold Form.slope mass others
  rw [← sum_erase_add _ F.c (mem_range.mpr p.wide)]
  ring

theorem mass_pos (p : Positive F) : 0 < mass F :=
  add_pos_of_nonneg_of_pos (sum_nonneg fun i hi => p.nonneg i (member hi).2) p.last

theorem large (p : Positive F) : 2 ≤ F.slope := by
  rw [split_slope p]
  have := p.first
  have := mass_pos p
  omega

theorem split (p : Positive F) (a : ℕ → ℤ) (k : ℕ) (x : ℤ) :
    F.trial a k x = F.c 0*a k + (∑ i ∈ others F, F.c i*a (k+i)) + F.last*x := by
  unfold Form.trial others
  rw [← sum_erase_add _ (fun i => F.c i*a (k+i)) (mem_range.mpr p.wide),Nat.add_zero]
  ring

theorem above (p : Positive F) (ha : ∀ i, 0 < a i) (i : ℕ) {x : ℤ} (hx : 0 < x) :
    x < F.trial a i x := by
  rw [p.split]
  have t := mul_pos p.first (ha i)
  have u : 0 ≤ ∑ j ∈ others F, F.c j*a (i+j) :=
    sum_nonneg fun j hj => mul_nonneg (p.nonneg _ (member hj).2) (ha _).le
  have v := mul_le_mul_of_nonneg_right (show 1 ≤ F.last from p.last) hx.le
  linarith

theorem survives (p : Positive F) : F.Run F.compute := by
  have hc := F.compute_path
  refine ⟨hc.init,hc.first,hc.inc,fun k => ?_,hc.least⟩
  by_contra bad
  obtain ⟨one,zero⟩ := (hc.dead_iff k).mp bad
  have hi := p.above hc.pos k (x := 1) (by decide)
  simp only [Form.trial,one,mul_one,mul_zero,add_zero] at zero hi
  omega

theorem first_term (p : Positive F) (h : F.Run a) : a 0 = 1 :=
  by simpa using h.init 0 p.wide

theorem output_gt (p : Positive F) (h : F.Run a) (i : ℕ) :
    a (i+F.d) < F.value a i := p.above h.pos _ (h.pos _)

theorem forward (p : Positive F) (h : F.Run a) (i : ℕ) :
    a (i+1) < F.value a i :=
  (h.inc.monotone (Nat.add_le_add_left p.wide i)).trans_lt (p.output_gt h i)

theorem separated (p : Positive F) (h : F.Run a) (lt : i < j) :
    F.value a i + F.slope ≤ F.value a j := by
  have more (u : ℕ) : a (i+u)+1 ≤ a (j+u) := h.inc (by omega)
  have su := sum_le_sum (s := range F.d) fun u hu =>
    mul_le_mul_of_nonneg_left (more u) (p.nonneg u (mem_range.mp hu))
  have endTerm := mul_le_mul_of_nonneg_left (more F.d) p.last.le
  simp only [mul_add,mul_one,sum_add_distrib] at su endTerm
  unfold Form.value Form.trial Form.slope
  linarith

theorem ordered (p : Positive F) (h : F.Run a) : StrictMono (F.value a) := by
  intro i j lt
  have := p.separated h lt
  have := p.large
  omega

theorem holes (p : Positive F) (h : F.Run a) {z : ℤ} (hz : 0 < z) :
    ¬ Occurs a z ↔ Occurs (F.value a) z := by
  constructor
  · intro bad
    obtain ⟨i,lo,hi⟩ := bracket h (show a 0 ≤ z by rw [p.first_term h]; omega)
    have below : a i < z := lt_of_le_of_ne lo (fun e => bad ⟨i,e⟩)
    have late : F.d ≤ i+1 := by
      by_contra! small
      rw [h.init _ small] at hi
      rw [h.init _ (by omega)] at below
      omega
    let k := i+1-F.d
    have eq : k+F.d = i+1 := Nat.sub_add_cancel late
    by_contra none
    have up := p.above h.pos k hz
    have ok : F.Legal a k z := by
      refine ⟨fun j _ he => none ⟨j,he⟩,up.ne',?_⟩
      intro j hj
      have := h.inc.monotone (show j ≤ i by omega)
      omega
    exact hi.not_ge (by simpa [eq] using h.least k z (by simpa [eq]) ok)
  rintro ⟨i,rfl⟩ ⟨j,hj⟩
  exact h.avoids i j hj.symm

theorem gap (p : Positive F) (h : F.Run a) (i : ℕ) : a (i+1)-a i ≤ 2 := by
  by_contra! big
  have hit (v : ℤ) (hv : a i < v) (hv' : v < a (i+1)) : Occurs (F.value a) v := by
    apply (p.holes h ((h.pos i).trans hv)).mp
    rintro ⟨j,rfl⟩
    have := h.inc.lt_iff_lt.mp hv
    have := h.inc.lt_iff_lt.mp hv'
    omega
  obtain ⟨u,hu⟩ := hit (a i+1) (by omega) (by omega)
  obtain ⟨v,hv⟩ := hit (a i+2) (by omega) (by omega)
  have uv := (p.ordered h).lt_iff_lt.mp (show F.value a u < F.value a v by omega)
  have := p.separated h uv
  have := p.large
  omega

end Positive
end Greedy
