module

public import Conjectures.Hidden.Check
public import Conjectures.Greedy.Counting
public import Conjectures.Greedy.Survival

/-!
# The expression at positions 0,2,3,4,6

Its five summands make the outputs strictly increasing and at least
five units apart. Missing positive integers coincide exactly with the
outputs, and every gap is at most two.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Hidden

def form : Form where
  d := 6
  c j := if j = 1 ∨ j = 5 then 0 else 1
  last := 1
  last_ne := by decide

theorem slope : form.slope = 5 := by decide

theorem trial (a : ℕ → ℤ) (i : ℕ) (x : ℤ) :
    form.trial a i x = a i+a (i+2)+a (i+3)+a (i+4)+x := by
  simp [Form.trial,form,sum_range_succ]

theorem value (a : ℕ → ℤ) (i : ℕ) :
    form.value a i = a i+a (i+2)+a (i+3)+a (i+4)+a (i+6) := trial a i _

theorem infinite : form.Run form.compute := by
  have hc := form.compute_path
  refine ⟨hc.init,hc.first,hc.inc,fun k => ?_,hc.least⟩
  by_contra bad
  have hx := ((hc.dead_iff k).mp bad).2
  rw [trial] at hx
  have := hc.pos k
  have := hc.pos (k+2)
  have := hc.pos (k+3)
  have := hc.pos (k+4)
  omega

variable {a : ℕ → ℤ}

theorem missing (h : form.Run a) {z : ℤ} (hz : 0 < z) :
    ¬ Occurs a z ↔ ∃ i, form.value a i = z := by
  constructor
  · intro hn
    have h0 := h.init 0 (show 0 < 6 by decide)
    obtain ⟨n,lo,hi⟩ := bracket h (by omega : a 0 ≤ z)
    have hl := lt_of_le_of_ne lo (fun e => hn ⟨n,e⟩)
    have late : 6 ≤ n+1 := by
      by_contra! he
      rw [h.init (n+1) he] at hi
      rw [h.init n (show n < 6 by omega)] at hl
      omega
    let k := n+1-6
    have hk : k+form.d = n+1 := by change k+6 = n+1; unfold k; omega
    by_contra! bad
    have up : z < form.trial a k z := by
      rw [trial]
      have := h.pos k
      have := h.pos (k+2)
      have := h.pos (k+3)
      have := h.pos (k+4)
      omega
    have ok : form.Legal a k z := by
      refine ⟨fun j _ => bad j,up.ne',fun j hj => ?_⟩
      have := h.inc.monotone (show j ≤ n by omega)
      omega
    have := h.least k z (by simpa [hk] using hl) ok
    rw [hk] at this
    omega
  · rintro ⟨i,rfl⟩ ⟨j,hj⟩
    exact h.avoids i j hj.symm

theorem separated (h : form.Run a) {i j : ℕ} (hij : i < j) :
    form.value a i + 5 ≤ form.value a j := by
  rw [value,value]
  have := h.inc hij
  have := h.inc (show i+2 < j+2 by omega)
  have := h.inc (show i+3 < j+3 by omega)
  have := h.inc (show i+4 < j+4 by omega)
  have := h.inc (show i+6 < j+6 by omega)
  omega

theorem gap (h : form.Run a) (i : ℕ) : a (i+1)-a i ≤ 2 := by
  by_contra! bad
  have miss {z : ℤ} (lo : a i < z) (hi : z < a (i+1)) : ∃ j, form.value a j = z := by
    apply (missing h ((h.pos _).trans lo)).mp
    rintro ⟨j,rfl⟩
    have := h.inc.lt_iff_lt.mp lo
    have := h.inc.lt_iff_lt.mp hi
    omega
  obtain ⟨u,hu⟩ := miss (z := a i+1) (by omega) (by omega)
  obtain ⟨v,hv⟩ := miss (z := a i+2) (by omega) (by omega)
  rcases lt_trichotomy u v with hl|rfl|hl
  · have := separated h hl; omega
  · omega
  · have := separated h hl; omega

theorem span (h : form.Run a) (i j : ℕ) :
    (j:ℤ) ≤ a (i+j)-a i ∧ a (i+j)-a i ≤ 2*j := by
  have := Form.rise (p := fun k => -a k) (x := i) (B := -1) j
      (fun m _ _ => by have := h.inc (show m < m+1 by omega); omega)
  have := Form.rise (p := a) (x := i) (B := 2) j (fun k _ _ => gap h k)
  omega

theorem bounds (h : form.Run a) (i : ℕ) :
    5*a i+15 ≤ form.value a i ∧ form.value a i ≤ 5*a i+30 := by
  rw [value]
  have := span h i 2
  have := span h i 3
  have := span h i 4
  have := span h i 6
  omega

theorem one_step (h : form.Run a) (i : ℕ) :
    Occurs a (a i+1) ↔ a (i+1) = a i+1 := by
  refine ⟨?_,fun he => ⟨_,he⟩⟩
  rintro ⟨j,hj⟩
  have hij := h.inc.lt_iff_lt.mp (show a i < a j by omega)
  have := h.inc.monotone (show i+1 ≤ j from hij)
  have := h.inc (show i < i+1 by omega)
  omega

end Greedy.Hidden
