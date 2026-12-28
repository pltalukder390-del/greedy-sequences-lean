module

public import Conjectures.Index.Check
public import Conjectures.Greedy.Survival
public import Conjectures.Greedy.Counting

/-! # Greedy semantics and the first fifteen membership decisions -/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Index
open Finset

def form : Form where
  d := 3
  c j := if j = 0 then 1 else if j = 1 then -2 else 2
  last := 1
  last_ne := by decide

theorem slope : form.slope = 2 := by decide

theorem trial (a : ℕ → ℤ) (i : ℕ) (x : ℤ) :
    form.trial a i x = a i + 2*(a (i+2) - a (i+1)) + x := by
  simp [Form.trial,form,sum_range_succ]
  ring

theorem value (a : ℕ → ℤ) (i : ℕ) :
    form.value a i = a i + 2*(a (i+2) - a (i+1)) + a (i+3) := trial a i _

theorem infinite : form.Run form.compute := by
  have h := form.compute_path
  refine ⟨h.init,h.first,h.inc,fun k => ?_,h.least⟩
  by_contra bad
  have zero := ((h.dead_iff k).mp bad).2
  rw [trial] at zero
  have := h.pos k
  have := h.inc (show k+1 < k+2 by omega)
  omega

variable {a : ℕ → ℤ}

theorem past (h : form.Run a) (i : ℕ) : a (i+3) < form.value a i := by
  rw [value]
  have := h.pos i
  have := h.inc (show i+1 < i+2 by omega)
  omega

theorem missing (h : form.Run a) {z : ℤ} (hz : 0 < z) :
    ¬ Occurs a z ↔ ∃ i, form.value a i = z := by
  constructor
  · intro hn
    have h0 := h.init 0 (show 0 < 3 by decide)
    obtain ⟨n,lo,hi⟩ := bracket h (by omega : a 0 ≤ z)
    have hl := lt_of_le_of_ne lo (fun e => hn ⟨n,e⟩)
    have late : 3 ≤ n+1 := by
      by_contra! he
      rw [h.init (n+1) he] at hi
      rw [h.init n (show n < 3 by omega)] at hl
      omega
    let k := n+1-3
    have hk : k+form.d = n+1 := by change k+3 = n+1; unfold k; omega
    by_contra! bad
    have up : z < form.trial a k z := by
      rw [trial]
      have := h.pos k
      have := h.inc (show k+1 < k+2 by omega)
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

private def entry := Form.lookup #[1,2,3,4,5,6,8,10,12,13,15]

set_option maxRecDepth 4000 in
private theorem seed_ok : ∀ k < 8,
    entry (k+2) < entry (k+3) ∧ form.Legal entry k (entry (k+3)) ∧
    ∀ z ∈ Ioo (entry (k+2)) (entry (k+3)), ¬ form.Legal entry k z := by
  decide +kernel

private theorem seed_eq (h : form.Run a) (n : ℕ) (hn : n < 11) : a n = entry n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hi : n < 3
    · have base : ∀ j < 3, entry j = (j:ℤ)+1 := by decide
      exact (h.init n hi).trans (base n hi).symm
    obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
    obtain ⟨lt,ok,minimal⟩ := seed_ok k (by omega)
    have agree (j : ℕ) (hj : j < k+3) : a j = entry j := ih j hj (by omega)
    have le : a (k+3) ≤ entry (k+3) := by
      apply h.least k
      · simp [form,agree (k+2) (by omega),lt]
      · exact ok.transfer (fun j hj => (agree j hj).symm)
    refine le_antisymm le (le_of_not_gt ?_)
    intro bad
    have lo : entry (k+2) < a (k+3) := by
      rw [← agree _ (by omega)]
      exact h.inc (show k+2 < k+3 by omega)
    exact minimal _ (mem_Ioo.mpr ⟨lo,bad⟩) ((h.accepts k).transfer agree)

set_option maxRecDepth 4000 in
theorem seed (h : form.Run a) (z : ℕ) (hz : z < 15) :
    bit z = true ↔ Occurs a z := by
  have finite : ∀ j < 15, lit (view (0,1,2) j) = true ↔ ∃ k < 11, entry k = j := by
    decide +kernel
  have ee := view_eq 0 z (by omega)
  rw [first,mul_zero,zero_add] at ee
  rw [bit,← ee,finite z hz]
  constructor
  · rintro ⟨k,hk,eq⟩
    exact ⟨k,(seed_eq h k hk).trans eq⟩
  rintro ⟨k,hk⟩
  have top : a 10 = 15 := (seed_eq h 10 (by decide)).trans (by decide)
  have low := h.inc.lt_iff_lt.mp (show a k < a 10 by omega)
  exact ⟨k,by omega,(seed_eq h k (by omega)).symm.trans hk⟩

end Greedy.Index
