module

public import Conjectures.Jump.Start

/-!
# The first jump

A short explicit prefix certificate checks 29 greedy choices, including
every smaller candidate and the bound on the completed outputs. The
kernel reduces only these finite tests. No simulation beyond 64 is used.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Jump

open Finset

def seed : Array ℤ :=
  #[1,2,3,4,5,6,9,10,11,12,14,15,17,18,20,21,23,24,26,27,29,30,33,34,35,
    36,38,39,41,42,45,47,48,49,64]

def entry := Form.lookup seed

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem checked : ∀ i < 29,
    entry (i+5) < entry (i+6) ∧ form.Legal entry i (entry (i+6)) ∧
    (∀ z ∈ Ioo (entry (i+5)) (entry (i+6)), ¬ form.Legal entry i z) ∧
    form.value entry i ≤ 64 := by
  decide +kernel

variable {a : ℕ → ℤ}

theorem prefix_eq (h : form.Run a) (n : ℕ) (hn : n < 35) : a n = entry n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hi : n < 6
    · have base : ∀ j < 6, entry j = (j:ℤ)+1 := by decide
      exact (h.init n hi).trans (base n hi).symm
    obtain ⟨k,rfl⟩ : ∃ k, n = k+6 := ⟨n-6,by omega⟩
    obtain ⟨lt,ok,minimal,_⟩ := checked k (by omega)
    have agree (j : ℕ) (hj : j < k+6) : a j = entry j := ih j hj (by omega)
    have le : a (k+6) ≤ entry (k+6) := by
      apply h.least k
      · simp [form,agree (k+5) (by omega),lt]
      · exact ok.transfer (fun j hj => (agree j hj).symm)
    refine le_antisymm le (le_of_not_gt ?_)
    intro bad
    have lo : entry (k+5) < a (k+6) := by
      rw [← agree _ (by omega)]
      exact h.inc (by omega)
    exact minimal _ (mem_Ioo.mpr ⟨lo,bad⟩) ((h.accepts k).transfer agree)

theorem first (h : form.Run a) : Start a 29 64 5 := by
  refine ⟨by decide,by decide,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals try rw [prefix_eq h _ (by decide)]; decide
  intro j hj
  have he : form.value a j = form.value entry j := by
    change form.trial a j (a (j+6)) = form.trial entry j (entry (j+6))
    rw [trial,trial,prefix_eq h j (by omega),prefix_eq h (j+1) (by omega),
      prefix_eq h (j+2) (by omega),prefix_eq h (j+3) (by omega),
      prefix_eq h (j+4) (by omega),prefix_eq h (j+5) (by omega),prefix_eq h (j+6) (by omega)]
  rw [he]
  exact (checked j hj).2.2.2

end Greedy.Jump
