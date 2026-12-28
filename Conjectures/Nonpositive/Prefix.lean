module

public import Conjectures.Nonpositive.Verify

/-!
# Verifying a supplied finite prefix without repeating the search

This verifier checks the actual values and every skipped candidate.
A certificate of termination also asserts that the very next trial
is the identity. No generation of the prefix is trusted.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Form

def GoodPrefix (F : Form) (a : ℕ → ℤ) (m : ℕ) : Prop :=
  0 < F.d ∧ (∀ j < F.d, a j = (j:ℤ)+1) ∧
  ∀ i < m, a (i+F.d-1) < a (i+F.d) ∧ F.Legal a i (a (i+F.d)) ∧
    ∀ z ∈ Ioo (a (i+F.d-1)) (a (i+F.d)), ¬ F.Legal a i z

instance prefixDecidable (F : Form) (a : ℕ → ℤ) (m : ℕ) : Decidable (F.GoodPrefix a m) := by
  unfold GoodPrefix
  infer_instance

variable {F : Form} {a : ℕ → ℤ} {m n : ℕ}

theorem GoodPrefix.agree (hg : F.GoodPrefix a m) (i : ℕ) (hi : i < m+F.d) :
    a i = F.compute i := by
  obtain ⟨hd,init,ok⟩ := hg
  have h := F.compute_path
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases early : i < F.d
    · exact (init i early).trans (h.init i early).symm
    obtain ⟨k,rfl⟩ : ∃ k, i = k+F.d := ⟨i-F.d,by omega⟩
    have prev (j : ℕ) (hj : j < k+F.d) : a j = F.compute j := ih j hj (by omega)
    obtain ⟨lt,yes,no⟩ := ok k (by omega)
    have lo : previous F.compute (k+F.d) < a (k+F.d) := by
      rw [previous,ite_eq_right (by omega : k+F.d ≠ 0),← prev _ (by omega)]
      exact lt
    have le := h.least _ _ lo (yes.transfer prev)
    have legal := h.ready _ _ lo (yes.transfer prev)
    apply le_antisymm _ le
    by_contra! bad
    apply no (F.compute (k+F.d)) (mem_Ioo.mpr ⟨?_,bad⟩)
      (legal.transfer (fun _ hj => (prev _ hj).symm))
    rw [prev _ (by omega)]
    exact h.inc (by omega)

def verifyCycle (F : Form) (xs : Array ℤ) (n m : ℕ) : Bool :=
  let a := lookup xs
  decide (xs.size = m+F.d ∧ F.slope = 0 ∧ F.GoodPrefix a m ∧ F.Cert a n m)

def verifyDeath (F : Form) (xs : Array ℤ) (m : ℕ) : Bool :=
  let a := lookup xs
  decide (xs.size = m+F.d ∧ F.GoodPrefix a m ∧ F.last = 1 ∧ F.trial a m 0 = 0)

theorem verifyCycle_sound {xs : Array ℤ} (h : F.verifyCycle xs n m = true) :
    F.checkZero n m = true ∧ ∀ i < m+F.d, lookup xs i = F.compute i := by
  unfold verifyCycle at h
  dsimp only at h
  obtain ⟨_,hs,hg,hc⟩ := of_decide_eq_true h
  exact ⟨checkZero_spec.mpr ⟨hs,hc.transfer hg.1 hg.agree⟩,hg.agree⟩

theorem verifyDeath_sound {xs : Array ℤ} (h : F.verifyDeath xs m = true) :
    (¬ ∃ a, F.Run a) ∧ ∀ i < m+F.d, lookup xs i = F.compute i := by
  unfold verifyDeath at h
  dsimp only at h
  obtain ⟨_,hg,hl,hz⟩ := of_decide_eq_true h
  refine ⟨?_,hg.agree⟩
  have he : F.trial (lookup xs) m 0 = F.trial F.compute m 0 := by
    unfold trial
    congr 1
    exact sum_congr rfl (fun j hj => by rw [hg.agree _ (by have := mem_range.mp hj; omega)])
  rw [he] at hz
  rintro ⟨a,ha⟩
  rw [ha.eq_compute] at ha
  exact (F.compute_path.dead_iff m).mpr ⟨hl,hz⟩ (ha.accepts m)

end Greedy.Form
