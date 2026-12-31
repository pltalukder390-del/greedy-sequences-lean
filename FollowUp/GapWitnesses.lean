module

public import FollowUp.ShortGaps

/-!
# Direct finite witnesses for sharp gap bounds

Certificates specify a short list of consecutive terms. The verification
checks against every earlier completed window and every skipped integer.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.ShortGaps
open Several

variable {a b : ℕ → ℤ} {F G : Form} {i n : ℕ} {x : ℤ}

abbrev Fits (F : Form) (b : ℕ → ℤ) (i : ℕ) (x : ℤ) :=
  ∀ j : Fin i, F.value b j.val ≠ x

abbrev Check (F G : Form) (b : ℕ → ℤ) (n : ℕ) :=
  b 0 = 1 ∧ ∀ i : Fin n, b i < b (i.val+1) ∧
    (Fits F b i (b (i.val+1)) ∧ Fits G b i (b (i.val+1))) ∧
    ∀ d : Fin (b (i.val+1)-b i-1).toNat,
      ¬ (Fits F b i (b i+1+↑d.val) ∧ Fits G b i (b i+1+↑d.val))

theorem fresh_fits (wide : F.d = 1) (eq : ∀ j ≤ i, a j = b j) :
    Fresh F a (i+1) x ↔ Fits F b i x := by
  constructor
  · intro h j
    exact h.transfer (n := i+1) (b := b) (fun j hj => eq j (by omega)) j.val
      (by have := j.isLt; omega)
  intro h
  have tr : Fresh F b (i+1) x := fun j hj => h ⟨j,by omega⟩
  exact tr.transfer (fun j hj => (eq j (by omega)).symm)

theorem checked (h : Run F G a) (p : Rule F) (q : Rule G)
    (u : F.d = 1) (v : G.d = 1) (c : Check F G b n) :
    ∀ i ≤ n, a i = b i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    cases i with
    | zero => rw [h.first,c.1]
    | succ i =>
      have eq := fun j (hj : j ≤ i) => ih j (by omega) (by omega)
      have e := eq i le_rfl
      obtain ⟨lt,⟨f,g⟩,no⟩ := c.2 ⟨i,hi⟩
      change b i < b (i+1) at lt
      have aux : a i < b (i+1) := by omega
      have af := fun {x : ℤ} => p.forward.allowed h.inc h.pos (i := i) (x := x)
      have ag := fun {x : ℤ} => q.forward.allowed h.inc h.pos (i := i) (x := x)
      have ff := fun {x : ℤ} => fresh_fits (x := x) u eq
      have gg := fun {x : ℤ} => fresh_fits (x := x) v eq
      refine le_antisymm (h.least i _ aux ((af aux).mpr (ff.mpr f))
        ((ag aux).mpr (gg.mpr g))) ?_
      by_contra! bad
      have lt' := h.inc (show i < i+1 by omega)
      have ok := h.accepts (i+1) (by omega)
      have z : Fits F b i (a (i+1)) ∧ Fits G b i (a (i+1)) :=
        ⟨ff.mp ((af lt').mp ok.1),gg.mp ((ag lt').mp ok.2)⟩
      apply no ⟨(a (i+1)-b i-1).toNat,by change _ < (b (i+1)-b i-1).toNat; omega⟩
      have ee : a (i+1) = b i+1+↑(a (i+1)-b i-1).toNat := by omega
      exact ee ▸ z

def entries (l : List ℤ) (i : ℕ) : ℤ := l[i]?.getD 0

set_option maxRecDepth 4096 in
theorem sharpST (h : Run S T a) : a 3 = 5 ∧ a 4 = 8 := by
  have c := checked h s_rule t_rule rfl rfl (n := 4)
    (b := entries [1,2,4,5,8]) (by decide +kernel)
  exact ⟨c 3 (by decide),c 4 (by decide)⟩

set_option maxRecDepth 4096 in
theorem sharpTU (h : Run T U a) : a 8 = 10 ∧ a 9 = 13 := by
  have c := checked h t_rule u_rule rfl rfl (n := 9)
    (b := entries [1,2,3,4,5,6,8,9,10,13]) (by decide +kernel)
  exact ⟨c 8 (by decide),c 9 (by decide)⟩

set_option maxRecDepth 4096 in
theorem sharpVT (h : Run V T a) : a 4 = 6 ∧ a 5 = 9 := by
  have c := checked h v_rule t_rule rfl rfl (n := 5)
    (b := entries [1,2,3,4,6,9]) (by decide +kernel)
  exact ⟨c 4 (by decide),c 5 (by decide)⟩

set_option maxRecDepth 4096 in
theorem sharpSV (h : Run S V a) : a 13 = 24 ∧ a 14 = 28 := by
  have c := checked h s_rule v_rule rfl rfl (n := 14)
    (b := entries [1,2,4,7,8,9,12,13,14,16,19,20,22,24,28]) (by decide +kernel)
  exact ⟨c 13 (by decide),c 14 (by decide)⟩

end Greedy.ShortGaps
