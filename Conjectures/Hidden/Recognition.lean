module

public import Conjectures.Hidden.Model

/-!
# Verification of the automaton against Definition 1.1

The table check is combined with strong induction on the integer being
queried. A transition only asks for decisions at strictly smaller values.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Hidden

variable {a : ℕ → ℤ}

theorem walk_terms (h : form.Run a) {i x y : ℕ}
    (prev : ∀ j ≤ 15, lit (Q (x+j)) = true ↔ Occurs a (↑(x+j)))
    (hy : y < 4) (hi : a i = ↑(x+y)) (n : ℕ) (hn : n ≤ 6) :
    a (i+n) = (x:ℤ)+walk (fun j => Q (x+j)) y n := by
  induction n with
  | zero => simpa [walk] using hi
  | succ n ih =>
    have he := ih (by omega)
    let v := fun j => Q (x+j)
    let u := walk v y n
    have hu : u ≤ y+2*n := walk_le v y n
    have bit : lit (v (u+1)) = true ↔ a (i+n+1) = a (i+n)+1 := by
      rw [← one_step h]
      change a (i+n) = (x:ℤ)+u at he
      rw [show a (i+n)+1 = ↑(x+(u+1)) by omega]
      exact prev _ (by omega)
    have := gap h (i+n)
    have := h.inc (show i+n < i+n+1 by omega)
    rw [← Nat.add_assoc,walk]
    change a (i+n+1) = (x:ℤ)+↑(if lit (v (u+1)) then u+1 else u+2)
    change a (i+n) = (x:ℤ)+u at he
    by_cases hc : lit (v (u+1)) = true
    · rw [ite_eq_left hc,(bit.mp hc),he]
      omega
    · rw [ite_eq_right hc]
      have := mt bit.mpr hc
      omega

theorem image_eq (h : form.Run a) {i x y : ℕ}
    (prev : ∀ j ≤ 15, lit (Q (x+j)) = true ↔ Occurs a (↑(x+j)))
    (hy : y < 4) (hi : a i = ↑(x+y)) :
    form.value a i = 5*(x:ℤ)+imageAt (fun j => Q (x+j)) y := by
  rw [value,walk_terms h prev hy hi 2 (by decide),walk_terms h prev hy hi 3 (by decide),
    walk_terms h prev hy hi 4 (by decide),walk_terms h prev hy hi 6 le_rfl,hi]
  unfold imageAt
  omega

theorem hit_iff (h : form.Run a) (z : ℕ) (hz : 20 ≤ z)
    (prev : ∀ m < z, lit (Q m) = true ↔ Occurs a m) :
    let x := (z-30)/5
    hit (fun j => Q (x+j)) (z-5*x) = true ↔ ∃ i, form.value a i = z := by
  intro x
  have earlier (j : ℕ) (hj : j ≤ 15) : lit (Q (x+j)) = true ↔ Occurs a (↑(x+j)) :=
    prev _ (by unfold x; omega)
  simp only [hit,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨y,hy,sel,hval⟩
    obtain ⟨i,hi⟩ := (earlier y (by omega)).mp sel
    refine ⟨i,?_⟩
    rw [image_eq h earlier hy hi]
    unfold x at *
    omega
  rintro ⟨i,hi⟩
  have := bounds h i
  have := h.pos i
  obtain ⟨y,hy,he⟩ : ∃ y : ℕ, y < 4 ∧ a i = ↑(x+y) := by
    exact ⟨(a i-x).toNat,by unfold x; omega,by unfold x; omega⟩
  refine ⟨y,hy,(earlier y (by omega)).mpr ⟨i,he⟩,?_⟩
  rw [image_eq h earlier hy he] at hi
  omega

theorem correct (h : form.Run a) (z : ℕ) : lit (Q z) = true ↔ Occurs a (↑z) := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    by_cases small : z < 20
    · rw [seed z small]
      constructor
      · intro pos
        by_contra bad
        obtain ⟨i,hi⟩ := (missing h (by omega : 0 < (z:ℤ))).mp bad
        have := bounds h i
        have := h.pos i
        omega
      rintro ⟨i,hi⟩
      have := h.pos i
      omega
    have rule := local_rule z (by omega)
    have rep := hit_iff h z (by omega) ih
    dsimp only at rule rep
    apply not_iff_not.mp
    rw [missing h (by omega),← rep,← rule]
    simp

theorem recognizes (h : form.Run a) (ds : List (Fin 5)) :
    ds ∈ machine.accepts ↔ Occurs a (readDigits ds) := by
  rw [DFA.mem_accepts,eval]
  exact correct h _

end Greedy.Hidden
