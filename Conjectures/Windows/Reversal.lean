module

public import Conjectures.Windows.Aperiodic
public import Conjectures.Greedy.Locality

/-!
# Both rays and the exact reversal of a binary word

The conclusion requires one common terminal aperiodic class for the
union. It does not replace that assumption by separate tests on the rays.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Strip
open Finset

variable {b H : ℕ} {S : Strip b} {a c : ℕ → ℤ}

noncomputable def indicator (a : ℕ → ℤ) (w : List Bool) (x : ℤ) : ℤ := by
  classical
  exact if ∀ i : Fin w.length, (Occurs a (x+i.val) ↔ w.get i = true) then 1 else 0

def RightRay (S : Strip b) (a : ℕ → ℤ) : Prop :=
  ∀ x : ℤ, 0 < x → (S.bit x ↔ Occurs a x)

def LeftRay (S : Strip b) (c : ℕ → ℤ) : Prop :=
  ∀ x : ℤ, 0 < x → (S.bit (-x) ↔ Occurs c x)

theorem right_count (ha : S.RightRay a) (w : List Bool) (n : ℕ) :
    tally (indicator a w) 1 n = tally (S.markWord w) 1 n := by
  classical
  unfold tally
  apply sum_congr rfl
  intro i _
  unfold indicator markWord
  apply if_congr _ rfl rfl
  apply forall_congr'
  intro j
  exact iff_congr (ha _ (by omega)).symm Iff.rfl

theorem left_flag (hc : S.LeftRay c) (w : List Bool) {x y : ℤ} (hx : 0 < x)
    (eq : x+y+(w.length:ℤ) = 1) :
    indicator c w.reverse x = S.markWord w y := by
  classical
  unfold indicator markWord
  apply if_congr _ rfl rfl
  have pt (i : ℕ) (hi : i < w.reverse.length) :
      (Occurs c (x+i) ↔ w.reverse[i] = true) ↔
      (S.bit (y+↑(w.length-1-i)) ↔ w[w.length-1-i]'(by rw [List.length_reverse] at hi; omega) = true) := by
    rw [List.getElem_reverse]
    rw [List.length_reverse] at hi
    rw [show y+↑(w.length-1-i) = -(x+i) by omega,hc _ (by omega)]
  constructor
  · intro h j
    have hj := j.isLt
    let i := w.length-1-j.val
    have hi : i < w.reverse.length := by unfold i; rw [List.length_reverse]; omega
    have z := (pt i hi).mp (h ⟨i,hi⟩)
    simpa only [show w.length-1-i = j.val by unfold i; omega,List.get_eq_getElem] using z
  · intro h i
    apply (pt i.val i.isLt).mpr
    exact h ⟨w.length-1-i.val,by have := i.isLt; have hlen := List.length_reverse (as := w); omega⟩

theorem left_count (hc : S.LeftRay c) (w : List Bool) (n : ℕ) :
    tally (indicator c w.reverse) 1 n =
      tally (S.markWord w) (1-(n:ℤ)-w.length) n := by
  unfold tally
  apply sum_bij' (fun i _ => n-1-i) (fun i _ => n-1-i)
  · intro i hi
    exact mem_range.mpr (by have := mem_range.mp hi; omega)
  · intro i hi
    exact mem_range.mpr (by have := mem_range.mp hi; omega)
  · intro i hi
    have := mem_range.mp hi
    omega
  · intro i hi
    have := mem_range.mp hi
    omega
  intro i hi
  have := mem_range.mp hi
  exact left_flag hc w (by omega) (by omega)

/-- Common limiting word frequencies, tested by integer cross-products on
all sufficiently long positive prefixes of independently chosen lengths. -/
theorem reversal (e : S.Exact H) (g : S.UniqueAperiodic H) {N : ℕ}
    (tails : ∀ z : ℤ, (N:ℤ) ≤ |z| → S.dom z) (ha : S.RightRay a) (hc : S.LeftRay c)
    (w : List Bool) (M : ℤ) (hM : 0 < M) :
    ∃ T : ℤ, 0 < T ∧ ∀ n m : ℕ, T ≤ n → T ≤ m →
      M * |m*tally (indicator a w) 1 n -
           n*tally (indicator c w.reverse) 1 m| ≤ (n:ℤ)*m := by
  obtain ⟨T,hT,near⟩ := word_frequencies e g tails w M hM
  refine ⟨T,hT,fun n m hn hm => ?_⟩
  rw [right_count ha,left_count hc]
  exact near _ _ _ _ hn hm

end Greedy.Strip
