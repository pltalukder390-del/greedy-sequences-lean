module

public import FollowUp.StairStart

/-!
# Arithmetic progressions of offsets and the three-summand example
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def descending (s D u : ℕ) := (s-1-u)*D

def fromStart (s : ℕ) (b : ℕ → ℕ) (h : ℕ) := sequence s 0 b (fun _ => h)

variable {s d D h : ℕ} {a b : ℕ → ℕ}

theorem fromStart_run (t : Shape s d b) (p : 0 < h) :
    Run s d h b (fromStart s b h) :=
  generated_run (N := 0) (f := fun _ => h) t ⟨p,fun _ l => (Nat.not_lt_zero _ l).elim⟩

theorem fromStart_first (s h : ℕ) (b : ℕ → ℕ) : fromStart s b h 0 = h := rfl

theorem descending_shape (sz : 2 ≤ s) (D : ℕ) :
    Shape s ((s-1)*D) (descending s D) := by
  exact ⟨sz,fun _ _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _),
    s-1,by omega,by simp [descending]⟩

theorem ap_critical (sz : 2 ≤ s) (D : ℕ) : critical s ((s-1)*D) = s*D+2 := by
  rw [critical,show s*((s-1)*D)=(s-1)*(s*D) by ring,
    Nat.mul_div_cancel_left _ (show 0 < s-1 by omega)]

theorem weight_pair (sz : 2 ≤ s) (b : ℕ → ℕ) : b 0+b 1 ≤ weight s b := by
  have h : ({0,1} : Finset ℕ) ⊆ range s := by
    intro j t
    simp only [mem_insert,mem_singleton] at t
    exact mem_range.mpr (by omega)
  simpa [weight] using sum_le_sum_of_subset (f := b) h

theorem ample_weight (sz : 3 ≤ s) (p : 0 < h) (w : s*D ≤ weight s b) :
    h+critical s ((s-1)*D) ≤ s*h+weight s b := by
  have := Nat.mul_le_mul_right h sz
  rw [ap_critical (by omega)]
  omega

theorem descending_weight (sz : 3 ≤ s) (D : ℕ) :
    s*D ≤ weight s (descending s D) := by
  apply le_trans _ (weight_pair (by omega) _)
  unfold descending
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem ap_unbounded (sz : 3 ≤ s) (p : 0 < h) (D : ℕ) :
    ¬Bounded (fromStart s (descending s D) h) := by
  have t := fromStart_run (descending_shape (by omega : 2 ≤ s) D) p
  exact t.unbounded (t.weight_escape rfl (ample_weight sz p (descending_weight sz D)))

theorem ap_no_base (sz : 3 ≤ s) (p : 0 < h) (D q : ℕ) :
    ¬Automatic q (Hit (fromStart s (descending s D) h)) :=
  (fromStart_run (descending_shape (by omega : 2 ≤ s) D) p).no_base
    (ap_unbounded sz p D) q

theorem three_example :
    RootPeaks (fromStart 3 (descending 3 1) 1) ∧
      ∀ q, ¬Automatic q (Hit (fromStart 3 (descending 3 1) 1)) := by
  have t := fromStart_run (descending_shape (by decide : 2 ≤ 3) 1) (by decide : 0 < 1)
  exact ⟨t.peak_order (ap_unbounded (by decide) (by decide) _),
    ap_no_base (by decide) (by decide) _⟩

end Greedy.Stair
