module

public import Conjectures.Nonpositive.Negative

/-!
# Negative coefficient sums: a finite test and a cofinite set of terms

The finite test is the same as for coefficient sum at least two. Every
surviving negative-sum sequence becomes consecutive. All constants are
computed from the form, without an oracle for the infinite sequence.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Form

variable {F : Form} {a : ℕ → ℤ}

theorem survives_iff_negative (F : Form) (hs : F.slope < 0) :
    F.survives = true ↔ ∃ a, F.Run a := by
  unfold survives
  by_cases hl : F.last = 1
  · rw [ite_eq_left hl,decide_eq_true_eq]
    have hc := F.compute_path
    constructor
    · intro h
      refine ⟨_,hc.init,hc.first,hc.inc,?_,hc.least⟩
      intro k
      by_cases hk : k+F.d ≤ 2*F.startIndex
      · by_contra bad
        exact h k (by omega) hk ((hc.dead_iff k).mp bad).2
      exact (hc.negative_tail hs k (by omega)).1
    · rintro ⟨a,ha⟩ k _ _ hz
      rw [ha.eq_compute] at ha
      exact (hc.dead_iff k).mpr ⟨hl,hz⟩ (ha.accepts k)
  · rw [ite_eq_right hl]
    exact iff_of_true rfl ⟨_,F.survives_of_last hl⟩

theorem survives_iff_outside (F : Form) (h₀ : F.slope ≠ 0) (h₁ : F.slope ≠ 1) :
    F.survives = true ↔ ∃ a, F.Run a := by
  by_cases hs : F.slope < 0
  · exact F.survives_iff_negative hs
  exact F.survives_iff (by omega)

/-- After processing the early windows all that matters is a bound on
their outputs. No enumeration of a potentially large initial set is needed
to use this lemma for a particular run. -/
theorem negative_gap (h : F.Run a) (hs : F.slope < 0)
    {i : ℕ} (hi : 2*F.startIndex ≤ i) (height : F.cost * a (2*F.startIndex) ≤ a i) :
    a (i+1)-a i = 1 := by
  let n := 2*F.startIndex
  let k := i+1-F.d
  have hd : F.d ≤ F.startIndex := by dsimp only [startIndex]; omega
  have he : k+F.d = i+1 := by unfold k; omega
  have old (j : ℕ) (_ : j < k) : F.value a j ≠ a i+1 := by
    by_cases hj : j+F.d ≤ n
    · have hv := (abs_le.mp (value_error (F := F) h.inc j)).2
      have := h.inc.monotone hj
      have hn := mul_nonpos_of_nonpos_of_nonneg hs.le (h.pos j).le
      have hu := mul_le_mul_of_nonneg_left
        (show a (j+F.d)-a j ≤ a n by have := h.pos j; omega) F.cost_nonneg
      unfold n at *
      omega
    have hneg := (h.path.negative_tail hs j (by unfold n at hj; omega)).2.1
    have := h.pos i
    omega
  have hlt := h.inc (show i < i+1 by omega)
  have tr := (h.path.negative_tail hs k (by omega)).2.2
  rw [he,Nat.add_sub_cancel] at tr
  have hv := tr (a i+1) (by omega) (by omega)
  have ok : F.Legal a k (a i+1) :=
    ⟨old,by have := h.pos i; omega,fun j _ => (hv.trans (h.pos _)).ne⟩
  have le := h.least k (a i+1) (by simp [he]) ok
  rw [he] at le
  omega

def settled (F : Form) : ℕ :=
  2*F.startIndex + (F.cost * F.compute (2*F.startIndex)).toNat

theorem negative_consecutive (h : F.Run a) (hs : F.slope < 0) :
    ∀ i ≥ F.settled, a (i+1) = a i + 1 := by
  intro i hi
  have hg := h.growth i
  unfold settled at hi
  rw [← h.eq_compute] at hi
  have := negative_gap h hs (i := i) (by omega) (by omega)
  omega

theorem negative_cofinite (h : F.Run a) (hs : F.slope < 0) :
    ∀ z : ℤ, a F.settled ≤ z → Occurs a z := by
  have tail (r : ℕ) : a (F.settled+r) = a F.settled + r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← Nat.add_assoc,negative_consecutive h hs _ (by omega),ih]
      omega
  intro z hz
  exact ⟨F.settled+(z-a F.settled).toNat,by rw [tail]; omega⟩

end Greedy.Form
