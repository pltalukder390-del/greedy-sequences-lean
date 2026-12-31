module

public import FollowUp.ThirdsGrid

/-!
# The first omission and the initial segment

For arbitrary nonnegative rules the first integer not selected is the
smaller of the two outputs on consecutive initial inputs. This gives an
exact test for the validity of an initial segment imposed in advance.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open Several Finset

def initial (F : Form) : ℤ := F.value (fun i => (i:ℤ)+1) 0

variable {F G : Form} {a : ℕ → ℤ} {b : ℕ} {x : ℤ}

theorem early (f : Rule F) : (F.d:ℤ)+1 < initial F := by
  have v := f.forward.above (fun i => (i:ℤ)+1) (by intro i; omega) 0 ((F.d:ℤ)+1) (by omega)
  simpa [initial,Form.value] using v

theorem output_ge (h : Run F G a) (f : Rule F) (out : Output F a x) :
    initial F ≤ x := by
  obtain ⟨i,rfl⟩ := out
  apply le_trans _ ((f.ordered h.inc).monotone (Nat.zero_le i))
  simp only [initial,Form.value,Form.trial,zero_add]
  exact add_le_add (sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (h.growth j) (f.nonnegative j (mem_range.mp hj)))
    (mul_le_mul_of_nonneg_left (h.growth _) f.last.le)

theorem consecutive (h : Run F G a) (f : Rule F) (g : Rule G) (i : ℕ)
    (hi : (i:ℤ)+1 < min (initial F) (initial G)) : a i = (i:ℤ)+1 := by
  induction i with
  | zero => simpa using h.first
  | succ i ih =>
    have before := ih (by omega)
    have lo := h.growth (i+1)
    by_contra bad
    have miss : ¬ Occurs a ((i:ℤ)+2) := h.between (i := i) (by omega) (by omega)
    rcases h.cover f g (by omega) miss with u|v
    · have := output_ge h f u; omega
    have := output_ge h.swap g v
    omega

theorem initial_missed (h : Run F G a) (f : Rule F) (g : Rule G)
    (le : initial F ≤ initial G) : ¬ Occurs a (initial F) := by
  have step := early f
  have e : F.value a 0 = initial F := by
    simp only [initial,Form.value,Form.trial,zero_add]
    rw [consecutive h f g F.d (by omega)]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [consecutive h f g i (by omega)]
  rintro ⟨i,ei⟩
  exact h.avoids f.wide 0 i (e.trans ei.symm)

theorem first_missing (h : Run F G a) (f : Rule F) (g : Rule G) :
    ¬ Occurs a (min (initial F) (initial G)) ∧
    ∀ x : ℤ, 0 < x → x < min (initial F) (initial G) → Occurs a x := by
  constructor
  · rcases le_total (initial F) (initial G) with le|le
    · rw [min_eq_left le]; exact initial_missed h f g le
    rw [min_eq_right le]; exact initial_missed h.swap g f le
  intro y pos lt
  exact ⟨(y-1).toNat,(consecutive h f g _ (by omega)).trans (by omega)⟩

theorem prefix_iff (h : Run F G a) (f : Rule F) (g : Rule G) :
    (∀ i < b, a i = (i:ℤ)+1) ↔ (b:ℤ) < min (initial F) (initial G) := by
  refine ⟨?_,fun v i lt => consecutive h f g i (by omega)⟩
  intro p
  have := early f
  have := early g
  by_contra! bad
  exact (first_missing h f g).1
    ⟨(min (initial F) (initial G)-1).toNat,(p _ (by omega)).trans (by omega)⟩

theorem marked_initial {d : ℕ} {L : List ℕ} (hd : 0 < d) (hl : ∀ i ∈ L, i ≤ d) :
    initial (marks d L) = (d:ℤ)+2+(L.map fun (i : ℕ) => (i:ℤ)+1).sum := by
  have v := marked_score hd hl (fun i => (i:ℤ)+1)
  simp only [initial,Form.value,Form.trial,zero_add]
  unfold score at v
  rw [v]
  ring

end Greedy.Thirds
