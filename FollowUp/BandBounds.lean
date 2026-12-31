module

public import FollowUp.BandBudget

/-!
# Geometry of a block and the row in which it starts

All candidate terms are strictly above N/8. A block whose sum is also
a candidate has length at most seven. The same argument gives explicit
thresholds at N/4, N/3 and N/2.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

theorem total_low {a b : ℕ} {W : Finset ℕ}
    (h : W.Nonempty) (hl : ∀ x ∈ W, a < b*x) : W.card*a < b*total W := by
  have p : (∑ _x ∈ W, a) < ∑ x ∈ W, b*x := sum_lt_sum_of_nonempty h hl
  rw [← mul_sum,sum_const] at p
  simpa [total] using p

theorem total_high {a b : ℕ} {W : Finset ℕ}
    (hu : ∀ x ∈ W, b*x ≤ a) : b*total W ≤ W.card*a := by
  have p : (∑ x ∈ W, b*x) ≤ ∑ _x ∈ W, a := sum_le_sum hu
  rw [← mul_sum,sum_const] at p
  simpa [total] using p

theorem proper_low {s : Band} {a N x : ℕ} (h : scale ≤ a*s.lo)
    (sel : s.lo*N < scale*x) : N < a*x := by
  apply (Nat.mul_lt_mul_left scale_pos).mp
  have ha : 0 < a := by
    by_contra! neg
    rw [Nat.eq_zero_of_le_zero neg,zero_mul] at h
    exact (not_le.mpr scale_pos) h
  calc
    _ ≤ a*s.lo*N := Nat.mul_le_mul_right _ h
    _ = a*(s.lo*N) := by ring
    _ < a*(scale*x) := Nat.mul_lt_mul_of_pos_left sel ha
    _ = _ := by ring

theorem proper_high {s : Band} {a N x : ℕ} (h : a*s.hi ≤ scale)
    (sel : scale*x ≤ s.hi*N) : a*x ≤ N := by
  apply (Nat.mul_le_mul_left_iff scale_pos).mp
  calc
    _ = a*(scale*x) := by ring
    _ ≤ a*(s.hi*N) := Nat.mul_le_mul_left _ sel
    _ = a*s.hi*N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem active {s : Band} {N m : ℕ} {W : Finset ℕ} (hw : W.Nonempty)
    (hl : ∀ x ∈ W, s.lo*N < scale*x) (hm : 0 < m) (hz : m*total W ≤ N) :
    m*W.card*s.lo < scale := by
  apply Nat.lt_of_mul_lt_mul_right (a := N)
  calc
    _ = m*(W.card*(s.lo*N)) := by ring
    _ < m*(scale*total W) := Nat.mul_lt_mul_of_pos_left (total_low hw hl) hm
    _ = scale*(m*total W) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hz

theorem overlap {s d : Band} {N : ℕ} {W : Finset ℕ} (hw : W.Nonempty)
    (hl : ∀ x ∈ W, s.lo*N < scale*x) (hu : ∀ x ∈ W, scale*x ≤ s.hi*N)
    (hz : d.selects N (total W)) : s.meets d W.card := by
  constructor
  · have h := lt_of_lt_of_le (total_low hw hl) hz.2.1
    rw [← Nat.mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_right h
  have h := lt_of_lt_of_le hz.1 (total_high hu)
  rw [← Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem Suitable.length_bound {T : List Band} {W : Finset ℕ} {N : ℕ}
    (h : Suitable T) (sub : W ⊆ pool N T) (k : 2 ≤ W.card) (z : total W ≤ N) :
    W.card ≤ 7 ∧ N < 4*total W := by
  have ne : W.Nonempty := card_pos.mp (by omega)
  have hi := total_low (a := N) (b := 8) ne (fun x hx => (h.bounds (sub hx)).1)
  have a := Nat.mul_le_mul_right N k
  refine ⟨?_,by omega⟩
  by_contra! bad
  have := Nat.mul_le_mul_right N bad
  omega

theorem Ordered.compare {T : List Band} {s d : Band} (ho : Ordered T)
    (hs : s ∈ T) (hd : d ∈ T) : s = d ∨ s.hi ≤ d.lo ∨ d.hi ≤ s.lo := by
  induction T with
  | nil => simp at hs
  | cons b t ih =>
    rw [Ordered,List.pairwise_cons] at ho
    rcases List.mem_cons.mp hs with rfl|hs₁ <;> rcases List.mem_cons.mp hd with rfl|hd₁
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (ho.1 d hd₁))
    · exact Or.inr (Or.inr (ho.1 s hs₁))
    exact ih ho.2 hs₁ hd₁

theorem Ordered.accepts {T : List Band} {s : Band} {x N : ℕ} (ho : Ordered T)
    (hs : s ∈ T) (hx : x ∈ pool N T)
    (hl : s.lo*N < scale*x) (hu : scale*x ≤ s.hi*N) :
    s.w.testBit (x%s.p) = true := by
  obtain ⟨d,hd,sel⟩ := mem_pool.mp hx
  rcases ho.compare hs hd with rfl|l|r
  · exact sel.2.2
  · have := Nat.mul_le_mul_right N l
    have := sel.1
    omega
  have := Nat.mul_le_mul_right N r
  have := sel.2.1
  omega

end Greedy.Bands
