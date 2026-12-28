module

public import Conjectures.Dyadic.Primitive

/-!
# Hoàng Xuân Thanh, Conjecture 6.11 (v2.1)

For t = 2^e-2, e ≥ 2, the signed form (-t,t+1) has an infinite greedy
run. The gap word starts at index zero and repeats with least period
exactly the number of entries of G e.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Dyadic

abbrev form (e : ℕ) (he : 2 ≤ e) := pair ((2:ℤ)^e-1) (le_trans (by decide) (P_lb he))

theorem coefficients {e : ℕ} (he : 2 ≤ e) :
    (form e he).d = 1 ∧ (form e he).c 0 = -((2:ℤ)^e-2) ∧
    (form e he).last = ((2:ℤ)^e-2)+1 := by
  simp [form, pair]
  omega

theorem infinite_run {e : ℕ} (he : 2 ≤ e) :
    (form e he).Run (sequence (G e)) :=
  realize _ (G_nonempty he) (fun _ hg => chain_pos hg) (fun n _ hx => inside he n hx)

theorem gaps {e : ℕ} (he : 2 ≤ e) {a : ℕ → ℤ} (ha : (form e he).Run a) (i : ℕ) :
    a (i+1) - a i = (G e)[i % (G e).length]'(Nat.mod_lt _ (G_nonempty he)) := by
  rw [ha.unique (infinite_run he), sequence_gap, letter, dite_eq_left (G_nonempty he)]

/-- Full statement, including existence, least period, length and span. -/
theorem conjecture_6_11 {e : ℕ} (he : 2 ≤ e) :
    (∃! a, (form e he).Run a) ∧
    ((G e).length : ℤ) = ((2:ℤ)^e-2)*(2^e-1) + ((e : ℤ)-2)*2^(e-1) + 1 ∧
    (G e).sum = 2*((2:ℤ)^e-2)*(2^e-1) ∧
    0 < (G e).length ∧
    ∀ a, (form e he).Run a →
      (∀ i, a (i+1) - a i = (G e)[i % (G e).length]'(Nat.mod_lt _ (G_nonempty he))) ∧
      (∀ i, a (i+(G e).length) = a i + 2*((2:ℤ)^e-2)*(2^e-1)) ∧
      (∀ p : ℕ, 0 < p → (∀ i, a (i+p+1) - a (i+p) = a (i+1) - a i) → (G e).length ∣ p) := by
  refine ⟨⟨_, infinite_run he, fun _ ha => ha.unique (infinite_run he)⟩,
    G_length he, G_sum he, G_nonempty he, fun a ha => ⟨gaps he ha, ?_, ?_⟩⟩
  · intro i
    rw [ha.unique (infinite_run he), sequence_shift (G_nonempty he), G_sum he]
  · intro p hp h
    rw [ha.unique (infinite_run he)] at h
    exact G_minimal he hp (fun i => by simpa only [sequence_gap] using h i)

end Greedy.Dyadic
