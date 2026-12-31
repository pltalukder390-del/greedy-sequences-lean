module

public import FollowUp.ThirdsTail
public import FollowUp.OutputSpan

/-!
# Restrictions on the second form under a periodicity hypothesis
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open Several Finset

variable {a : ℕ → ℤ} {F G : Form} {b : ℤ} {i j : ℕ}

theorem Tail.signs (t : Tail a b 0) (h : Run F G a) (lo : b ≤ a j)
    (first : 3 ∣ a j-1) (i : ℕ) : 3 ∣ a (j+i)-sign i := by
  induction i with
  | zero => simpa [sign] using first
  | succ i ih =>
    have p := t.alternate h (lo.trans (h.inc.monotone (show j ≤ j+i by omega)))
    rw [← Nat.add_assoc]
    unfold sign at ih ⊢
    split_ifs at ih ⊢ <;> omega

theorem Tail.test (t : Tail a b 0) (h : Run F G a) (g : Rule G) :
    3 ∣ alternating G := by
  let x := 3*(b.toNat:ℤ)+1
  have lx : b ≤ x := by unfold x; omega
  obtain ⟨j,eq⟩ := (t x lx).mpr (by unfold x; omega)
  have lo : b ≤ a j := eq.symm ▸ lx
  have s := t.signs h lo (by rw [eq]; unfold x; omega)
  have v := t.output h.swap g lo
  have u : 3 ∣ G.value a j - alternating G := by
    unfold Form.value Form.trial alternating
    rw [add_sub_add_comm,← sum_sub_distrib]
    apply dvd_add
    · apply dvd_sum
      intro i _
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (s _) _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (s _) _
  omega

theorem small_head (g : Rule G) (head : 0 < G.c 0) (bound : G.slope ≤ 4)
    (alt : 3 ∣ alternating G) : G.c 0 = 1 ∨ G.c 0 = 2 := by
  let s := (range G.d).erase 0
  have z : 0 ∈ range G.d := mem_range.mpr g.wide
  have pos : ∀ i ∈ s, 0 ≤ G.c i :=
    fun i h => g.nonnegative i (mem_range.mp (mem_of_mem_erase h))
  have p := sum_nonneg pos
  unfold Form.slope at bound
  rw [← sum_erase_add _ G.c z] at bound
  have := g.last
  by_contra! bad
  have none : (∑ i ∈ s, G.c i) = 0 := by unfold s at *; omega
  have eq := (sum_eq_zero_iff_of_nonneg pos).mp none
  have zero : (∑ i ∈ s, G.c i * sign i) = 0 :=
    sum_eq_zero fun i hi => by rw [eq i hi,zero_mul]
  unfold alternating at alt
  rw [← sum_erase_add _ (fun i => G.c i * sign i) z,zero,show sign 0 = 1 by decide] at alt
  have l : G.last = 1 := by unfold s at *; omega
  rw [l] at alt
  unfold s sign at *
  split at alt <;> omega

theorem length_two (g : Rule G) (big : 3 ≤ G.slope) (bound : G.slope ≤ 4)
    (head : 0 < G.c 0) (alt : 3 ∣ alternating G) (degree : G.d=1) :
    G.c 0=2 ∧ G.last=2 := by
  have := g.last
  simp [alternating,degree,sign] at alt
  simp [Form.slope,degree] at big bound
  have close : -2 ≤ G.c 0-G.last ∧ G.c 0-G.last ≤ 2 := by omega
  have eq : G.c 0=G.last := by omega
  omega

end Greedy.Thirds
