module

public import Conjectures.Greedy.Model

/-!
# How many old outputs can hit an interval?

Short windows are separated in the coordinate S a(i). For long windows,
the coordinate used for packing is P(i) = a(i) + ... + a(i+d-1).
Its forward difference is the entire window span. This accounts for
overlaps without assuming any monotonicity or injectivity of the outputs.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Form

private theorem witnesses (s : Finset ℕ) (p : ℕ → ℤ) (D : ℤ)
    (step : ∀ i ∈ s, ∀ j ∈ s, i < j → D ≤ p j - p i) (hne : s.Nonempty) :
    ∃ i ∈ s, ∃ j ∈ s, ((s.card : ℤ) - 1) * D ≤ p j - p i := by
  induction s using Finset.induction_on_max with
  | empty => simp at hne
  | insert z s gt ih =>
    have hz : z ∉ s := fun hz => (lt_irrefl z) (gt z hz)
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst s
      exact ⟨z, by simp, z, by simp, by simp⟩
    obtain ⟨i, hi, j, hj, bound⟩ :=
      ih (fun i hi j hj hij => step i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij) hs
    refine ⟨i, mem_insert_of_mem hi, z, mem_insert_self _ _, ?_⟩
    have extra := step j (mem_insert_of_mem hj) z (mem_insert_self _ _) (gt _ hj)
    rw [card_insert_of_notMem hz, Nat.cast_add, Nat.cast_one]
    linarith

theorem packing (s : Finset ℕ) (p : ℕ → ℤ) (D W : ℤ) (hd : 0 ≤ D) (hw : 0 ≤ W)
    (step : ∀ i ∈ s, ∀ j ∈ s, i < j → D ≤ p j - p i)
    (diam : ∀ i ∈ s, ∀ j ∈ s, p j - p i ≤ W) :
    ((s.card : ℤ) - 1) * D ≤ W := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst s
    simp only [card_empty, Nat.cast_zero, zero_sub, neg_one_mul]
    omega
  obtain ⟨i, hi, j, hj, hb⟩ := witnesses s p D step hs
  exact hb.trans (diam i hi j hj)

def potential (d : ℕ) (a : ℕ → ℤ) (i : ℕ) : ℤ := ∑ l ∈ range d, a (i+l)

theorem potential_step (d : ℕ) (a : ℕ → ℤ) (i : ℕ) :
    potential d a (i+1) - potential d a i = a (i+d) - a i := by
  have hs : (∑ l ∈ range d, a (i+l)) + a (i+d) =
      (∑ l ∈ range d, a (i+1+l)) + a i := by
    rw [← sum_range_succ (fun l => a (i+l)) d, sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
  unfold potential
  omega

variable {F : Form} {a : ℕ → ℤ}

theorem potential_mono (ha : StrictMono a) (d : ℕ) :
    Monotone (potential d a) := by
  intro i j hij
  exact sum_le_sum (fun l _ => ha.monotone (Nat.add_le_add_right hij l))

private theorem output_diam (ha : StrictMono a)
    {i j : ℕ} {L H : ℤ} (hi : a (i+F.d) - a i ≤ H) (hj : a (j+F.d) - a j ≤ H)
    (hy : F.value a j - F.value a i ≤ L) :
    F.slope * a j - F.slope * a i ≤ L + 2 * F.cost * H := by
  have ei := abs_le.mp ((value_error (F := F) ha i).trans
    (mul_le_mul_of_nonneg_left hi F.cost_nonneg))
  have ej := abs_le.mp ((value_error (F := F) ha j).trans
    (mul_le_mul_of_nonneg_left hj F.cost_nonneg))
  linarith [ei.2, ej.1]

private theorem potential_diam (ha : StrictMono a) (hs : 2 ≤ F.slope)
    {i j : ℕ} {L H : ℤ} (hl : 0 ≤ L) (hh : 0 ≤ H)
    (hi : a (i+F.d) - a i ≤ H) (hj : a (j+F.d) - a j ≤ H)
    (hy : F.value a j - F.value a i ≤ L) :
    potential F.d a j - potential F.d a i ≤ (F.d : ℤ) * (L + (2*F.cost+1)*H) := by
  have hcost := F.cost_nonneg
  have hab : a j - a i ≤ L + 2*F.cost*H := by
    by_cases h : a j - a i ≤ 0
    · exact h.trans (by positivity)
    have he := output_diam ha hi hj hy
    have he' := mul_le_mul_of_nonneg_right hs (show 0 ≤ a j - a i by omega)
    linarith
  unfold potential
  rw [← sum_sub_distrib]
  have hb : (∑ l ∈ range F.d, (a (j+l) - a (i+l))) ≤
      ∑ _l ∈ range F.d, (L + (2*F.cost+1)*H) := by
    refine sum_le_sum (fun l hmem => ?_)
    have hl' := mem_range.mp hmem
    have hu := ha.monotone (show j+l ≤ j+F.d by omega)
    have hv := ha.monotone (show i ≤ i+l by omega)
    linarith
  simpa [Finset.sum_const] using hb

/-- For a bound B*L on old gaps, long windows are cut off at four
times this quantity. It is independent of the candidate interval length L. -/
def budget (F : Form) (B : ℤ) : ℤ :=
  (F.d : ℤ) * (1 + (2*F.cost+1) * ((F.d : ℤ)*B)) + 1

theorem budget_pos (F : Form) {B : ℤ} (hb : 0 ≤ B) : 0 < F.budget B := by
  have := F.cost_nonneg
  unfold budget
  positivity

/-- A uniform local sparsity estimate. The set I may be any collection of
start indices whose outputs lie in an interval of length at most L. -/
theorem sparse (ha : StrictMono a) (hs : 2 ≤ F.slope)
    {B L : ℤ} (hb : 0 ≤ B) (hl : 0 ≤ L) (I : Finset ℕ)
    (width : ∀ i ∈ I, a (i+F.d) - a i ≤ (F.d : ℤ) * (B*L))
    (near : ∀ i ∈ I, ∀ j ∈ I, F.value a j - F.value a i ≤ L) :
    4 * (I.card : ℤ) ≤ 3 * L + 4 * F.cost * (4 * F.budget B) + 8 := by
  let D := F.budget B
  let R := 4 * D
  let short := fun i => a (i+F.d) - a i ≤ R
  have hd : 0 < D := F.budget_pos hb
  have hc := F.cost_nonneg
  have hr : 0 ≤ R := by unfold R; positivity
  have hshort : ((((I.filter short).card : ℤ) - 1) * 2) ≤ L + 2 * F.cost * R := by
    apply packing _ (fun i => F.slope * a i) _ _ (by decide) (by positivity)
    · intro i _ j _ hij
      have hh := mul_le_mul_of_nonneg_left
        (show (1 : ℤ) ≤ a j - a i by have := ha hij; omega)
        (show 0 ≤ F.slope by omega)
      linarith
    · intro i hi j hj
      obtain ⟨hi, hi'⟩ := mem_filter.mp hi
      obtain ⟨hj, hj'⟩ := mem_filter.mp hj
      exact output_diam ha hi' hj' (near i hi j hj)
  have hlong : ((((I.filter (fun i => ¬short i)).card : ℤ) - 1) * R) ≤ D * L := by
    apply packing _ (potential F.d a) _ _ hr (by positivity)
    · intro i hi j _ hij
      have hx : ¬a (i+F.d) - a i ≤ R := (mem_filter.mp hi).2
      have hy := potential_mono ha F.d (show i+1 ≤ j by omega)
      have hz := potential_step F.d a i
      omega
    · intro i hi j hj
      have hi' := (mem_filter.mp hi).1
      have hj' := (mem_filter.mp hj).1
      refine (potential_diam ha hs hl (by positivity) (width i hi') (width j hj')
        (near i hi' j hj')).trans ?_
      dsimp [D, budget]
      linarith
  have hlong' : 4 * (((I.filter (fun i => ¬short i)).card : ℤ) - 1) ≤ L := by
    apply le_of_mul_le_mul_left _ hd
    unfold R at hlong
    linarith
  have htot := card_filter_add_card_filter_not (s := I) short
  have heq : ((I.filter short).card : ℤ) +
      ((I.filter (fun i => ¬short i)).card : ℤ) = (I.card : ℤ) := by omega
  change 4 * (I.card : ℤ) ≤ 3 * L + 4 * F.cost * R + 8
  linarith

end Greedy.Form
