module

public import Conjectures.Greedy.Calm
public import Conjectures.Greedy.Packing

/-!
# Bounded gaps for every surviving signed form of sum at least two

The fixed scale L is chosen once. Up to the calm window we retain the
coarse bound B L. Starting at that window we propagate the sharper bound L.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Form

variable {F : Form} {a : ℕ → ℤ}

/-- The additive error in the fourfold packing inequality. -/
def cutoff (F : Form) (B : ℤ) : ℤ := 4 * F.cost * (4 * F.budget B) + 8

theorem cutoff_pos (F : Form) {B : ℤ} (hb : 0 ≤ B) : 0 < F.cutoff B := by
  have := F.budget_pos hb
  have := F.cost_nonneg
  unfold cutoff
  positivity

/-- Every sufficiently long trial interval contains a point not blocked
by an earlier window, as soon as the old gaps are at most B times its length. -/
theorem free_point (ha : StrictMono a) (hs : 2 ≤ F.slope)
    {B L : ℤ} (hb : 0 ≤ B) (hl : F.cutoff B < L) (k : ℕ) (p : ℤ)
    (past : ∀ j, j+1 < k+F.d → a (j+1) - a j ≤ B*L) :
    ∃ x : ℤ, p < x ∧ x ≤ p+L ∧ ∀ i < k, F.value a i ≠ x := by
  let I := (range k).filter fun i => p < F.value a i ∧ F.value a i ≤ p+L
  have hp := F.cutoff_pos hb
  have hspan : ∀ i ∈ I, a (i+F.d) - a i ≤ (F.d : ℤ) * (B*L) := by
    intro i hi
    have hi' := mem_range.mp (mem_filter.mp hi).1
    exact rise _ (fun j _ hj => past j (by omega))
  have hn : ∀ i ∈ I, ∀ j ∈ I, F.value a j - F.value a i ≤ L := by
    intro i hi j hj
    have := (mem_filter.mp hi).2.1
    have := (mem_filter.mp hj).2.2
    omega
  have hcnt := sparse ha hs hb (by omega) I hspan hn
  by_contra! h
  have cover : Ioc p (p+L) ⊆ I.image (F.value a) := by
    intro x hx
    obtain ⟨lo, hi⟩ := mem_Ioc.mp hx
    obtain ⟨i, hi', heq⟩ := h x lo hi
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi', heq.symm ▸ ⟨lo, hi⟩⟩, heq⟩
  have hcard : (Ioc p (p+L)).card ≤ I.card := (card_le_card cover).trans card_image_le
  rw [Int.card_Ioc] at hcard
  unfold cutoff at hl
  omega

/-- If a trial window is sufficiently short relative to its height, its
new output is strictly above every term considered so far. -/
theorem trial_high (ha : StrictMono a) (hs : 2 ≤ F.slope)
    {k : ℕ} {x : ℤ} (positive : 0 < x) (hprev : ∀ i < F.d, a (k+i) ≤ x)
    (scale : (F.cost+1) * (x-a k) < a k) :
    x < F.trial a k x := by
  by_cases hd : F.d = 0
  · simp only [slope, hd, range_zero, sum_empty, zero_add] at hs
    simp only [trial, hd, range_zero, sum_empty, zero_add]
    linarith [mul_le_mul_of_nonneg_right hs positive.le]
  have hlow : a k ≤ x := by simpa using hprev 0 (by omega)
  have e := (abs_le.mp (trial_error (F := F) ha k x hlow hprev)).1
  have c := F.cost_nonneg
  have hpos := mul_nonneg (show 0 ≤ F.cost+1 by omega) (sub_nonneg.mpr hlow)
  linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ a k by omega)]

/-- The current gap is at most L if we have the coarse bound on the
entire past and the sharper bound on just the most recent gaps. -/
theorem Path.next (h : F.Path a) (hs : 2 ≤ F.slope)
    {B L : ℤ} (hb : 0 ≤ B) (hl : F.cutoff B < L)
    {i k : ℕ} (hk : k+F.d = i+1)
    (scale : (F.cost+1) * ((F.d : ℤ)*L) < a k)
    (past : ∀ j, j < i → a (j+1) - a j ≤ B*L)
    (recent : ∀ j, k ≤ j → j < i → a (j+1) - a j ≤ L) :
    a (i+1) - a i ≤ L ∧ F.Legal a k (a (i+1)) := by
  obtain ⟨x, xp, xq, old⟩ := free_point h.inc hs hb hl k (a i) (fun j hj => past j (by omega))
  have hx : ∀ l < F.d, a (k+l) ≤ x :=
    fun l hl => (h.inc.monotone (by omega : k+l ≤ i)).trans xp.le
  have high : x < F.trial a k x := by
    by_cases hd : F.d = 0
    · have xpos := lt_trans (h.pos i) xp
      simp only [slope, hd, range_zero, sum_empty, zero_add] at hs
      simp only [trial, hd, range_zero, sum_empty, zero_add]
      linarith [mul_le_mul_of_nonneg_right hs xpos.le]
    have hdist := rise (p := a) (x := k) (B := L) (F.d-1)
      (fun j hj hj' => recent j hj (by omega))
    rw [show k+(F.d-1) = i by omega, Nat.cast_sub (by omega : 1 ≤ F.d), Nat.cast_one] at hdist
    have span : x - a k ≤ (F.d : ℤ)*L := by linarith
    exact trial_high h.inc hs ((h.pos i).trans xp) hx (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left span (by have := F.cost_nonneg; omega)) scale)
  have ok : F.Legal a k x := by
    refine ⟨old, high.ne', ?_⟩
    intro j hj
    have := h.inc.monotone (show j ≤ i by omega)
    omega
  have prior : previous a (k+F.d) < x := by simpa [previous, hk] using xp
  have low := h.least k x prior ok
  have good := h.ready k x prior ok
  rw [hk] at low good
  exact ⟨by omega, good⟩

/-- An explicit starting index depending only on the form. -/
def startIndex (F : Form) : ℕ :=
  let K := (F.cost+1) * (F.d : ℤ) + 1
  (8 * (F.d : ℤ) * K * K).toNat * F.d + F.d + (K * (F.cutoff (4*K) + 1)).toNat + 1

/-- An effective bound, polynomial in the coefficient norm and number of variables. -/
def gapBound (F : Form) : ℤ := 8 * (F.startIndex : ℤ)

/-- A capped choice of L keeps the bound independent of the sequence.
The cap is automatic in the first 2N steps by the elementary linear estimate. -/
theorem Path.envelope (h : F.Path a) (hs : 2 ≤ F.slope) :
    (0 < F.gapBound ∧ ∀ i, a (i+1) - a i ≤ F.gapBound) ∧
    ∀ k, 2*F.startIndex < k+F.d → F.Legal a k (a (k+F.d)) := by
  let K := (F.cost+1) * (F.d : ℤ) + 1
  let B := 4*K
  let N := (8 * (F.d : ℤ) * K * K).toNat * F.d + F.d + (K * (F.cutoff B + 1)).toNat + 1
  let G := 8 * (N : ℤ)
  change (0 < G ∧ ∀ i, a (i+1) - a i ≤ G) ∧ ∀ k, 2*N < k+F.d → F.Legal a k (a (k+F.d))
  have hc := F.cost_nonneg
  have hk : 1 ≤ K := by
    have := mul_nonneg (show 0 ≤ F.cost+1 by omega) (Int.natCast_nonneg F.d)
    unfold K
    omega
  have hk' : 0 < K := by omega
  have hb : 1 ≤ B := by unfold B; omega
  have hc' := F.cutoff_pos (show 0 ≤ B by omega)
  have hn : K * (F.cutoff B + 1) ≤ (N : ℤ) := by unfold N; omega
  have hbig : F.cutoff B < G := by
    have := mul_le_mul_of_nonneg_right hk (show 0 ≤ F.cutoff B + 1 by omega)
    unfold G
    omega
  have first (j : ℕ) (hj : j+1 ≤ 2*N) : a (j+1) - a j ≤ G := by
    have := h.coarse j
    unfold G
    omega
  obtain ⟨n, hn', hend, calm⟩ := h.calm K hk N (by unfold N; omega)
  let L := min (a n / K) G
  have high : K * (F.cutoff B + 1) ≤ a n := by have := h.growth n; omega
  have hl : F.cutoff B < L := by
    have h' : F.cutoff B + 1 ≤ a n / K :=
      (Int.le_ediv_iff_mul_le hk').mpr (by rw [mul_comm]; exact high)
    unfold L
    omega
  have hpos : 0 < L := by omega
  have hstart : a (n+F.d) - a n ≤ a n / K :=
    (Int.le_ediv_iff_mul_le hk').mpr (by rw [mul_comm]; exact calm)
  have hmul : K * L ≤ a n := by
    rw [mul_comm]
    exact (Int.le_ediv_iff_mul_le hk').mp (min_le_left _ _)
  have hsmall : L ≤ B*L := by simpa using mul_le_mul_of_nonneg_right hb hpos.le
  have hinit (j : ℕ) (hj : j < n) : a (j+1) - a j ≤ B*L := by
    by_cases hcap : a n / K ≤ G
    · have : a n < (L+1)*K := (Int.ediv_lt_iff_lt_mul hk').mp (by
        unfold L; omega)
      have ha : a n ≤ B*L := by
        unfold B
        linarith [mul_le_mul_of_nonneg_left (show 1 ≤ L by omega) hk'.le]
      have := h.inc.monotone (show j+1 ≤ n by omega)
      have := h.pos j
      omega
    · have := first j (by omega)
      apply le_trans _ hsmall
      unfold L
      omega
  have tail (i : ℕ) : n ≤ i → a (i+1) - a i ≤ L ∧
      (2*N < i+1 → F.Legal a (i+1-F.d) (a (i+1))) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      by_cases he : i+1 ≤ n+F.d
      · refine ⟨?_, fun _ => by omega⟩
        have := h.inc.monotone he
        have := h.inc.monotone hi
        have := first i (by omega)
        unfold L
        omega
      let k := i+1-F.d
      have hkn : n ≤ k := by unfold k; omega
      have hscale : (F.cost+1) * ((F.d : ℤ)*L) < a k := by
        have := h.inc.monotone hkn
        unfold K at hmul
        linarith
      suffices hh : a (i+1) - a i ≤ L ∧ F.Legal a k (a (i+1)) from ⟨hh.1,fun _ => hh.2⟩
      apply h.next hs (show 0 ≤ B by omega) hl (show k+F.d = i+1 by unfold k; omega) hscale
      · intro j hj
        by_cases hnj : n ≤ j
        · exact (ih j hj hnj).1.trans hsmall
        exact hinit j (by omega)
      · exact fun j hj hj' => (ih j hj' (hkn.trans hj)).1
  refine ⟨⟨by omega, fun i => ?_⟩, fun k hk => ?_⟩
  · by_cases hi : n ≤ i
    · exact (tail i hi).1.trans (min_le_right _ _)
    exact first i (by omega)
  · have hh := (tail (k+F.d-1) (by omega)).2 (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k+F.d), Nat.add_sub_cancel] at hh

/-- Effective uniform bound on a surviving run. -/
theorem effective_gaps (h : F.Run a) (hs : 2 ≤ F.slope) :
    0 < F.gapBound ∧ ∀ i, a (i+1) - a i ≤ F.gapBound :=
  (h.path.envelope hs).1

/-- Conjecture 1.17 (Thanh, v2.1). This covers every gap, including the initial segment. -/
theorem bounded_gaps (h : F.Run a) (hs : 2 ≤ F.slope) :
    ∃ G : ℤ, 0 < G ∧ ∀ i, a (i+1) - a i ≤ G :=
  ⟨F.gapBound, effective_gaps h hs⟩

end Greedy.Form
