module

public import Conjectures.Greedy.Bounded

/-!
# From bounded gaps to a finite-window rule

For a sufficiently large y, the failure to select y is equivalent to
the existence of a completed window of value y. The finitely many initial
exceptions will be recorded explicitly in the automaton.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy

def Occurs (a : ℕ → ℤ) (y : ℤ) : Prop := ∃ i, a i = y

/-- Agreement is about the whole set of terms, with the empty left tail. -/
def Agree (a : ℕ → ℤ) (R p q : ℤ) : Prop :=
  ∀ z : ℤ, |z| ≤ R → (Occurs a (p+z) ↔ Occurs a (q+z))

theorem Agree.symm {a : ℕ → ℤ} {R p q : ℤ} (h : Agree a R p q) :
    Agree a R q p := fun z hz => (h z hz).symm

namespace Form

variable {F : Form} {a : ℕ → ℤ} {G : ℤ}

/-- Any missing integer above this threshold is the value of an old
window. Only the converse uses the explicit avoidance of future terms. -/
theorem hole_iff (h : F.Run a) (hs : 2 ≤ F.slope)
    (hg : 0 < G) (gaps : ∀ i, a (i+1) - a i ≤ G)
    {y : ℤ} (hy : (F.cost+2) * ((F.d : ℤ)*G) + F.d < y) :
    ¬ Occurs a y ↔ ∃ k, F.value a k = y := by
  have hc := F.cost_nonneg
  have hw : 0 ≤ (F.cost+2) * ((F.d : ℤ)*G) := by positivity
  refine ⟨fun missing => ?_, ?_⟩
  · have hex : ∃ n, y < a n := ⟨y.toNat, by have := h.growth y.toNat; omega⟩
    let n := Nat.find hex
    have above : y < a n := Nat.find_spec hex
    have below : ∀ i < n, a i < y := by
      intro i hi
      have hh : ¬ y < a i := Nat.find_min hex hi
      exact lt_of_le_of_ne (le_of_not_gt hh) (fun e => missing ⟨i, e⟩)
    have hd : F.d ≤ n := by
      by_contra! ht
      rw [h.init n ht] at above
      omega
    let k := n-F.d
    have hk : k + F.d = n := Nat.sub_add_cancel hd
    have prior : (if k+F.d = 0 then 0 else a (k+F.d-1)) < y := by
      rw [hk]
      split
      · omega
      · exact below _ (by omega)
    have win := rise (p := a) (B := G) (x := k) F.d (fun j _ _ => gaps j)
    rw [hk] at win
    have hi : y < F.trial a k y := by
      refine trial_high h.inc hs (by omega) (fun i hi => (below _ (by omega)).le) ?_
      have hle := mul_le_mul_of_nonneg_left
        (show y-a k ≤ (F.d : ℤ)*G by omega) (show 0 ≤ F.cost+1 by omega)
      linarith
    by_contra! avoid
    have ok : F.Legal a k y := by
      refine ⟨fun j _ => avoid j, hi.ne', ?_⟩
      exact fun i hidx => (lt_trans (below i (by omega)) hi).ne'
    have := h.least k y prior ok
    rw [hk] at this
    omega
  · rintro ⟨k, rfl⟩ ⟨i, hi⟩
    exact h.avoids k i hi.symm

/-- Translating a consecutive string of terms inside matching windows
leaves it consecutive. Agreement at the selected points alone would not
suffice. -/
theorem translate_block (ha : StrictMono a) {R p q : ℤ}
    (same : Agree a R p q) {k d : ℕ}
    (inside : ∀ i ≤ d, |a (k+i) - p| ≤ R) :
    ∃ j, ∀ i ≤ d, a (j+i) = a (k+i) + (q-p) := by
  have point (i : ℕ) (hi : i ≤ d) : Occurs a (a (k+i) + (q-p)) := by
    have hx : Occurs a (p+(a (k+i) - p)) := ⟨k+i, by ring⟩
    rw [show a (k+i) + (q-p) = q+(a (k+i) - p) by ring]
    exact (same _ (inside i hi)).mp hx
  obtain ⟨j, hj⟩ := point 0 (by omega)
  refine ⟨j, fun i hi => ?_⟩
  induction i with
  | zero => exact hj
  | succ i ih =>
    have hprev := ih (by omega)
    obtain ⟨l, hl⟩ := point (i+1) hi
    have hinc := ha (show k+i < k+(i+1) by omega)
    have hlt : j+i < l := ha.lt_iff_lt.mp (by omega)
    have hu := ha.monotone (show j+(i+1) ≤ l by omega)
    have hv := ha (show j+i < j+(i+1) by omega)
    have hw : |a (j+(i+1)) - q| ≤ R := by
      have b₁ := (abs_le.mp (inside i (by omega))).1
      have b₂ := (abs_le.mp (inside (i+1) hi)).2
      exact abs_le.mpr (by omega)
    have cur : Occurs a (q+(a (j+(i+1)) - q)) := ⟨j+(i+1), by ring⟩
    obtain ⟨r, hr⟩ := (same _ hw).mpr cur
    have hgt : k+i < r := ha.lt_iff_lt.mp (by omega)
    have := ha.monotone (show k+(i+1) ≤ r by omega)
    change a (j+(i+1)) = a (k+(i+1)) + (q-p)
    omega

theorem translate_value {k j : ℕ} {s : ℤ}
    (he : ∀ i ≤ F.d, a (j+i) = a (k+i) + s) :
    F.value a j = F.value a k + F.slope * s := by
  have he' : (∑ i ∈ range F.d, F.c i * a (j+i)) =
      ∑ i ∈ range F.d, F.c i * (a (k+i) + s) := by
    apply sum_congr rfl
    intro i hi
    rw [he i (mem_range.mp hi).le]
  unfold value trial slope
  rw [he', he _ le_rfl]
  simp only [mul_add, add_mul, sum_add_distrib, sum_mul]
  ring

/-- A radius large enough to cover the input windows for every child bit. -/
def radius (F : Form) (G : ℤ) : ℤ :=
  (F.cost+2) * ((F.d : ℤ)*G) + F.slope + F.d + 1

theorem radius_pos (hs : 2 ≤ F.slope) (hg : 0 < G) : 0 < F.radius G := by
  have := F.cost_nonneg
  unfold radius
  positivity

/-- If an old output is near S p then its entire input lies near p. -/
theorem within_radius (h : F.Run a) (hs : 2 ≤ F.slope)
    (gaps : ∀ i, a (i+1) - a i ≤ G)
    {p u : ℤ} (hu : |u| ≤ F.radius G + F.slope)
    {k : ℕ} (he : F.value a k = F.slope*p + u) :
    ∀ i ≤ F.d, |a (k+i) - p| ≤ F.radius G := by
  have hw := rise (p := a) (B := G) (x := k) F.d (fun j _ _ => gaps j)
  have eh := (value_error (F := F) h.inc k).trans
    (mul_le_mul_of_nonneg_left hw F.cost_nonneg)
  have key : 2 * |a k - p| ≤ F.cost * ((F.d : ℤ)*G) + (F.radius G + F.slope) := by
    calc
      _ ≤ F.slope * |a k - p| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ = |F.slope * (a k - p)| := by
        rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ F.slope)]
      _ = |-(F.value a k - F.slope * a k) + u| := by rw [he]; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) hu)
  intro i hi
  have hi' := h.inc.monotone (show k+i ≤ k+F.d by omega)
  have h₀ := h.inc.monotone (show k ≤ k+i by omega)
  have bound := abs_le.mp (show |a k-p| ≤ F.radius G - (F.d : ℤ)*G by
    unfold radius at *
    linarith [Int.natCast_nonneg F.d])
  exact abs_le.mpr (by omega)

private theorem transfer (h : F.Run a) (hs : 2 ≤ F.slope)
    (gaps : ∀ i, a (i+1) - a i ≤ G)
    {p q u : ℤ} (same : Agree a (F.radius G) p q)
    (hu : |u| ≤ F.radius G + F.slope)
    (e : ∃ k, F.value a k = F.slope*p+u) :
    ∃ j, F.value a j = F.slope*q+u := by
  obtain ⟨k,hk⟩ := e
  obtain ⟨j, hj⟩ := translate_block h.inc same (within_radius h hs gaps hu hk)
  exact ⟨j, by rw [translate_value hj, hk]; ring⟩

theorem agree_child (h : F.Run a) (hs : 2 ≤ F.slope)
    (hg : 0 < G) (gaps : ∀ i, a (i+1) - a i ≤ G)
    {p q r : ℤ} (hp : F.radius G ≤ p) (hq : F.radius G ≤ q)
    (same : Agree a (F.radius G) p q) (hr : 0 ≤ r) (hr' : r < F.slope) :
    Agree a (F.radius G) (F.slope*p+r) (F.slope*q+r) := by
  intro z hz
  have hu : |r+z| ≤ F.radius G + F.slope := by
    have := abs_le.mp hz
    exact abs_le.mpr (by omega)
  have large (t : ℤ) (ht : F.radius G ≤ t) :
      (F.cost+2) * ((F.d : ℤ)*G) + F.d < F.slope*t + (r+z) := by
    have := radius_pos hs hg
    have hmul := mul_le_mul_of_nonneg_right hs (show 0 ≤ t by omega)
    have low := (abs_le.mp hz).1
    unfold radius at ht low
    linarith
  rw [add_assoc, add_assoc (F.slope*q), ← not_iff_not,
    hole_iff h hs hg gaps (large p hp), hole_iff h hs hg gaps (large q hq)]
  exact ⟨transfer h hs gaps same hu, transfer h hs gaps same.symm hu⟩

end Form
end Greedy
