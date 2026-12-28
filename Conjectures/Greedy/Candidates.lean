module

public import Conjectures.Greedy.Model

/-!
# A finite search at each step

This file does not presuppose survival. Even on a prefix with no legal
continuation the search can terminate, and the auxiliary path advances
by one. An actual run is a special case of such a path.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Form

variable {F : Form} {a : ℕ → ℤ}

def previous (a : ℕ → ℤ) (n : ℕ) := if n = 0 then 0 else a (n-1)

def searchWidth (n : ℕ) : ℤ := 2*(n : ℤ)+2

/-- At most k old outputs, one fixed point, and k+d old terms obstruct
the trial interval. This is valid for an arbitrary history and left endpoint. -/
theorem small_candidate {k : ℕ} {z : ℤ} (hne : F.trial a k z ≠ z) (p : ℤ) :
    ∃ x : ℤ, p < x ∧ x ≤ p + searchWidth (k+F.d) ∧ F.Legal a k x := by
  let I := Ioc p (p+searchWidth (k+F.d))
  let old := (range k).image (F.value a)
  let fixed := I.filter (fun x => F.trial a k x = x)
  let past := (range (k+F.d)).image a
  let hit := I.filter (fun x => F.trial a k x ∈ past)
  have h₁ : old.card ≤ k := card_image_le.trans (le_of_eq (card_range k))
  have h₂ : fixed.card ≤ 1 := by
    apply card_le_one.mpr
    exact fun x hx y hy => fixed_unique hne (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have h₃ : hit.card ≤ k+F.d := by
    have hsub : hit.image (F.trial a k) ⊆ past := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hx).2
    rw [← card_image_of_injective hit (F.trial_injective a k)]
    exact (card_le_card hsub).trans (card_image_le.trans (le_of_eq (card_range _)))
  by_contra! h
  have cover : I ⊆ (old ∪ fixed) ∪ hit := by
    intro x hx
    obtain ⟨lo, hi⟩ := mem_Ioc.mp hx
    by_contra hn
    rw [mem_union, mem_union] at hn
    apply h x lo hi
    refine ⟨fun i hi he => hn (.inl (.inl (mem_image.mpr ⟨i, mem_range.mpr hi, he⟩))),
      fun he => hn (.inl (.inr (mem_filter.mpr ⟨hx, he⟩))), ?_⟩
    intro i hi he
    exact hn (.inr (mem_filter.mpr ⟨hx, mem_image.mpr ⟨i, mem_range.mpr hi, he.symm⟩⟩))
  have hb := (card_le_card cover).trans (card_union_le _ _)
  have hc := card_union_le old fixed
  unfold I searchWidth at hb
  rw [Int.card_Ioc] at hb
  omega

/-- A total path agrees with the greedy choice whenever a legal candidate
exists. No avoidance condition is imposed on a step where all trials fail. -/
structure Path (F : Form) (a : ℕ → ℤ) : Prop where
  init : ∀ i < F.d, a i = (i : ℤ) + 1
  first : 0 < a 0
  inc : StrictMono a
  least : ∀ k x, previous a (k+F.d) < x → F.Legal a k x → a (k+F.d) ≤ x
  ready : ∀ k x, previous a (k+F.d) < x → F.Legal a k x → F.Legal a k (a (k+F.d))
  short : ∀ k, a (k+F.d) ≤ previous a (k+F.d) + searchWidth (k+F.d)

theorem Run.path (h : F.Run a) : F.Path a := by
  refine ⟨h.init, h.first, h.inc, h.least, fun k _ _ _ => h.accepts k, ?_⟩
  intro k
  obtain ⟨x,lo,hi,ok⟩ := small_candidate (h.accepts k).2.1 (previous a (k+F.d))
  exact (h.least k x lo ok).trans hi

theorem Path.growth (h : F.Path a) (i : ℕ) : (i : ℤ) + 1 ≤ a i := by
  induction i with
  | zero => simpa using (show 1 ≤ a 0 by have := h.first; omega)
  | succ i ih => have hi : a i < a (i+1) := h.inc (by omega); omega

theorem Path.pos (h : F.Path a) (i : ℕ) : 0 < a i := by
  have := h.growth i
  omega

theorem Path.coarse (h : F.Path a) (n : ℕ) :
    a (n+1) - a n ≤ 4 * ((n : ℤ) + 1) := by
  by_cases hi : n+1 < F.d
  · rw [h.init _ hi, h.init n (by omega)]
    omega
  have hu := h.short (n+1-F.d)
  rw [Nat.sub_add_cancel (by omega : F.d ≤ n+1)] at hu
  simp only [previous, searchWidth, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hu
  omega

end Greedy.Form
