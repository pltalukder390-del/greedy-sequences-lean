module

public import FollowUp.StairKey

/-!
# The first violation is a previously unseen state
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def New {α : Type} (f : ℕ → α) (n : ℕ) := ∀ j < n, f j ≠ f n

def FirstLarge (a : ℕ → ℕ) (B i : ℕ) :=
  B < gap a i ∧ ∀ j < i, gap a j ≤ B

variable {a b : ℕ → ℕ} {s d c B X R p q i : ℕ}

theorem FirstLarge.zone (u : FirstLarge a B i) (inc : StrictMono a) :
    Zone a B (a i+B) := by
  intro j hi
  have e := gap_add inc i
  have t := u.1
  have := inc.lt_iff_lt.mp (show a (j+1) < a (i+1) by omega)
  exact u.2 j (by omega)

theorem FirstLarge.new (u : FirstLarge a B i) (inc : StrictMono a)
    (bnd : B ≤ R) (e : p+R = a i+B) : New (key a R) p := by
  intro q l g
  rcases key_cases g.symm with eq|⟨hp,hq,t⟩
  · omega
  have m : Close R p (a i) := by unfold Close; omega
  obtain ⟨j,f⟩ := t.start hq m
  have lt := inc.lt_iff_lt.mp (show a j < a i by omega)
  have v := u.2 j lt
  have u' := u.1
  have i0 := gap_add inc i
  have j0 := gap_add inc j
  have j1 := gap_pos inc j
  have tr : a (j+1)+p-q+q = a (j+1)+p := by omega
  have z := (t _ _ (by unfold Close; omega) tr).mpr ⟨j+1,rfl⟩
  exact no_term inc (i := i) (by omega) (by omega) z

theorem Run.parent_new (h : Run s d c b a) (u : Zone a B X)
    (e : New (key a (radius d c B)) p) (l : p+radius d c B ≤ X) :
    New (key a (radius d c B)) (p/s) := by
  intro q g t
  have z := Nat.div_add_mod p s
  have s0 := h.toShape.pos
  have m : s*q+p%s < p := by have := Nat.mul_lt_mul_of_pos_left g s0; omega
  have v := h.key_step u t (Nat.mod_lt p s0) (by omega) (by omega)
  rw [Nat.div_add_mod] at v
  exact e _ m v

theorem image_growth {α : Type} [DecidableEq α] {f : ℕ → α}
    (e : New f p) (l : q < p) :
    ((range (q+1)).image f).card < ((range (p+1)).image f).card := by
  apply card_lt_card
  constructor
  · exact image_mono f (range_mono (show q+1 ≤ p+1 by omega))
  intro reverse
  have h := reverse (show f p ∈ (range (p+1)).image f from mem_image_of_mem _ (mem_range.mpr
    (by omega : p < p+1)))
  obtain ⟨j,m,u⟩ := mem_image.mp h
  have := mem_range.mp m
  exact e j (by omega) u

end Greedy.Stair
