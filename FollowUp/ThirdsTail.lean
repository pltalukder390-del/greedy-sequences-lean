module

public import FollowUp.PeriodThree

/-!
# The position of the absent residue

Two successive terms of a three-periodic tail alternate between the
two occupied residues. For an endpoint sum the separation of the two
summands must be odd, and the missing class must be zero.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open Several Finset

variable {a : ℕ → ℤ} {F G : Form} {x b r : ℤ} {i : ℕ}

theorem Tail.next (t : Tail a b r) (h : Run F G a) (late : b ≤ a i) :
    ((a i-r)%3=1 ∧ a (i+1)=a i+1) ∨ ((a i-r)%3=2 ∧ a (i+1)=a i+2) := by
  have u := (t _ late).mp ⟨_,rfl⟩
  have gt := h.inc (show i < i+1 by omega)
  have v := (t (a (i+1)) (by omega)).mp ⟨_,rfl⟩
  have gap (z : ℤ) (lo : a i < z) (hi : z < a (i+1)) : 3 ∣ z-r := by
    by_contra no
    exact h.between lo hi ((t z (by omega)).mpr no)
  by_cases l : a i+1 < a (i+1)
  · have := gap _ (by omega) l
    have up : a (i+1) ≤ a i+2 := by
      by_contra! bad
      have := gap _ (by omega) bad
      omega
    omega
  omega

theorem Tail.alternate (t : Tail a b r) (h : Run F G a) (late : b ≤ a i) :
    3 ∣ (a i-r)+(a (i+1)-r) := by
  have := t.next h late
  omega

theorem Tail.skip (t : Tail a b r) (h : Run F G a) (late : b ≤ a i) :
    a (i+2) = a i+3 := by
  have := t.next h late
  have n := t.next h (late.trans (h.inc.monotone (show i ≤ i+1 by omega)))
  simp only [Nat.add_assoc,Nat.reduceAdd] at n
  omega

theorem Tail.output (t : Tail a b r) (h : Run F G a) (f : Rule F) (late : b ≤ a i) :
    3 ∣ F.value a i-r := by
  have le := h.inc.monotone (show i ≤ i+F.d by omega)
  have lt : a (i+F.d) < F.value a i := f.forward.above a h.pos i _ (h.pos _)
  by_contra no
  exact h.omit f.forward ⟨i,rfl⟩ ((t _ (by omega)).mpr no)

theorem end_eval (f : Rule F) (head : 0 < F.c 0) (s : F.slope=2) (a : ℕ → ℤ) (j : ℕ) :
    F.value a j = a j+a (j+F.d) := by
  have p := vector2 f head s
  unfold Form.value
  rw [p.trial]
  have v := marked_score (L := []) f.wide (by simp) (fun i => a (j+i))
  simpa [score,Form.trial,marks] using v

theorem Tail.endpoint (t : Tail a b r) (h : Run F G a) (f : Rule F)
    (head : 0 < F.c 0) (s : F.slope=2) (len : F.d ≤ 4) :
    (F.d=1 ∨ F.d=3) ∧ 3 ∣ r := by
  let i := b.toNat
  have late (j : ℕ) (l : i ≤ j) : b ≤ a j := by
    have := h.growth j
    unfold i at l
    omega
  have u := t.output h f (late i le_rfl)
  have v := t.output h f (late (i+1) (by omega))
  rw [end_eval f head s] at u v
  have at0 := (t _ (late i le_rfl)).mp ⟨_,rfl⟩
  have x := t.alternate h (late i le_rfl)
  have y := t.skip h (late i le_rfl)
  have z := t.skip h (late (i+1) (by omega))
  have w := t.skip h (late (i+2) (by omega))
  have b5 := t.skip h (late (i+3) (by omega))
  have wide := f.wide
  rcases (show F.d=1 ∨ F.d=2 ∨ F.d=3 ∨ F.d=4 by omega) with l|l|l|l <;>
    rw [l] at u v <;> simp only [Nat.add_assoc,Nat.reduceAdd] at v z w b5 <;> omega

theorem normalized_tail (h : Run F G a) (f : Rule F) (g : Rule G)
    (big : 3 ≤ G.slope) (head : 0 < F.c 0) (s : F.slope=2) (len : F.d ≤ 4)
    (p : PeriodThree a) : (F.d=1 ∨ F.d=3) ∧ ∃ b, Tail a b 0 := by
  obtain ⟨b,v⟩ := p
  obtain ⟨r,t⟩ := two_classes h f g big v
  obtain ⟨degree,m⟩ := t.endpoint h f head s len
  refine ⟨degree,b,?_⟩
  intro x hi
  rw [t _ hi]
  omega

end Greedy.Thirds
