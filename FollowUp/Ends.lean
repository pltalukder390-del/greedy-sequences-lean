module

public import FollowUp.Forward

/-!
# The two possible final digits of a hole

The first rule is (3,7). The second is (100m−37,37), with m ≡ 3
modulo 100 in the applications. Both send a gap of one to a number
ending in 7, and a gap of two to one ending in 4. We prove the gap
bound from earlier windows before using it to characterize all holes.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Several

variable {F G : Form} {a : ℕ → ℤ} {x : ℤ}

def Duo (a : ℕ → ℤ) (x : ℤ) := Occurs a x ∧ Occurs a (x+1)

theorem Run.consecutive (h : Run F G a) (d : Duo a x) :
    ∃ i, a i = x ∧ a (i+1) = x+1 := by
  obtain ⟨⟨i,rfl⟩,⟨j,eq⟩⟩ := d
  have lt : i < j := h.inc.lt_iff_lt.mp (by omega)
  have hi := h.inc.monotone (show i+1 ≤ j from lt)
  have lo := h.inc (show i < i+1 by omega)
  exact ⟨i,rfl,by omega⟩

theorem Run.between (h : Run F G a) {i : ℕ} (lo : a i < x)
    (hi : x < a (i+1)) : ¬ Occurs a x := by
  rintro ⟨j,eq⟩
  rcases le_or_gt j i with l|g
  · have := h.inc.monotone l; omega
  have := h.inc.monotone (show i+1 ≤ j from g)
  omega

theorem Run.center (h : Run F G a) (gap : ∀ i, a (i+1)-a i ≤ 2)
    (hx : 0 < x) (no : ¬ Occurs a x) : ∃ i, a i = x-1 ∧ a (i+1) = x+1 := by
  obtain ⟨i,lo,hi⟩ := h.bracket hx
  have ne : a i ≠ x := fun eq => no ⟨i,eq⟩
  have := gap i
  exact ⟨i,by omega,by omega⟩

end Greedy.Several

namespace Greedy.Decimal
open Several

def F : Form := weights 3 7 (by decide)
def G (m : ℕ) : Form := weights (100*m-37) 37 (by decide)
abbrev Process (m : ℕ) (a : ℕ → ℤ) := Several.Run F (G m) a

variable {m : ℕ} {a : ℕ → ℤ} {x : ℤ}

theorem forwardF : Forward F := weights_forward (by decide)
theorem forwardG (m : ℕ) : Forward (G m) := weights_forward (by omega)

theorem exists_unique (m : ℕ) : ∃! a, Process m a :=
  ⟨_,exists_run forwardF (forwardG m),fun _ h => h.unique (exists_run forwardF (forwardG m))⟩

theorem valF (a : ℕ → ℤ) (j : ℕ) :
    F.value a j = 10*a j + 7*(a (j+1)-a j) := by
  rw [F,weights_value]
  push_cast
  ring

theorem valG (hm : 0 < m) (a : ℕ → ℤ) (j : ℕ) :
    (G m).value a j = 100*((m:ℤ)*a j) + 37*(a (j+1)-a j) := by
  rw [G,weights_value,Nat.cast_sub (by omega : 37 ≤ 100*m)]
  push_cast
  ring

def End (x : ℤ) := x%10 = 4 ∨ x%10 = 7

theorem endsF (h : Process m a) (j : ℕ) (small : a (j+1)-a j ≤ 2) :
    End (F.value a j) := by
  rw [valF]
  have := h.inc (show j < j+1 by omega)
  unfold End
  rcases (show a (j+1)-a j = 1 ∨ a (j+1)-a j = 2 by omega) with e|e <;>
    rw [e] <;> omega

theorem endsG (hm : 0 < m) (h : Process m a) (j : ℕ) (small : a (j+1)-a j ≤ 2) :
    End ((G m).value a j) := by
  rw [valG hm]
  have := h.inc (show j < j+1 by omega)
  unfold End
  rcases (show a (j+1)-a j = 1 ∨ a (j+1)-a j = 2 by omega) with e|e <;>
    rw [e] <;> omega

theorem gap (hm : 0 < m) (h : Process m a) (i : ℕ) : a (i+1)-a i ≤ 2 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have all (z : ℤ) (lo : a i < z) (hi : z < a (i+1)) : End z := by
      rcases h.skipped forwardF (forwardG m) lo hi with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
      · change j+1 < i+1 at hj
        exact endsF h j (ih j (by omega))
      change j+1 < i+1 at hj
      exact endsG hm h j (ih j (by omega))
    by_contra! bad
    have one := all (a i+1) (by omega) (by omega)
    have two := all (a i+2) (by omega) (by omega)
    unfold End at one two
    omega

theorem ends (hm : 0 < m) (h : Process m a) (hx : 0 < x)
    (miss : ¬ Occurs a x) : End x := by
  rcases (h.hole forwardF (forwardG m) hx).mp miss with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact endsF h _ (gap hm h j)
  exact endsG hm h _ (gap hm h j)

theorem hit (hm : 0 < m) (h : Process m a) (hx : 0 < x) (ne : ¬ End x) :
    Occurs a x :=
  Classical.byContradiction fun miss => ne (ends hm h hx miss)

theorem duo (hm : 0 < m) (h : Process m a) (hx : 0 < x)
    (d : ¬ End x) (e : ¬ End (x+1)) : Duo a x :=
  ⟨hit hm h hx d,hit hm h (by omega) e⟩

theorem out7 (h : Process m a) (d : Duo a x) : Output F a (10*x+7) := by
  obtain ⟨j,rfl,e⟩ := h.consecutive d
  exact ⟨j,by rw [valF,e]; ring⟩

theorem out4 (hm : 0 < m) (h : Process m a) (hx : 0 < x)
    (no : ¬ Occurs a x) : Output F a (10*x+4) := by
  obtain ⟨j,e,f⟩ := h.center (gap hm h) hx no
  exact ⟨j,by rw [valF,e,f]; ring⟩

theorem out37 (hm : 0 < m) (h : Process m a) (d : Duo a x) :
    Output (G m) a (100*((m:ℤ)*x)+37) := by
  obtain ⟨j,rfl,e⟩ := h.consecutive d
  exact ⟨j,by rw [valG hm,e]; ring⟩

theorem F7_iff (hm : 0 < m) (h : Process m a) :
    Output F a (10*x+7) ↔ Duo a x := by
  refine ⟨?_,out7 h⟩
  rintro ⟨i,eq⟩
  rw [valF] at eq
  have := gap hm h i
  have := h.inc (show i < i+1 by omega)
  exact ⟨⟨i,by omega⟩,⟨i+1,by omega⟩⟩

theorem F4_iff (hm : 0 < m) (h : Process m a) :
    Output F a (10*x+4) ↔ 0 < x ∧ ¬ Occurs a x := by
  refine ⟨?_,fun d => out4 hm h d.1 d.2⟩
  rintro ⟨i,eq⟩
  rw [valF] at eq
  have := gap hm h i
  have := h.pos i
  have := h.inc (show i < i+1 by omega)
  exact ⟨by omega,h.between (i := i) (by omega) (by omega)⟩

end Greedy.Decimal
