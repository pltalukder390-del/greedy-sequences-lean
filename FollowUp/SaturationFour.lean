module

public import FollowUp.SaturationCollision

/-!
# A four-rule obstruction at separations three, four, four and six
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

def possible : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | n+1, a, b, c, d =>
    (a == 0 && possible n 2 (b-1) (c-1) (d-1)) ||
    (b == 0 && possible n (a-1) 3 (c-1) (d-1)) ||
    (c == 0 && possible n (a-1) (b-1) 3 (d-1)) ||
    (d == 0 && possible n (a-1) (b-1) (c-1) 5)

def Wait (F : Form) (a : ℕ → ℤ) (x : ℤ) (u : ℕ) : Prop :=
  ∀ z ≥ x, Output F a z → x+u ≤ z

variable {P Q R T : Form} {a : ℕ → ℤ} {x y : ℤ} {i j k l n : ℕ}

theorem Wait.zero (h : Wait P a x i) (m : Output P a x) : i = 0 := by
  have := h x le_rfl m
  omega

theorem Wait.down (h : Wait P a x i) : Wait P a (x+1) (i-1) := by
  intro z lo m
  have := h z (by omega) m
  omega

theorem again (p : Positive P) (inc : StrictMono a) (m : Output P a x)
    (t : (i:ℤ)+1 ≤ P.slope) : Wait P a (x+1) i := by
  intro z lo u
  have := separation p inc m u lo
  omega

structure Four (P Q R T : Form) : Prop where
  p : Positive P
  q : Positive Q
  r : Positive R
  t : Positive T
  sp : 3 ≤ P.slope
  sq : 4 ≤ Q.slope
  sr : 4 ≤ R.slope
  st : 6 ≤ T.slope

theorem Four.pos (h : Four P Q R T) : ∀ F ∈ [P,Q,R,T], Positive F := by
  intro F f
  simp only [List.mem_cons,List.not_mem_nil,or_false] at f
  rcases f with rfl|rfl|rfl|rfl
  · exact h.p
  · exact h.q
  · exact h.r
  exact h.t

theorem Four.feasible (h : Four P Q R T) (inc : StrictMono a)
    (w : Covered [P,Q,R,T] a x y) (sz : x+n ≤ y)
    (u : Wait P a x i) (v : Wait Q a x j) (b : Wait R a x k) (g : Wait T a x l) :
    possible n i j k l = true := by
  induction n generalizing x i j k l with
  | zero => rfl
  | succ n ih =>
    have s : x+1+n ≤ y := by omega
    have sub := w.sub (b := x+1) (c := y) (by omega) le_rfl
    have next := fun {i j k l} => ih (i := i) (j := j) (k := k) (l := l) sub s
    obtain ⟨F,f,m⟩ := w x le_rfl (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at f
    rw [possible]
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
    rcases f with rfl|rfl|rfl|rfl
    · exact .inl (.inl (.inl ⟨u.zero m,
        next (again h.p inc m h.sp) v.down b.down g.down⟩))
    · exact .inl (.inl (.inr ⟨v.zero m,
        next u.down (again h.q inc m h.sq) b.down g.down⟩))
    · exact .inl (.inr ⟨b.zero m,
        next u.down v.down (again h.r inc m h.sr) g.down⟩)
    exact .inr ⟨g.zero m,next u.down v.down b.down (again h.t inc m h.st)⟩

theorem no_nine : possible 9 0 0 0 0 = false := by decide +kernel

theorem Four.uniform (h : Four P Q R T) : Uniform [P,Q,R,T] 9 := by
  intro a inc x y w
  by_contra! big
  have free (F : Form) : Wait F a x 0 := fun z u _ => by omega
  have e := h.feasible inc w (n := 9) (by omega) (free _) (free _) (free _) (free _)
  rw [no_nine] at e
  contradiction

end Greedy.Saturation
