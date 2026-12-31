module

public import FollowUp.StairComplement

/-!
# Checking every completed expression, including the initial windows
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def Valid (s : ℕ) (b a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ k r, r < s → Ready s b n k r → ∀ i ≤ n, row s b a k r ≠ a i

variable {s d N i n k r x : ℕ} {a b f g : ℕ → ℕ}

theorem Valid.transfer (v : Valid s b a n) (e : ∀ i ≤ n, a i = g i) :
    Valid s b g n := by
  intro k r l ok i m
  rw [← ok.same e,← e i m]
  exact v k r l ok i m

theorem Valid.step (v : Valid s b a n) (sh : Shape s d b)
    (pos : ∀ j, 0 < a j) (hi : ∀ j ≤ n+1, a j ≤ a (n+1)) :
    Valid s b a (n+1) ↔ Clear s b a n (a (n+1)) := by
  constructor
  · intro e k _ r l u
    exact e k r l (fun t h => (u t h).trans (by omega)) (n+1) le_rfl
  intro t k r l w i m e
  have early : Ready s b n k r := by
    intro u g
    have upper := w _ g
    by_contra! bad
    have h := sh.above pos k r g
    rw [show k+shift b r u=n+1 by omega,e] at h
    exact (hi i m).not_gt h
  have q := early 0 sh.pos
  rcases lt_or_eq_of_le m with u|u
  · exact v k r l early i (by omega) e
  exact t k (by omega) r l early (e.trans (by rw [u]))

theorem GreedyList.valid (h : GreedyList s N b f a) (sh : Shape s d b) (t : Seed N f)
    (v : Valid s b f N) (l : N ≤ n) : Valid s b a n := by
  induction n, l using Nat.le_induction with
  | base => exact v.transfer (fun i e => (h.agree i e).symm)
  | succ n l ih =>
    exact (ih.step sh (h.positive t) (fun _ e => (h.strict t).monotone e)).mpr (h.least n l).1.2

theorem GreedyList.least_valid (h : GreedyList s N b f a) (l : N ≤ n)
    (e : ∀ i ≤ n, g i = a i) (t : a n < g (n+1)) (v : Valid s b g (n+1)) :
    a (n+1) ≤ g (n+1) := by
  apply (h.least n l).2
  refine ⟨t,?_⟩
  intro k _ r u m
  rw [← m.same e]
  exact v k r u (fun i z => (m i z).trans (by omega)) _ le_rfl

theorem singleton_valid (sh : Shape s d b) (f : ℕ → ℕ) (pos : ∀ i, 0 < f i) :
    Valid s b f 0 := by
  intro k r _ t i m e
  have l := t 0 sh.pos
  have h := sh.above pos k r sh.pos
  rw [show k+shift b r 0=i by omega,e] at h
  omega

end Greedy.Stair
