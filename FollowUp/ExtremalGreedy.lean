module

public import FollowUp.ExtremalComparison

/-!
# Existence from the least-choice rule

To evaluate windows on a prefix we attach a temporary consecutive tail.
Order preservation guarantees that the value of a completed window
does not depend on this choice.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Extremal
open Finset

variable {a b : ℕ → ℤ} {w : Window} {i j : ℕ} {x : ℤ}

def extend (a : ℕ → ℤ) (i n : ℕ) :=
  if n ≤ i then a n else a i + ((n:ℤ)-i)

theorem extend_eq (a : ℕ → ℤ) (hi : j ≤ i) : extend a i j=a j :=
  ite_eq_left hi

theorem Ordered.extend_ordered (p : Ordered a) (i : ℕ) : Ordered (extend a i) := by
  constructor
  · intro j
    have := p.pos i
    have := p.pos j
    unfold extend
    split <;> omega
  intro j k jk
  by_cases e : k ≤ i
  · rw [extend_eq a e,extend_eq a (jk.le.trans e)]
    exact p.inc jk
  unfold extend
  rw [ite_eq_right e]
  split
  · rename_i h
    have := p.inc.monotone h
    omega
  omega

theorem Window.stable (w : Window) (p : Ordered a) (he : j+w.d ≤ i) :
    w.out (extend a i) j=w.out a j := by
  have e (k : ℕ) (hk : k ≤ w.d) := extend_eq a (show j+k ≤ i by omega)
  exact le_antisymm (w.mono (p.extend_ordered _) p le_rfl (fun k hk => (e k hk).le))
    (w.mono p (p.extend_ordered _) le_rfl (fun k hk => (e k hk).ge))

def Fresh (w : Window) (a : ℕ → ℤ) (i : ℕ) (x : ℤ) : Prop :=
  ∀ j, j+w.d ≤ i → w.out a j ≠ x

structure GreedyRun (w : Window) (a : ℕ → ℤ) : Prop extends Ordered a where
  first : a 0=1
  avoids : ∀ i, Fresh w a i (a (i+1))
  least : ∀ i x, a i < x → Fresh w a i x → a (i+1) ≤ x

namespace Window

def Trial (w : Window) (a : ℕ → ℤ) (i r : ℕ) : Prop :=
  0 < r ∧ Fresh w (extend a i) i (a i+r)

theorem trials (w : Window) (a : ℕ → ℤ) (i : ℕ) : ∃ r, w.Trial a i r := by
  let f := w.out (extend a i)
  obtain ⟨t,_,v⟩ := exists_max_image (range (i+1)) f ⟨i,mem_range.mpr (by omega)⟩
  refine ⟨(f t-a i).toNat+1,by omega,?_⟩
  intro j hj
  have := v j (mem_range.mpr (by omega))
  change f j ≠ _
  omega

noncomputable def pick (w : Window) (a : ℕ → ℤ) (i : ℕ) : ℤ := by
  classical
  exact a i + ↑(Nat.find (w.trials a i))

theorem chosen (w : Window) (a : ℕ → ℤ) (i : ℕ) :
    a i < w.pick a i ∧ Fresh w (extend a i) i (w.pick a i) ∧
    ∀ x, a i < x → Fresh w (extend a i) i x → w.pick a i ≤ x := by
  classical
  have p := Nat.find_spec (w.trials a i)
  unfold pick
  refine ⟨by have := p.1; omega,p.2,?_⟩
  intro x lo u
  have t : w.Trial a i (x-a i).toNat := by
    unfold Trial
    rw [show a i + ↑(x-a i).toNat=x by omega]
    exact ⟨by omega,u⟩
  have := Nat.find_min' (w.trials a i) t
  omega

noncomputable def stage (w : Window) (n : ℕ) (old : ∀ i, i < n → ℤ) : ℤ :=
  match n with
  | 0 => 1
  | i+1 => w.pick (fun j => if h : j < i+1 then old j h else 0) i

noncomputable def seq (w : Window) : ℕ → ℤ :=
  Nat.strongRec (motive := fun _ => ℤ) w.stage

theorem first (w : Window) : w.seq 0=1 := by
  unfold seq
  rw [Nat.strongRec_eq]
  rfl

theorem step (w : Window) (i : ℕ) :
    w.seq i < w.seq (i+1) ∧ Fresh w (extend w.seq i) i (w.seq (i+1)) ∧
    ∀ x, w.seq i < x → Fresh w (extend w.seq i) i x → w.seq (i+1) ≤ x := by
  let t (j : ℕ) := if j < i+1 then w.seq j else 0
  have eq : w.seq (i+1) = w.pick t i := by
    unfold seq
    rw [Nat.strongRec_eq]
    simp only [stage,t,seq,dite_eq_ite]
  have ti : t i=w.seq i := ite_eq_left (by omega)
  have same : extend t i=extend w.seq i := by
    funext j
    unfold extend
    rw [ti]
    split
    · exact ite_eq_left (by omega)
    rfl
  have e := w.chosen t i
  rwa [← eq,ti,same] at e

theorem greedy (w : Window) : GreedyRun w w.seq := by
  have p : Ordered w.seq := by
    have inc := strictMono_nat_of_lt_succ (f:=w.seq) (fun i => (w.step i).1)
    exact ⟨fun j => lt_of_lt_of_le (by rw [w.first]; omega) (inc.monotone (Nat.zero_le j)),inc⟩
  refine ⟨p,w.first,?_,?_⟩
  · intro i j hj
    rw [← w.stable p hj]
    exact (w.step i).2.1 j hj
  intro i x lo fresh
  apply (w.step i).2.2 _ lo
  intro j hj
  rw [w.stable p hj]
  exact fresh j hj

end Window
end Greedy.Extremal
