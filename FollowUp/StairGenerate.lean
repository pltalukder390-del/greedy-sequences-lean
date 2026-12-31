module

public import FollowUp.StairPick

/-!
# Constructing the unique continuation of a finite seed
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def stages (s N : ℕ) (b f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => f
  | n+1 =>
    let a := stages s N b f n
    let x := if n < N then f (n+1) else pick s b a n
    fun j => if j = n+1 then x else a j

def sequence (s N : ℕ) (b f : ℕ → ℕ) (i : ℕ) := stages s N b f i i

structure Seed (N : ℕ) (f : ℕ → ℕ) : Prop where
  start : 0 < f 0
  inc : ∀ i < N, f i < f (i+1)

structure GreedyList (s N : ℕ) (b f a : ℕ → ℕ) : Prop where
  agree : ∀ i ≤ N, a i = f i
  least : ∀ i, N ≤ i → Least s b a i (a (i+1))

variable {a b f g : ℕ → ℕ} {s N i n : ℕ}

theorem stages_agree (l : i ≤ n) : stages s N b f n i = sequence s N b f i := by
  induction n, l using Nat.le_induction with
  | base => rfl
  | succ n l ih =>
    rw [stages]
    simp only [ite_eq_right (show i ≠ n+1 by omega)]
    exact ih

theorem generate (s N : ℕ) (b f : ℕ → ℕ) :
    GreedyList s N b f (sequence s N b f) := by
  constructor
  · intro i g
    cases i with
    | zero => rfl
    | succ i =>
      change stages s N b f (i+1) (i+1) = _
      rw [stages]
      simp [show i < N by omega]
  intro i e
  have eq : sequence s N b f (i+1) = pick s b (stages s N b f i) i := by
    rw [sequence,stages]
    simp [show ¬i<N by omega]
  have h := pick_spec s b (stages s N b f i) i
  rw [eq]
  exact ⟨h.1.transfer (fun _ l => stages_agree l),
    fun x u => h.2 x (u.transfer fun _ l => (stages_agree l).symm)⟩

theorem GreedyList.unique (h : GreedyList s N b f a) (u : GreedyList s N b f g) : a = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n N with l|l
    · exact (h.agree _ l).trans (u.agree _ l).symm
    obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
    have p := h.least i (by omega)
    have q := u.least i (by omega)
    exact le_antisymm (p.2 _ (q.1.transfer fun j e => (ih j (by omega)).symm))
      (q.2 _ (p.1.transfer fun j e => ih j (by omega)))

theorem GreedyList.strict (h : GreedyList s N b f a) (g : Seed N f) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro i
  rcases lt_or_ge i N with l|l
  · rw [h.agree i l.le,h.agree (i+1) (by omega)]
    exact g.inc i l
  exact (h.least i l).1.1

theorem GreedyList.positive (h : GreedyList s N b f a) (g : Seed N f) (i : ℕ) :
    0 < a i := (g.start.trans_eq (h.agree 0 (by omega)).symm).trans_le
      ((h.strict g).monotone (Nat.zero_le i))

theorem exists_unique (s N : ℕ) (b f : ℕ → ℕ) : ∃! a, GreedyList s N b f a :=
  ⟨_,generate s N b f,fun _ h => h.unique (generate s N b f)⟩

end Greedy.Stair
