module

public import Conjectures.Spectral.Pair

/-!
# A minimal three-state automaton

The states are the two letters at n,n+1. The pair 00 is excluded.
Both positions of a child state are computed by a single block rule.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spectral

inductive Mark
| both
| before
| miss
deriving DecidableEq, Repr

open Mark

instance : Finite Mark := by
  let f : Fin 3 → Mark := fun i => if i = 0 then both else if i = 1 then before else miss
  apply Finite.of_surjective f
  intro m
  cases m
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

def step (t : ℕ) (m : Mark) (r : ℕ) : Mark :=
  match m with
  | both => if r = t then miss else if r+1 = t then before else both
  | before => if r+1 = radix t then before else both
  | miss => if r = 0 then miss else both

def machine (t : ℕ) : DFA (Fin (radix t)) Mark where
  start := miss
  step m r := step t m r.val
  accept := {m | m ≠ miss}

noncomputable def mark (a : ℕ → ℤ) (n : ℕ) : Mark := by
  classical
  exact if Occurs a n then if Occurs a ((n:ℤ)+1) then both else before else miss

variable {t : ℕ} {ht : 2 ≤ t} {a : ℕ → ℤ}

theorem now (a : ℕ → ℤ) (n : ℕ) : mark a n ≠ miss ↔ Occurs a n := by
  unfold mark
  split_ifs <;> simp_all

theorem next (h : (pair t ht).Run a) (n : ℕ) :
    mark a n ≠ before ↔ Occurs a ((n:ℤ)+1) := by
  have := adjacent h (Int.natCast_nonneg n)
  unfold mark
  split_ifs <;> simp_all

theorem both_iff (a : ℕ → ℤ) (n : ℕ) :
    mark a n = both ↔ Occurs a n ∧ Occurs a ((n:ℤ)+1) := by
  unfold mark
  split_ifs <;> simp_all

private def bit (t : ℕ) (m : Mark) (r : ℕ) : Prop :=
  if r = 0 then m ≠ miss else if r = radix t then m ≠ before
  else if r = t then m ≠ both else True

private theorem block (h : (pair t ht).Run a) (n r : ℕ) (hr : r ≤ radix t) :
    Occurs a (↑(radix t*n+r)) ↔ bit t (mark a n) r := by
  unfold bit
  split
  · next he =>
      rw [he,Nat.add_zero,Nat.cast_mul,scale h (Int.natCast_nonneg _),now]
  split
  · next he =>
      rw [he,Nat.cast_add,Nat.cast_mul]
      rw [show (radix t:ℤ)*n+radix t = radix t*((n:ℤ)+1) by ring,
        scale h (by omega),next h]
  split
  · next he =>
      rw [he,Nat.cast_add,Nat.cast_mul,ne_eq,both_iff,← middle h (Int.natCast_nonneg _),not_not]
  rw [Nat.cast_add,Nat.cast_mul]
  exact iff_true_intro (other h (by omega) (by omega) (by omega) (by omega))

private theorem next_bits (ht : 2 ≤ t) (m : Mark) (r : ℕ) (hr : r < radix t) :
    (step t m r ≠ miss ↔ bit t m r) ∧ (step t m r ≠ before ↔ bit t m (r+1)) := by
  cases m <;> simp [step,bit,radix] at * <;> split_ifs <;> simp_all <;> omega

theorem digit (h : (pair t ht).Run a) (n r : ℕ) (hr : r < radix t) :
    mark a (radix t*n+r) = step t (mark a n) r := by
  obtain ⟨p,q⟩ := next_bits ht (mark a n) r hr
  rw [← block h n r hr.le,← now] at p
  rw [← block h n (r+1) hr,← Nat.add_assoc,Nat.cast_succ,← next h] at q
  generalize step t (mark a n) r = u at *
  generalize mark a (radix t*n+r) = v at *
  cases u <;> cases v <;> simp_all

theorem eval (h : (pair t ht).Run a) (ds : List (Fin (radix t))) :
    (machine t).eval ds = mark a (readDigits ds) := by
  induction ds using List.reverseRecOn with
  | nil =>
    have hn : ¬ Occurs a 0 := fun ⟨i,hi⟩ => (h.pos i).ne' hi
    change miss = mark a 0
    simp [mark,hn]
  | append_singleton ds r ih =>
    rw [DFA.eval_append_singleton,ih,readDigits_append,digit h _ _ r.isLt]
    rfl

theorem recognizes (h : (pair t ht).Run a) (ds : List (Fin (radix t))) :
    ds ∈ (machine t).accepts ↔ Occurs a (readDigits ds) := by
  rw [DFA.mem_accepts,eval h]
  exact now _ _

def Minimal (t : ℕ) : Prop :=
  (∀ m, ∃ ds, (machine t).eval ds = m) ∧
  ∀ m n, m ≠ n → ∃ ds, ¬ ((machine t).evalFrom m ds ∈ (machine t).accept ↔
    (machine t).evalFrom n ds ∈ (machine t).accept)

theorem minimal (ht : 2 ≤ t) : Minimal t := by
  have hb := base_lb ht
  let u : Fin (radix t) := ⟨1,by omega⟩
  let v : Fin (radix t) := ⟨t-1,by unfold radix; omega⟩
  let w : Fin (radix t) := ⟨t,by unfold radix; omega⟩
  constructor
  · intro m
    cases m with
    | miss => exact ⟨[],rfl⟩
    | both => exact ⟨[u],rfl⟩
    | before =>
      refine ⟨[u,v],?_⟩
      change step t both (t-1) = before
      simp [step,show t-1 ≠ t by omega,show t-1+1 = t by omega]
  intro m n hne
  have p : (machine t).evalFrom both [w] = miss := by
    change step t both t = miss
    simp [step]
  have q : (machine t).evalFrom before [w] = both := by
    change step t before t = both
    simp [step,show t+1 ≠ radix t by unfold radix; omega]
  cases m <;> cases n <;> try contradiction
  · exact ⟨[w],by rw [p,q]; simp [machine]⟩
  · exact ⟨[],by simp [DFA.evalFrom,machine]⟩
  · exact ⟨[w],by rw [p,q]; simp [machine]⟩
  all_goals exact ⟨[],by simp [DFA.evalFrom,machine]⟩

end Greedy.Spectral
