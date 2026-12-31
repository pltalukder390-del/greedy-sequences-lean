module

public import FollowUp.BitMachine

/-!
# All dyadic residue classes of a binary word

A loop at the state of the digit 1 ensures unbounded witnesses for
every state reached by a positive integer. Only the smallest member
can be an exception to an eventual constant on a dyadic progression.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Binary

def Full (P : ℕ → Prop) (k r : ℕ) :=
  ∀ n, 0 < 2^k*n+r → P (2^k*n+r)

def Tail (P : ℕ → Prop) (k r : ℕ) :=
  ∃ N : ℕ, ∀ n, N ≤ n → P (2^k*n+r)

namespace Machine

variable {Q : Type} {M : Machine Q} {P : ℕ → Prop} {k r : ℕ}

structure Recurs (M : Machine Q) : Prop where
  access : Function.Surjective M.atNum
  exits : ∀ i, (i ≠ M.root → M.left i ≠ M.root) ∧ M.right i ≠ M.root
  loop : ∃ d t : ℕ, 1 < 2^d ∧ t < 2^d ∧
    M.suffix d t (M.right M.root) = M.right M.root

theorem Recurs.positive (p : M.Recurs) {n : ℕ} (pos : 0 < n) : M.atNum n ≠ M.root := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (show n=2*(n/2) ∧ 0 < n/2 ∨ n=2*(n/2)+1 by omega) with ⟨e,u⟩|e
    · rw [e,M.even]; exact (p.exits _).1 (ih _ (by omega) u)
    rw [e,M.odd]; exact (p.exits _).2

def Often (M : Machine Q) (i : Q) := ∀ N : ℕ, ∃ n, N ≤ n ∧ M.atNum n = i

theorem Recurs.one (p : M.Recurs) : M.Often (M.atNum 1) := by
  obtain ⟨d,t,large,lt,e⟩ := p.loop
  have one : M.atNum 1 = M.right M.root := by rw [← M.zero]; exact M.odd 0
  suffices ∀ N : ℕ, ∃ n, N < n ∧ M.atNum n = M.atNum 1 by
    intro N
    obtain ⟨n,lo,eq⟩ := this N
    exact ⟨n,lo.le,eq⟩
  intro N
  induction N with
  | zero => exact ⟨1,by decide,rfl⟩
  | succ N ih =>
    obtain ⟨n,lo,eq⟩ := ih
    have := Nat.mul_le_mul_right n (show 2 ≤ 2^d from large)
    exact ⟨2^d*n+t,by omega,by rw [M.append d n t lt,eq,one,e]⟩

theorem Recurs.lift (p : M.Recurs) (v : ℕ) (pos : 0 < v) : M.Often (M.atNum v) := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases s : v = 1
    · rw [s]; exact p.one
    intro N
    obtain ⟨n,lo,eq⟩ := ih (v/2) (by omega) (by omega) N
    rcases (show v=2*(v/2) ∨ v=2*(v/2)+1 by omega) with e|e
    · exact ⟨2*n,by omega,by rw [e,M.even,M.even,eq]⟩
    exact ⟨2*n+1,by omega,by rw [e,M.odd,M.odd,eq]⟩

theorem Recurs.infinite (p : M.Recurs) (i : Q) (nz : i ≠ M.root) : M.Often i := by
  obtain ⟨v,rfl⟩ := p.access i
  apply p.lift
  by_contra! no
  exact nz (by rw [show v=0 by omega,M.zero])

abbrev TestTail (M : Machine Q) (k r : ℕ) :=
  ∀ i, i ≠ M.root → M.output (M.suffix k r i) = true

abbrev TestFull (M : Machine Q) (k r : ℕ) :=
  M.TestTail k r ∧ (r ≠ 0 → M.output (M.suffix k r M.root) = true)

theorem Recurs.tail (p : M.Recurs) (same : ∀ n, P n ↔ M.word n = true)
    (lt : r < 2^k) : Tail P k r ↔ M.TestTail k r := by
  constructor
  · rintro ⟨N,f⟩ i nz
    obtain ⟨n,lo,eq⟩ := p.infinite i nz N
    have ok := (same _).mp (f n lo)
    rw [word,M.append k n r lt,eq] at ok
    exact ok
  intro test
  refine ⟨1,?_⟩
  intro n lo
  rw [same,word,M.append k n r lt]
  exact test _ (p.positive lo)

theorem Recurs.full (p : M.Recurs) (same : ∀ n, P n ↔ M.word n = true)
    (lt : r < 2^k) : Full P k r ↔ M.TestFull k r := by
  constructor
  · intro f
    refine ⟨(p.tail same lt).mp ⟨1,fun n hn => f n (by positivity)⟩,?_⟩
    intro nz
    have ok := (same _).mp (f 0 (by omega))
    rw [word,M.append k 0 r lt,M.zero] at ok
    exact ok
  rintro ⟨s,t⟩ n pos
  rw [same,word,M.append k n r lt]
  by_cases z : n = 0
  · rw [z,M.zero]; exact t (by subst n; omega)
  exact s _ (p.positive (by omega))

theorem Recurs.exception (p : M.Recurs) (same : ∀ n, P n ↔ M.word n = true)
    (lt : r < 2^k) (eventual : Tail P k r) (n : ℕ) (lo : 0 < n) : P (2^k*n+r) := by
  rw [same,word,M.append k n r lt]
  exact (p.tail same lt).mp eventual _ (p.positive lo)

end Machine
end Greedy.Binary
