module

public import Conjectures.Greedy.Automatic

/-!
# Binary output machines and finite checks of adjacent triples

The state at zero may be visited only by the empty word and leading
zeros. Certificates of triples start at the first positive center.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Binary

structure Machine (Q : Type) where
  root : Q
  left : Q → Q
  right : Q → Q
  output : Q → Bool
  fixed : left root = root

structure Triple (Q : Type) where
  l : Q
  c : Q
  r : Q
  deriving DecidableEq

namespace Machine
variable {Q : Type} (M : Machine Q)

def atNum : ℕ → Q :=
  Nat.binaryRec (motive := fun _ => Q) M.root (fun b _ s => if b then M.right s else M.left s)

@[simp] theorem zero : M.atNum 0 = M.root := Nat.binaryRec_zero _ _

theorem bit (b : Bool) (n : ℕ) :
    M.atNum (Nat.bit b n) = if b then M.right (M.atNum n) else M.left (M.atNum n) :=
  Nat.binaryRec_eq (motive := fun _ => Q)
    (bit := fun b _ s => if b then M.right s else M.left s) b n (.inl M.fixed)

@[simp] theorem even (n : ℕ) : M.atNum (2*n) = M.left (M.atNum n) := M.bit false n
@[simp] theorem odd (n : ℕ) : M.atNum (2*n+1) = M.right (M.atNum n) := M.bit true n

def word (n : ℕ) : Bool := M.output (M.atNum n)

def initial : Triple Q :=
  ⟨M.root,M.right M.root,M.left (M.right M.root)⟩

def context (n : ℕ) : Triple Q :=
  ⟨M.atNum (n-1),M.atNum n,M.atNum (n+1)⟩

def lo (t : Triple Q) : Triple Q := ⟨M.right t.l,M.left t.c,M.right t.c⟩
def hi (t : Triple Q) : Triple Q := ⟨M.left t.c,M.right t.c,M.left t.r⟩

theorem first : M.context 1 = M.initial := by
  have a : M.atNum 1 = M.right M.root := by rw [← M.zero]; exact M.odd 0
  have b : M.atNum 2 = M.left (M.right M.root) := by rw [← a]; exact M.even 1
  unfold context initial
  change Triple.mk (M.atNum 0) (M.atNum 1) (M.atNum 2) = _
  rw [M.zero,a,b]

theorem down {n : ℕ} (p : 0 < n) : M.context (2*n) = M.lo (M.context n) := by
  unfold context lo
  rw [show 2*n-1=2*(n-1)+1 by omega,M.odd,M.even,M.odd]
theorem up (n : ℕ) : M.context (2*n+1) = M.hi (M.context n) := by
  unfold context hi
  rw [show 2*n+1+1=2*(n+1) by omega,Nat.add_sub_cancel,M.even,M.even,M.odd]

abbrev Closure (ts : List (Triple Q)) :=
  M.initial ∈ ts ∧ ∀ t ∈ ts, M.lo t ∈ ts ∧ M.hi t ∈ ts

theorem covered {ts : List (Triple Q)} (c : M.Closure ts) (n : ℕ) (pos : 0 < n) :
    M.context n ∈ ts := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases v : n = 1
    · rw [v,M.first]; exact c.1
    have h := c.2 _ (ih (n/2) (by omega) (by omega))
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with e|e
    · rw [e,M.down (by omega)]; exact h.1
    rw [e,M.up]; exact h.2

/-- Append exactly k binary places, including leading zeros in the suffix. -/
def suffix : ℕ → ℕ → Q → Q
  | 0, _, s => s
  | k+1, r, s =>
    if r%2 = 0 then M.left (suffix k (r/2) s) else M.right (suffix k (r/2) s)

theorem append (k n r : ℕ) (lt : r < 2^k) :
    M.atNum (2^k*n+r) = M.suffix k r (M.atNum n) := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero] at lt
    rw [show r=0 by omega,pow_zero,one_mul,Nat.add_zero,suffix]
  | succ k ih =>
    rw [pow_succ] at lt
    rw [pow_succ,mul_right_comm,suffix,← ih (r/2) (by omega)]
    split
    · rw [show 2^k*n*2+r=2*(2^k*n+r/2) by omega,M.even]
    rw [show 2^k*n*2+r=2*(2^k*n+r/2)+1 by omega,M.odd]

theorem automatic [Finite Q] : Automatic 2 (fun n => M.word n = true) := by
  refine automatic_of_key (by decide) M.atNum ?_ ?_
  · intro u v eq; unfold word; rw [eq]
  intro u v eq b
  rcases (show b.val = 0 ∨ b.val = 1 by omega) with e|e
  · rw [e,Nat.add_zero,Nat.add_zero,M.even,M.even,eq]
  rw [e,M.odd,M.odd,eq]

end Machine
end Greedy.Binary
