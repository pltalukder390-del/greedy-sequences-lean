module

public import FollowUp.UpperMarks

/-!
# The vocabulary of the finite certificate
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

def Local (c : Test) : Prop :=
  ∀ A, Free A → ∀ u : ℕ, ∃ w : ℕ, 0 < w ∧ w ≤ c.width ∧ w%2=0 ∧
    c.numerator*w ≤ c.denominator*bill A c u (20*w)

structure Failure (A : Finset ℕ) (c : Test) (u : ℕ) : Prop where
  free : Free A
  misses : ∀ w : ℕ, 0 < w → w ≤ c.width → w%2 = 0 →
    c.denominator*bill A c u (20*w) < c.numerator*w

theorem local_of_exclusion {c : Test} (ex : ∀ A u, ¬ Failure A c u) : Local c := by
  intro A h u
  by_contra bad
  apply ex A u
  refine ⟨h,?_⟩
  exact fun w pos bound even => lt_of_not_ge fun meets => bad ⟨w,pos,bound,even,meets⟩

inductive Label where
  | mem (r j : ℕ)
  | force (r j : ℕ)
  | hole (r j : ℕ)
  | gap (r s g : ℕ)
  | trail (r j k v : ℕ)
  | count (n b : ℕ)
deriving DecidableEq, Inhabited, Repr

/-- In a gap label r is the row of the two summands, not their sum. -/
def meaning (A : Finset ℕ) (c : Test) (u : ℕ) : Label → Prop
  | .mem r j => r*u+j ∈ A
  | .force r j => Forced A (r*u+j)
  | .hole r j => Hole A (r*u+j)
  | .gap r s d => Realizes A (r*u) s d
  | .trail r j k v => Trail A (r*u+j) k (k*(r*u)+v)
  | .count n b => b ≤ bill A c u n

abbrev Line := List (Label × Bool)

def Holds (V : Label → Prop) (line : Line) : Prop :=
  ∃ l ∈ line, V l.1 ↔ l.2 = true

variable {V : Label → Prop} {x : Label} {xs ys : Line}

@[simp] theorem holds_pos : Holds V ((x,true)::xs) ↔ V x ∨ Holds V xs := by
  simp [Holds]

@[simp] theorem holds_neg : Holds V ((x,false)::xs) ↔ ¬ V x ∨ Holds V xs := by
  simp [Holds]

@[simp] theorem holds_nil : ¬ Holds V [] := by simp [Holds]

@[simp] theorem holds_append : Holds V (xs ++ ys) ↔ Holds V xs ∨ Holds V ys := by
  simp [Holds,or_and_right,exists_or]

def fallback : Line := [(.mem 0 0, true),(.mem 0 0, false)]

theorem holds_fallback (V : Label → Prop) : Holds V fallback := by
  simp [fallback, Classical.em]

def witnesses (r s b : ℕ) : Line :=
  (gaps s b).map fun d => (Label.gap r s d,true)

theorem holds_witnesses {A : Finset ℕ} {c : Test} {u r s b : ℕ} :
    Holds (meaning A c u) (witnesses r s b) ↔
      ∃ d ∈ gaps s b, Realizes A (r*u) s d := by
  simp [Holds,witnesses,meaning]

def requireTrail (r j k v : ℕ) : Line :=
  if k=0 ∧ v=0 then [] else [(.trail r j k v,false)]

theorem requireTrail_spec {A : Finset ℕ} {c : Test} {u r j k v : ℕ}
    (h : ¬ Holds (meaning A c u) (requireTrail r j k v)) :
    Trail A (r*u+j) k (k*(r*u)+v) := by
  unfold requireTrail at h
  split at h
  · next b => rw [b.1,b.2,Nat.zero_mul,Nat.zero_add]; exact Trail.zero _ _
  · simpa [meaning] using h

def requireCount (i b : ℕ) : Line :=
  if b=0 then [] else [(.count i b,false)]

theorem requireCount_spec {A : Finset ℕ} {c : Test} {u i b : ℕ}
    (h : ¬ Holds (meaning A c u) (requireCount i b)) :
    b ≤ bill A c u i := by
  unfold requireCount at h
  split at h
  · omega
  · simpa [meaning] using h

end Greedy.Upper
