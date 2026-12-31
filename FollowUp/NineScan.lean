module

public import FollowUp.NineSound

/-!
# Interval checks and a packed representation for ternary certificates
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

/-- A test on a half-open interval of natural numbers. -/
def Holds (f : ℕ → Bool) (a b : ℕ) := ∀ i, a≤i → i<b → f i=true

def scan (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => f (a+k) && scan f a k

namespace Holds
variable {f : ℕ → Bool} {a b c : ℕ}

theorem join (l : Holds f a b) (r : Holds f b c) : Holds f a c := by
  intro i u v
  rcases lt_or_ge i b with t|t
  · exact l i u t
  exact r i t v

theorem checked (s : scan f a (b-a)=true) : Holds f a b := by
  intro i l u
  have aux (n : ℕ) (w : i<a+n) (z : scan f a n=true) : f i=true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [scan,Bool.and_eq_true] at z
      rcases lt_or_eq_of_le (show i≤a+n by omega) with t|rfl
      · exact ih t z.2
      exact z.1
  exact aux _ (by omega) s

end Holds

namespace Machine
variable (M : Machine) (p : Spec)

def rowTest (i : ℕ) := decide (M.vertex p i)
def pairTest (i : ℕ) := decide (M.edge p i)

theorem checked {i : ℕ} (w : M.init p i) (v : Holds (M.rowTest p) 0 M.size)
    (e : Holds (M.pairTest p) 0 M.count) : M.Valid p :=
  ⟨⟨_,w⟩,fun k t => of_decide_eq_true (v k (Nat.zero_le _) t),
    fun k t => of_decide_eq_true (e k (Nat.zero_le _) t)⟩
end Machine

/-- Untrusted certificate. State pages use 32 records of 200 bits; ordered
pair pages use 128 records of 39 bits. Both are little-endian within a page. -/
structure Packed where
  size : ℕ
  count : ℕ
  rows : ℕ → ℕ
  edges : ℕ → ℕ

namespace Packed
variable (C : Packed)

def row (i : ℕ) := C.rows (i/32) >>> (200*(i%32))
def edge (i : ℕ) := C.edges (i/128) >>> (39*(i%128))

def decode (z : ℕ) : Cell :=
  ⟨z.testBit 0,(z >>> 1)%32,(z >>> 6)%32,(z >>> 11)%32,(z >>> 16)%32,
    (z >>> 40)%295147905179352825856,(z >>> 28)%4096,(z >>> 21)%128⟩

def machine : Machine where
  size := C.size
  count := C.count
  cell i := decode (C.row i)
  step i j := (C.row i >>> (108+13*j))%8192
  parent i := (C.row i >>> 173)%8192
  digit i := (C.row i >>> 186)%4
  inner i j := (C.row i >>> (147+13*j))%8192
  left i := C.edge i %8192
  right i := (C.edge i >>> 13)%8192
  outer i := (C.edge i >>> 26)%8192

def project (i : ℕ) := (C.row i >>> 188)%4096

end Packed

end Greedy.Ternary
