module

public import FollowUp.HarmonicReflection

/-!
# Integer potentials for the two word layers
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

/-- Indices of the score tables are residues of the window origin. A
potential for a sum sees only the pattern of sums of the same length. -/
structure Sheet where
  w : ℕ
  m : ℕ
  D : ℤ
  cap : ℕ → ℤ
  flat : ℕ → ℤ
  phi : ℕ → ℕ → Finset ℕ → ℤ
  fee : ℕ → Finset ℕ → ℕ → ℤ
  shift : ℕ → ℕ → Finset ℕ → Finset ℕ → ℤ
  bridge : ℕ → Finset ℕ → ℤ

def pref (w : ℕ) (X : Finset ℕ) := X.filter (fun x => x+1 < w)
def post (w : ℕ) (X : Finset ℕ) := sectionAt X 1 (w-1)

namespace Sheet

variable (d : Sheet)

/-- For a long, unresolved block the score uses a uniform lower value. -/
def send (k r : ℕ) (U : Finset ℕ) : ℤ :=
  if 0 ∈ U then
    let S := localSums k U
    if ne : S.Nonempty then
      let t := S.min' ne
      d.phi k ((k*r+t) % d.m) (sectionAt S t d.w)
    else d.flat k
  else 0

def receive (k r : ℕ) (V : Finset ℕ) : ℤ :=
  if 0 ∈ V then d.phi k r V else 0

def hole (r : ℕ) (U V : Finset ℕ) (j : ℕ) : ℤ :=
  if j ∈ U ∨ j ∈ V then 0 else d.fee r V j

def capacity (r : ℕ) (U V : Finset ℕ) : ℤ :=
  ∑ j ∈ range d.w, d.hole r U V j

def value (r : ℕ) (U : Finset ℕ) (p : Report) : ℤ :=
  d.fee ((2*r+p.2)%d.m) (sectionAt (localSums 2 U) p.2 d.w) (place p)

def charge (r : ℕ) (U V : Finset ℕ) : ℤ :=
  ∑ p ∈ reports d.w U V, d.value r U p

def edge (k r : ℕ) (U V : Finset ℕ) : ℤ :=
  d.shift k r (pref d.w U) (pref d.w V)

def leave (k r : ℕ) (U V : Finset ℕ) : ℤ :=
  d.shift k ((r+1)%d.m) (post d.w U) (post d.w V)

def transfer (k r : ℕ) (U V : Finset ℕ) : ℤ :=
  (k:ℤ) * d.receive k r V - d.send k r U

def score (k r : ℕ) (U V : Finset ℕ) : ℤ :=
  d.edge k r U V - d.leave k r U V + d.transfer k r U V +
    if k = 2 then
      (if 0 ∈ U then d.D else 0) + d.bridge r U +
        (2 * d.capacity r U V - d.charge r U V)
    else -d.bridge r U

end Sheet

/-- Bounds in the certificate, kept separate from the data arrays. -/
structure Margin where
  B : ℤ
  C : ℤ
  L : ℤ

def allowed (w k : ℕ) (U V : Finset ℕ) : Prop :=
  U ⊆ range w ∧ V ⊆ range w ∧ Disjoint U V ∧
    ∀ x ∈ V, ∀ y ∈ V, x < y → x+k ≤ y

instance (w k : ℕ) (U V : Finset ℕ) : Decidable (allowed w k U V) := by
  unfold allowed
  infer_instance

def checks (d : Sheet) (b : Margin) (k r : ℕ) (U V : Finset ℕ) : Prop :=
  |d.edge k r U V| ≤ b.L ∧ |d.receive k r V| ≤ b.B ∧
  (k = 2 → (∀ j ∈ range d.w, 0 ≤ d.hole r U V j) ∧ d.capacity r U V ≤ b.C) ∧
  d.score k r U V ≤ d.cap k

instance (d : Sheet) (b : Margin) (k r : ℕ) (U V : Finset ℕ) :
    Decidable (checks d b k r U V) := by
  unfold checks
  infer_instance

structure Sound (d : Sheet) (b : Margin) : Prop where
  width : 0 < d.w
  phases : 0 < d.m
  scale : 0 < d.D
  slope : 0 ≤ d.cap 2 + d.cap 3
  phiBound : 0 ≤ b.B
  feeBound : 0 ≤ b.C
  shiftBound : 0 ≤ b.L
  single : ∀ k, k = 2 ∨ k = 3 → ∀ r < d.m, d.flat k ≤ d.phi k r {0}
  test : ∀ k, k = 2 ∨ k = 3 → ∀ r < d.m, ∀ U V, allowed d.w k U V → checks d b k r U V

end Greedy.Harmonic
