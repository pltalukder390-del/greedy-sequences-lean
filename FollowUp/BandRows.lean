module

public import FollowUp.BandAvoid

/-!
# Finite tables of periodic bands

A row retains integers x satisfying aN < scale*x ≤ bN and a residue test.
To hand off to the finite proof we generate every overlap from the
endpoints, independently of the supplied list of gap patterns.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

def scale : ℕ := 4898880

def denom : ℕ := 9676800

structure Band where
  lo : ℕ
  hi : ℕ
  p : ℕ
  w : ℕ
  cnt : ℕ
  deriving DecidableEq

def Band.selects (s : Band) (N x : ℕ) : Prop :=
  s.lo*N < scale*x ∧ scale*x ≤ s.hi*N ∧ s.w.testBit (x%s.p) = true

instance (s : Band) (N x : ℕ) : Decidable (s.selects N x) := by
  unfold Band.selects
  infer_instance

def Band.meets (s d : Band) (k : ℕ) : Prop :=
  k*s.lo < d.hi ∧ d.lo < k*s.hi

instance (s d : Band) (k : ℕ) : Decidable (s.meets d k) := by
  unfold Band.meets
  infer_instance

def contacts (s : Band) (T : List Band) : List (ℕ × Band) :=
  [2,3,4,5,6,7].flatMap fun k =>
    (T.filter fun d => decide (s.meets d k)).map fun d => (k,d)

def Cleared (s : Band) (u : ℕ × Band) : Prop :=
  Avoids u.1 s.p s.w u.2.p u.2.w

def Clean (T : List Band) (s : Band) : Prop :=
  ∀ d ∈ T, ∀ k : ℕ, 2 ≤ k → k ≤ 7 → s.meets d k →
    Avoids k s.p s.w d.p d.w

theorem of_contacts {s : Band} {T : List Band} {R : List (ℕ × Band)}
    (h : contacts s T = R) (hc : ∀ u ∈ R, Cleared s u) : Clean T s := by
  intro d hd k hk hk' meet
  apply hc (k,d)
  rw [← h,contacts,List.mem_flatMap]
  refine ⟨k,?_,List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true meet⟩,rfl⟩⟩
  simp only [List.mem_cons,List.not_mem_nil]
  omega

theorem vacuous {s : Band} {T : List Band} (hs : scale ≤ 2*s.lo)
    (ht : ∀ d ∈ T, d.hi ≤ scale) : Clean T s := by
  intro d hd k hk _ meet
  have := Nat.mul_le_mul_right s.lo hk
  have := ht d hd
  unfold Band.meets at meet
  omega

theorem all_cons {α : Type} {P : α → Prop} {a : α} {t : List α}
    (ha : P a) (ht : ∀ x ∈ t, P x) : ∀ x ∈ a :: t, P x :=
  List.forall_mem_cons.mpr ⟨ha,ht⟩

theorem all_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by simp

end Greedy.Bands
