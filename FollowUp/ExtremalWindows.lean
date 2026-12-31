module

public import FollowUp.ExtremalRanks

/-!
# Order-preserving windows

Outputs increase strictly along an increasing input and lie beyond
their last input. Only weak monotonicity is needed when comparing
two different windows. The operator need not be linear.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Extremal
open Finset

structure Window where
  d : ℕ
  out : (ℕ → ℤ) → ℕ → ℤ
  later : ∀ {a}, Ordered a → ∀ i, a (i+d) < out a i
  increasing : ∀ {a}, Ordered a → StrictMono (out a)
  mono : ∀ {a b}, Ordered a → Ordered b → ∀ {i j : ℕ}, i ≤ j →
    (∀ k ≤ d, a (i+k) ≤ b (j+k)) → out a i ≤ out b j

structure Valid (w : Window) (a : ℕ → ℤ) (N : ℕ) : Prop extends Ordered a where
  avoid : ∀ i j, a i ≤ N → w.out a j ≠ a i

structure Complete (w : Window) (a : ℕ → ℤ) : Prop extends Ordered a where
  holes : ∀ x, 0 < x → (¬ Occurs a x ↔ Occurs (w.out a) x)

variable {w : Window} {a b : ℕ → ℤ} {i j k x y N : ℕ} {z : ℤ}

def exceptions (w : Window) (a : ℕ → ℤ) (x : ℕ) := free a (w.out a) x

def excess (w : Window) (a b : ℕ → ℤ) (x : ℕ) :=
  ((exceptions w a x) \ (exceptions w b x)).card

theorem Window.ordered (w : Window) (h : Ordered a) : Ordered (w.out a) :=
  ⟨fun i => (h.pos _).trans (w.later h i),w.increasing h⟩

theorem exception_mem (h : Ordered a) :
    z ∈ exceptions w a x ↔ 0 < z ∧ z ≤ x ∧ ¬ Occurs a z ∧ ¬ Occurs (w.out a) z :=
  free_mem h (w.ordered h)

theorem exceptions_mono (h : Ordered a) (xy : x ≤ y) :
    exceptions w a x ⊆ exceptions w a y := by
  intro z hz
  obtain ⟨pos,lo,p,q⟩ := (exception_mem h).mp hz
  exact (exception_mem h).mpr ⟨pos,by omega,p,q⟩

theorem excess_mono (p : Ordered a) (q : Ordered b) (w : Window) :
    Monotone (excess w a b) := by
  intro x y xy
  apply card_le_card
  intro z hz
  obtain ⟨l,r⟩ := mem_sdiff.mp hz
  refine mem_sdiff.mpr ⟨exceptions_mono p xy l,fun hy => r ?_⟩
  obtain ⟨pos,_,u,v⟩ := (exception_mem q).mp hy
  exact (exception_mem q).mpr ⟨pos,((exception_mem p).mp l).2.1,u,v⟩

theorem Complete.valid (h : Complete w a) (N : ℕ) : Valid w a N :=
  ⟨h.toOrdered,fun i j _ eq => (h.holes _ (h.pos i)).mpr ⟨j,eq⟩ ⟨i,rfl⟩⟩

theorem Complete.empty (h : Complete w a) (x : ℕ) : exceptions w a x=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨pos,_,l,r⟩ := (exception_mem h.toOrdered).mp hz
  exact r ((h.holes _ pos).mp l)

theorem Valid.partition (p : Valid w a N) (le : x ≤ N) :
    rank a x + rank (w.out a) x + (exceptions w a x).card=x :=
  Extremal.partition p.toOrdered (w.ordered p.toOrdered)
    (fun i j l => p.avoid i j (by omega))

theorem Valid.balance (p : Valid w a N) (q : Valid w b N) (le : x ≤ N) :
    rank a x + rank (w.out a) x + excess w a b x =
    rank b x + rank (w.out b) x + excess w b a x := by
  have := p.partition le
  have := q.partition le
  have r := card_sdiff_add_card_inter (exceptions w a x) (exceptions w b x)
  have s := card_sdiff_add_card_inter (exceptions w b x) (exceptions w a x)
  rw [inter_comm] at s
  unfold excess
  omega

theorem Window.transfer (w : Window) (ha : Ordered a) (hb : Ordered b)
    (bound : ∀ y : ℕ, y < x → rank a y ≤ rank b y + k) :
    rank (w.out a) x ≤ rank (w.out b) x + k := by
  by_contra! wrong
  let i := rank (w.out b) x
  have low : w.out a (i+k) ≤ x := (w.ordered ha).lt_rank.mp wrong
  have high : (x:ℤ) < w.out b i := (w.ordered hb).at_rank x
  refine high.not_ge (le_trans (w.mono hb ha (Nat.le_add_right i k) ?_) low)
  intro j hj
  let z := a (i+k+j)
  have pos : 0 < z := ha.pos _
  have small : z < x := (ha.inc.monotone (Nat.add_le_add_left hj _)).trans_lt
    ((w.later ha _).trans_le low)
  have count : i+k+j < rank a z.toNat := ha.lt_rank.mpr (by unfold z; omega)
  have := bound z.toNat (by omega)
  have h := hb.lt_rank.mp (show i+j < rank b z.toNat by omega)
  exact h.trans (by change (z.toNat:ℤ) ≤ z; omega)

end Greedy.Extremal
