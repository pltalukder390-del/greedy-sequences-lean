module

public import Conjectures.Traps.Balance
public import Conjectures.Traps.Decide
public import Conjectures.Greedy.Survival
public import Mathlib.Data.Fintype.BigOperators

/-!
# A coefficient-only decision procedure for eventual periodicity, S ≥ 2

The explicit bound is meant to prove computability, not efficiency.
For a given small machine use Reads.scan_iff with its own state count.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Form

open Trap
variable {F : Form} {a : ℕ → ℤ}

def maxStates (F : Form) : ℕ :=
  let r := (F.radius F.gapBound).toNat
  (r+1)*2^(2*r+1)

def selected (F : Form) (n : ℕ) : Bool :=
  decide (∃ i < n, F.compute i = (n:ℤ))

/-- False for a dead sequence as well as for a nonperiodic one. The
function survives distinguishes these two cases. -/
def periodic (F : Form) : Bool :=
  F.survives && scan F.slope.toNat F.maxStates F.selected

theorem selected_iff (run : F.Run a) (n : ℕ) :
    F.selected n = true ↔ Occurs a (n:ℤ) := by
  rw [selected,decide_eq_true_eq,← run.eq_compute]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,hi⟩
  rintro ⟨i,hi⟩
  exact ⟨i,by have := run.growth i; omega,hi⟩

theorem reads_window (run : F.Run a) (hs : 2 ≤ F.slope) :
    Reads F.slope.toNat (window a (F.radius F.gapBound)) (fun n => Occurs a n) := by
  obtain ⟨hg,gaps⟩ := effective_gaps run hs
  have hr := radius_pos (F := F) hs hg
  refine ⟨by omega,?_,?_⟩
  · intro x y he r h
    obtain ⟨lo,eq⟩ := window_eq.mp he
    rcases lo with rfl|⟨hx,hy⟩
    · rfl
    have lower (t : ℕ) : (t:ℤ) ≤ F.slope*t+r := by
      have := mul_le_mul_of_nonneg_right hs (Int.natCast_nonneg t)
      omega
    rw [window_eq]
    simp only [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0 ≤ F.slope)]
    exact ⟨Or.inr ⟨hx.trans (lower _),hy.trans (lower _)⟩,
      agree_child run hs hg gaps hx hy eq (by omega) (by omega)⟩
  intro x y he
  simpa using (window_eq.mp he).2 0 (by simpa using hr.le)

theorem window_size (hs : 2 ≤ F.slope) (hg : 0 < F.gapBound) :
    Fintype.card (State (F.radius F.gapBound)) = F.maxStates := by
  have := radius_pos (F := F) hs hg
  unfold State maxStates
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,Int.card_Icc]
  rw [show (F.radius F.gapBound+1- -F.radius F.gapBound).toNat =
    2*(F.radius F.gapBound).toNat+1 by omega]

theorem periodic_iff (F : Form) (hs : 2 ≤ F.slope) :
    F.periodic = true ↔ ∃ a, F.Run a ∧ PeriodicGaps a := by
  have test (a : ℕ → ℤ) (h : F.Run a) :
      scan F.slope.toNat F.maxStates F.selected = true ↔ PeriodicGaps a :=
    ((reads_window h hs).scan_iff (window_size hs (effective_gaps h hs).1).le
      (selected_iff h)).trans (periodic_iff_gaps h)
  rw [periodic,Bool.and_eq_true,F.survives_iff hs]
  constructor
  · rintro ⟨⟨a,h⟩,good⟩
    exact ⟨a,h,(test a h).mp good⟩
  rintro ⟨a,h,per⟩
  exact ⟨⟨a,h⟩,(test a h).mpr per⟩

/-- End-to-end version: no survival, bounded-gap or automaton input. -/
theorem enters_trap_iff (F : Form) (hs : 2 ≤ F.slope) :
    F.periodic = true ↔ ∃ a, F.Run a ∧
      ∃ (t : ℕ → ℤ) (h : ℕ) (q : ℤ), Full F t h q ∧ Tail (Occurs a) (Residues t 0 h q) := by
  rw [periodic_iff F hs]
  apply exists_congr
  intro a
  exact and_congr_right fun run => conjecture_1_22 run hs

end Greedy.Form
