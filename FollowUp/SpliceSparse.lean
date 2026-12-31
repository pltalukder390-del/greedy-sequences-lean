module

public import FollowUp.SpliceCrossings

/-!
# A sparse sequence on which no list can approximate every real slope additively
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

open Filter

noncomputable def width (n : ℕ) : ℝ := (1/4:ℝ)^(n+1)

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem quarter (n : ℕ) : width n = 4 * width (n+1) := by
  unfold width
  rw [pow_succ (1/4:ℝ) (n+1)]
  ring

theorem avoid_intervals (u v : ℕ → ℝ) (pv : ∀ n, 0 < v n)
    (large : ∀ n : ℕ, (n:ℝ)+1 ≤ width (n+1) * v n) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ, (n:ℝ)+1 ≤ |u n - q*v n| := by
  classical
  let advance (n : ℕ) (l : ℝ) :=
    if (l+2*width (n+1))*v n ≤ u n then l else l+3*width (n+1)
  let a : ℕ → ℝ := Nat.rec (1/4:ℝ) advance
  let b (n : ℕ) := a n + width n
  have rel (n : ℕ) : a (n+1) = advance n (a n) := rfl
  have up : Monotone a := by
    apply monotone_nat_of_le_succ
    intro n
    rw [rel]
    unfold advance
    split <;> linarith only [width_pos (n+1)]
  have down : Antitone b := by
    apply antitone_nat_of_succ_le
    intro n
    unfold b
    rw [rel]
    unfold advance
    split <;> linarith only [quarter n,width_pos (n+1)]
  have cover (n m : ℕ) : a m ≤ b n := by
    have each (i : ℕ) : a i ≤ b i := le_add_of_nonneg_right (width_pos i).le
    rcases le_total m n with l|l
    · exact (up l).trans (each n)
    · exact (each m).trans (down l)
  have ok (n : ℕ) : ∀ y ∈ Set.range a, y ≤ b n := by
    rintro _ ⟨m,rfl⟩
    exact cover n m
  let q := sSup (Set.range a)
  have l (n : ℕ) : a n ≤ q :=
    le_csSup (show BddAbove (Set.range a) from ⟨b 0,ok 0⟩) ⟨n,rfl⟩
  have r (n : ℕ) : q ≤ b n := csSup_le (Set.range_nonempty _) (ok n)
  refine ⟨q,lt_of_lt_of_le ?_ (l 0),lt_of_le_of_lt (r 0) ?_,?_⟩
  · change (0:ℝ) < 1/4
    norm_num
  · change (1/4:ℝ)+width 0 < 1
    norm_num [width]
  intro n
  have eq := rel n
  unfold advance at eq
  split at eq
  next h =>
    have sub := r (n+1)
    unfold b at sub
    rw [eq] at sub
    apply le_trans _ (le_abs_self _)
    linarith only [large n,h,mul_le_mul_of_nonneg_right sub (pv n).le]
  next h =>
    have sub := l (n+1)
    rw [eq] at sub
    apply le_trans _ (neg_le_abs _)
    linarith only [large n,h,mul_le_mul_of_nonneg_right sub (pv n).le]

theorem sparse_obstruction {W : ℕ → ℝ} (high : Tendsto W atTop atTop) :
    ∃ X : ℕ → ℕ, Tendsto X atTop atTop ∧
      ∀ H : ℕ → ℝ, ∃ q : ℝ, 0 < q ∧ q < 1 ∧
        Tendsto (fun k => |H (X k) - q*W (X k)|) atTop atTop := by
  have ex (n : ℕ) : ∃ j ≥ n, 0 < W j ∧ (n:ℝ)+1 ≤ width (n+1) * W j :=
    ((eventually_ge_atTop n).and ((high.eventually (eventually_gt_atTop 0)).and
      ((high.const_mul_atTop (width_pos (n+1))).eventually
        (eventually_ge_atTop ((n:ℝ)+1))))).exists
  let X := fun n => (ex n).choose
  have hx := fun n => (ex n).choose_spec
  refine ⟨X,tendsto_atTop_mono (fun n => (hx n).1) tendsto_id,?_⟩
  intro H
  obtain ⟨q,p,l,g⟩ := avoid_intervals (H ∘ X) (W ∘ X)
    (fun n => (hx n).2.1) (fun n => (hx n).2.2)
  refine ⟨q,p,l,tendsto_atTop_atTop.mpr ?_⟩
  intro t
  obtain ⟨n,h⟩ := exists_nat_ge t
  refine ⟨n,fun m hm => le_trans ?_ (g m)⟩
  have : (n:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [this,h]

end Greedy.Splice
