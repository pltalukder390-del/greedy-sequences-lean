module

public import FollowUp.DefectMass

/-!
# Distinct rules and periodic coverage when only minimum separations are imposed
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

def scheduled (L : List Form) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∃ f : ℕ → Form, (∀ x, f x ∈ L) ∧ (∀ x, f (x+K) = f x) ∧
    ∀ x y, x < y → f x = f y → (x:ℤ)+(f x).slope ≤ y

def slow (n i : ℕ) : Form :=
  if i = 0 then special n else extra n (i-1)

def slot (n x : ℕ) : Form :=
  if x%3 = 0 then first else if x%3 = 1 then second else slow n (x/3%(n+2))

variable {n i j x y : ℕ}

theorem extra_injective (n : ℕ) : Function.Injective (extra n) := by
  intro i j e
  have h := congrArg (fun F => F.c 0) e
  simp [extra,two,weights] at h
  exact h

theorem slow_slope (h : i < n+2) :
    (slow n i).slope = if i = 0 then period n-1 else period n := by
  rw [slow]
  split
  · exact special_slope n
  exact extra_slope (by omega)

theorem slow_bounds (h : i < n+2) :
    3 < (slow n i).slope ∧ (slow n i).slope ≤ period n := by
  have := period_le n
  rw [slow_slope h]
  split <;> omega

theorem slow_unique (h : i < n+2) (g : j < n+2) (e : slow n i = slow n j) : i = j := by
  have t := congrArg Form.slope e
  rw [slow_slope h,slow_slope g] at t
  by_cases a : i = 0
  · split at t <;> split at t <;> omega
  by_cases b : j = 0
  · rw [ite_eq_right a,ite_eq_left b] at t
    omega
  rw [slow,slow,ite_eq_right a,ite_eq_right b] at e
  have := extra_injective n e
  omega

theorem slow_mem (h : i < n+2) : slow n i ∈ family n := by
  unfold slow family
  split
  · simp
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (extra_mem (by omega))))

theorem slot_mem (n x : ℕ) : slot n x ∈ family n := by
  unfold slot
  split
  · simp [family]
  split
  · simp [family]
  exact slow_mem (Nat.mod_lt _ (by omega))

theorem slot_cycle (n x : ℕ) : slot n (x+3*(n+2)) = slot n x := by
  rw [slot,slot,show (x+3*(n+2))%3=x%3 by omega,
    show (x+3*(n+2))/3=x/3+(n+2) by omega,Nat.add_mod_right]

theorem phase_gap (lo : x < y) (u : x%3=2) (v : y%3=2)
    (e : x/3%(n+2) = y/3%(n+2)) : (x:ℤ)+period n ≤ y := by
  have g : (n+2) ∣ (y/3-x/3) := (Nat.modEq_iff_dvd' (by omega)).mp e
  have := Nat.le_of_dvd (show 0 < y/3-x/3 by omega) g
  unfold period
  omega


theorem first_ne_second : first ≠ second := by
  intro h
  have := congrArg Form.d h
  change 1 = 2 at this
  omega

theorem same_day (e : slot n x = slot n y) : x%3 = y%3 := by
  have px := (slow_bounds (n := n) (i := x/3%(n+2)) (Nat.mod_lt _ (by omega))).1
  have py := (slow_bounds (n := n) (i := y/3%(n+2)) (Nat.mod_lt _ (by omega))).1
  have s := first_slope
  have t := second_slope
  unfold slot at e
  split_ifs at e <;> have := congrArg Form.slope e <;>
    first | omega | exact (first_ne_second e).elim | exact (first_ne_second e.symm).elim

theorem slot_gap (lo : x < y) (e : slot n x = slot n y) :
    (x:ℤ)+(slot n x).slope ≤ y := by
  have h := same_day e
  unfold slot at *
  by_cases a : x%3 = 0
  · rw [ite_eq_left a,first_slope]
    omega
  by_cases b : x%3 = 1
  · rw [ite_eq_right a,ite_eq_left b,second_slope]
    omega
  rw [ite_eq_right a,ite_eq_right b,ite_eq_right (show y%3 ≠ 0 by omega),
    ite_eq_right (show y%3 ≠ 1 by omega)] at e
  rw [ite_eq_right a,ite_eq_right b]
  have lt := Nat.mod_lt (x/3) (show 0 < n+2 by omega)
  have u := slow_unique lt (Nat.mod_lt _ (by omega)) e
  have t := phase_gap lo (by omega) (by omega) u
  have := (slow_bounds lt).2
  omega

theorem family_scheduled (n : ℕ) : scheduled (family n) :=
  ⟨3*(n+2),by omega,slot n,slot_mem n,slot_cycle n,fun _ _ l e => slot_gap l e⟩

end Greedy.Defect
