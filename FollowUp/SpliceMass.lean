module

public import FollowUp.SpliceChoice
public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# A one-sided reserve for reciprocal mass
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

noncomputable section

def recSum (A : Finset ℕ) : ℝ := ∑ a ∈ A, (1:ℝ)/a

def reserve (P B C : Finset ℕ) : ℝ := (total P : ℝ) + 3*total B - total C

def Saved (P B C : Finset ℕ) : Prop :=
  ∀ t : ℕ, 0 < t → (∀ x ∈ B, x ≤ t) →
    recSum P + recSum B / 3 + reserve P B C / (9*(t:ℝ)^2) ≤ recSum C

variable {P B C : Finset ℕ} {b y : ℕ}

theorem recSum_insert (ht : Below B b) :
    recSum (insert b B) = 1/(b:ℝ) + recSum B :=
  sum_insert ht.new

theorem recSum_nonneg (A : Finset ℕ) : 0 ≤ recSum A :=
  sum_nonneg (fun _ _ => by positivity)

theorem reserve_add (P : Finset ℕ) (hb : Below B b) (hy : Below C y) :
    reserve P (insert b B) (insert y C) = reserve P B C + 3*b - y := by
  unfold reserve
  rw [total_insert hb,total_insert hy]
  push_cast
  ring

theorem tangent {r s : ℝ} (pr : 0 < r) (ps : 0 < s) :
    1/r/3 + (3*r-s)/(9*r^2) ≤ 1/s := by
  field_simp
  linarith only [sq_nonneg (3*r-s)]

theorem Saved.add (prev : Saved P B C) (hb : Below B b) (hy : Below C y)
    (pb : 0 < b) (py : 0 < y)
    (hr : 0 ≤ reserve P (insert b B) (insert y C)) :
    Saved P (insert b B) (insert y C) := by
  intro t _ le
  have bt := le b (mem_insert_self _ _)
  have old := prev b pb (fun x hx => (hb x hx).le)
  have hd : (0:ℝ) < b := by exact_mod_cast pb
  have he : (0:ℝ) < y := by exact_mod_cast py
  have heq := reserve_add P hb hy
  have d : 9*(b:ℝ)^2 ≤ 9*(t:ℝ)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (by exact_mod_cast bt) _) (by norm_num)
  have small := div_le_div_of_nonneg_left hr (by positivity) d
  apply le_trans (add_le_add_right small _)
  rw [heq,recSum_insert hb,recSum_insert hy,add_sub_assoc,add_div,add_div]
  linarith only [old,tangent hd he]

theorem Saved.mass (h : Saved P B C) (hr : 0 ≤ reserve P B C) :
    recSum P + recSum B / 3 ≤ recSum C := by
  have save := h (total B+1) (by omega) (fun _ e => (member_le_total e).trans (by omega))
  exact (le_add_of_nonneg_right (div_nonneg hr (by positivity))).trans save

end

end Greedy.Splice
