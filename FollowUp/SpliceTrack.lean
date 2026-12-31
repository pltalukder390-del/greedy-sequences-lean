module

public import FollowUp.SpliceSpectrum

/-!
# Moving targets directly in terms of the finite reciprocal maximum
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands Filter

theorem tracking {P : Finset ℕ} (p : Seed P)
    {U : ℕ → ℕ → ℕ} {V R : ℕ → ℕ → ℝ}
    (x : ∀ i, Tendsto (U i) atTop atTop)
    (y : ∀ i, Tendsto (V i) atTop atTop)
    (room : ∀ i, Tendsto (fun k => peak (U i k) - 3*V i k) atTop atTop)
    (slack : ∀ i, Tendsto (R i) atTop atTop) :
    ∃ a, ListValid a ∧ segment (Set.range a) (total P) = P ∧
      Tendsto (partialMass (Set.range a)) atTop atTop ∧
      Tendsto (fun n => peak n - 3 * partialMass (Set.range a) n) atTop atTop ∧
      ∀ i, ∃ᶠ k in atTop, Precision (U i k) (V i k) (R i k)
        (partialMass (Set.range a) (U i k)) := by
  have w := linear_envelope (c:=1/3) (by norm_num) le_rfl
  have req (i : ℕ) : Request (fun n => 1/3 * peak n) (U i) (V i) (R i) := by
    refine ⟨x i,y i,?_,slack i⟩
    exact ((room i).atTop_div_const (by norm_num : (0:ℝ) < 3)).congr (fun k => by ring)
  obtain ⟨a,v,e,g,m,o⟩ := under_envelope w p req
  exact ⟨a,v,e,g,(m.const_mul_atTop (by norm_num : (0:ℝ) < 3)).congr (fun n => by ring),o⟩

end Greedy.Splice
