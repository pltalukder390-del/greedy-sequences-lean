module

public import Conjectures.Nonpositive.Verify

/-!
# A pure eight-step cycle at zero sum

The vector (-2,1,3,-2) begins with gaps 1,1,2,2,1,3,3,5.
The certificate checks all infinite repetitions of this word.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Nonpositive

def sample : Form where
  d := 3
  c i := if i = 0 then -2 else if i = 1 then 1 else 3
  last := -2
  last_ne := by decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem cycle_checked : sample.checkZero 0 8 = true := by decide +kernel

theorem cycle :
    sample.Run sample.compute ∧
    (∀ i, sample.compute (i+8)-sample.compute i = 18) ∧
    (∀ a, sample.Run a → DensityCauchy a) := by
  obtain ⟨_,hr,hp⟩ := Form.checkZero_sound cycle_checked
  refine ⟨hr,?_,fun a ha => ?_⟩
  · have base : sample.compute 8 - sample.compute 0 = 18 := by decide +kernel
    intro i
    induction i with
    | zero => exact base
    | succ i ih =>
      have h := hp i (by omega)
      rw [show i.succ+8 = i+8+1 by omega]
      change sample.compute (i+8+1) - sample.compute (i+8) =
        sample.compute (i+1) - sample.compute i at h
      omega
  rw [ha.eq_compute]
  exact (density_iff_periodic_zero hr (by decide)).mpr ⟨0,8,by decide,hp⟩

end Greedy.Nonpositive
