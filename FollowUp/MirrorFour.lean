module

public import FollowUp.MirrorProfile

/-!
# The isolated period 114 and its 53 residues
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

def word4 := coded 126 114
    0x21f07c016c83e1f0f803a65b20f87c3e
    0x7c1f0f83e01b650e987c03e0f0f8

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checked4 : verify 4 10 126 114 word4 = true := by
  decide +kernel

def exceptional : ℤ → Prop := pattern 0x7c1f0f83e01b650e987c03e0f0f8

theorem primitive4 : Primitive exceptional 114 := by
  apply primitive_bits
  decide +kernel

theorem profile4 : Profile 4 10 126 114 exceptional := by
  apply profile_bits (u := 49) (by decide) (by decide) (by decide) (by decide)
    checked4 (by decide +kernel)
  exact coded_exact (by decide) (by decide) _ primitive4 (fun _ _ _ => Iff.rfl)
    (by unfold mismatch; decide +kernel)

def residues4 : Finset ℕ :=
  (range 114).filter fun n => (0x7c1f0f83e01b650e987c03e0f0f8 : ℕ).testBit n

theorem mem4 (n : ℕ) : n ∈ residues4 ↔ n < 114 ∧ exceptional n := by
  simp [residues4,exceptional,pattern]

theorem count4 : residues4.card = 53 := by decide +kernel

theorem asymmetric4 : ¬ Symmetric 114 exceptional := by
  intro s
  exact (by unfold exceptional pattern; decide +kernel :
    ¬(exceptional 3 ↔ exceptional ((-3)%114))) (s 3 (by omega) (by omega))

end Greedy.Mirror
