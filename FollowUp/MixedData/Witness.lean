module

public import FollowUp.MixedData.Trace0
public import FollowUp.MixedData.Trace1

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Exact.Data
open Ternary

theorem genuine : A.Checked 35383 :=
  ⟨by decide +kernel,by decide +kernel,(Holds.join segmentTrace0 segmentTrace1)⟩

theorem witness {a : ℕ → ℤ} (r : Pathway a) :
    a 35382=74011 ∧ a 35383=74020 := by
  rw [(genuine.correct r 35382 (by decide)).1,(genuine.correct r 35383 (by decide)).1]
  decide +kernel

end Greedy.Mixed.Exact.Data
