module

public import Conjectures.Traps.Certificate

/-!
# Three multi-residue examples in Thanh, Section 3.7

Each witness includes all terms before the first full repetition.
The checks below reduce inside the kernel.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Trap

def eight : Form := ⟨4,fun i => ([-2,6,-3,0] : List ℤ)[i]?.getD 0,1,by decide⟩
def eleven : Witness := ⟨[1,2,3,4,5,7,8,10],0,8,11,18⟩

def six : Form := ⟨4,fun i => ([6,-3,-2,3] : List ℤ)[i]?.getD 0,-2,by decide⟩
def twelve : Witness := ⟨[1,2,3,4,5,6,7,9,13,14,16,18,19,21,22,24],8,8,12,24⟩

def symmetric : Form := ⟨5,fun i => ([-3,-3,7,7,-3] : List ℤ)[i]?.getD 0,-3,by decide⟩
def sixteen : Witness := ⟨[1,2,3,4,5,6,10,11,12,13,14,15],0,12,16,26⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem certified : eleven.check eight = true ∧ twelve.check six = true ∧
    sixteen.check symmetric = true := by decide +kernel

theorem multi_class :
    (eight.Run eleven.seq ∧ Shift eleven.seq 0 8 11) ∧
    (six.Run twelve.seq ∧ Shift twelve.seq 8 8 12) ∧
    (symmetric.Run sixteen.seq ∧ Shift sixteen.seq 0 12 16) := by
  obtain ⟨a,b,c⟩ := certified
  exact ⟨⟨(Witness.sound a).1,(Witness.sound a).2.1⟩,
    ⟨(Witness.sound b).1,(Witness.sound b).2.1⟩,
    ⟨(Witness.sound c).1,(Witness.sound c).2.1⟩⟩

end Greedy.Trap
