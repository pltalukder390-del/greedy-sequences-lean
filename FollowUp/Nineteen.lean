module

public import FollowUp.BinaryBlocks

/-!
# A checked 19-state machine for (1, 1) and (1, 3)

Numbering is by least integer representative. The candidate tables
are checked for all 56 listed triples and verified against the greedy rules.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Binary.ST
open ShortGaps Several

abbrev Q := Fin 19

def machine : Machine Q where
  root := 0
  left i := ([0,2,1,5,1,4,8,9,11,1,13,4,15,16,7,1,16,10,
    10] : List Q)[i.val]?.getD 0
  right i := ([1,3,4,6,1,7,1,10,12,9,14,7,14,17,8,4,18,1,
    9] : List Q)[i.val]?.getD 0
  output i := ([false,true,true,false,true,false,false,false,false,true,false,true,false,false,true,false,false,true,
    true] : List Bool)[i.val]?.getD false
  fixed := rfl

def triples : List (Triple Q) :=
  [⟨0,1,2⟩,⟨1,2,3⟩,⟨2,3,1⟩,⟨3,1,4⟩,⟨1,4,5⟩,⟨4,5,6⟩,
    ⟨5,6,2⟩,⟨6,2,3⟩,⟨3,1,1⟩,⟨1,1,4⟩,⟨1,4,7⟩,⟨4,7,8⟩,
    ⟨7,8,1⟩,⟨8,1,1⟩,⟨2,3,2⟩,⟨3,2,3⟩,⟨1,1,9⟩,⟨1,9,10⟩,
    ⟨9,10,11⟩,⟨10,11,12⟩,⟨11,12,2⟩,⟨12,2,3⟩,⟨5,6,1⟩,⟨6,1,4⟩,
    ⟨3,1,9⟩,⟨1,9,13⟩,⟨9,13,14⟩,⟨13,14,4⟩,⟨14,4,7⟩,⟨4,7,15⟩,
    ⟨7,15,14⟩,⟨15,14,1⟩,⟨14,1,4⟩,⟨8,1,2⟩,⟨1,9,16⟩,⟨9,16,17⟩,
    ⟨16,17,7⟩,⟨17,7,8⟩,⟨9,10,1⟩,⟨10,1,4⟩,⟨7,8,2⟩,⟨8,2,3⟩,
    ⟨9,16,18⟩,⟨16,18,10⟩,⟨18,10,1⟩,⟨10,1,9⟩,⟨13,14,2⟩,⟨14,2,3⟩,
    ⟨11,12,1⟩,⟨12,1,4⟩,⟨18,10,9⟩,⟨10,9,13⟩,⟨8,1,4⟩,⟨15,14,2⟩,
    ⟨13,14,1⟩,⟨14,1,9⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem closure : machine.Closure triples := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem valid : ∀ t ∈ triples, machine.test t := by decide +kernel

set_option maxRecDepth 8192 in
theorem start : machine.Start := by
  unfold Machine.Start Machine.pred
  decide +kernel

theorem correct {a : ℕ → ℤ} (h : Process a) (n : ℕ) :
    Occurs a n ↔ machine.word n = true :=
  machine.certify triples closure valid start h n

theorem automatic {a : ℕ → ℤ} (h : Process a) :
    Automatic 2 (fun n => Occurs a n) := by
  have eq : (fun n : ℕ => Occurs a n) = (fun n : ℕ => machine.word n = true) :=
    funext fun n => propext (correct h n)
  rw [eq]
  exact machine.automatic

def witness (i : Q) : ℕ := ([0,1,2,3,5,6,7,13,14,26,27,28,29,54,55,58,108,109,
    217] : List ℕ)[i.val]?.getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem reachable : ∀ i, machine.atNum (witness i) = i := by decide +kernel

set_option maxRecDepth 8192 in
theorem reset : ∀ i, machine.suffix 11 1756 i = 4 := by decide +kernel

end Greedy.Binary.ST
