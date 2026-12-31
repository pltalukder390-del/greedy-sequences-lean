module

public import FollowUp.EightBlocks

/-!
# A checked 54-state machine for (1, 3) and (4, 4)

Numbering is by least integer representative. The candidate tables
are checked for all 158 listed triples and verified against the greedy rules.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Binary.TU
open ShortGaps Several

abbrev Q := Fin 54

def machine : Machine Q where
  root := 0
  left i := ([0,2,2,5,7,9,11,9,14,16,2,18,20,2,23,24,19,26,
    28,1,24,30,32,33,34,36,9,2,38,23,40,14,9,42,28,29,
    33,44,27,1,44,36,36,30,48,32,50,51,16,40,52,23,2,44] : List Q)[i.val]?.getD 0
  right i := ([1,3,4,6,8,10,12,13,15,1,17,19,21,22,10,25,6,27,
    21,10,29,31,30,25,35,31,1,37,39,2,41,6,2,22,43,30,
    41,45,46,2,22,35,47,35,47,49,23,8,13,25,48,13,53,3] : List Q)[i.val]?.getD 0
  output i := ([false,true,true,true,true,true,false,true,false,false,true,true,false,true,true,false,true,true,
    false,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,
    false,true,true,true,true,true,true,true,true,true,false,true,false,false,true,true,false,true] : List Bool)[i.val]?.getD false
  fixed := rfl

def triples : List (Triple Q) :=
  [⟨0,1,2⟩,⟨1,2,3⟩,⟨2,3,2⟩,⟨3,2,4⟩,⟨2,4,5⟩,⟨4,5,6⟩,
    ⟨5,6,2⟩,⟨6,2,4⟩,⟨2,4,7⟩,⟨4,7,8⟩,⟨7,8,9⟩,⟨8,9,10⟩,
    ⟨9,10,11⟩,⟨10,11,12⟩,⟨11,12,2⟩,⟨12,2,4⟩,⟨8,9,13⟩,⟨9,13,14⟩,
    ⟨13,14,15⟩,⟨14,15,16⟩,⟨15,16,1⟩,⟨16,1,2⟩,⟨1,2,17⟩,⟨2,17,18⟩,
    ⟨17,18,19⟩,⟨18,19,20⟩,⟨19,20,21⟩,⟨20,21,2⟩,⟨21,2,4⟩,⟨1,2,22⟩,
    ⟨2,22,23⟩,⟨22,23,10⟩,⟨23,10,24⟩,⟨10,24,25⟩,⟨24,25,19⟩,⟨25,19,6⟩,
    ⟨19,6,2⟩,⟨6,2,3⟩,⟨2,4,26⟩,⟨4,26,27⟩,⟨26,27,28⟩,⟨27,28,21⟩,
    ⟨28,21,1⟩,⟨21,1,10⟩,⟨1,10,24⟩,⟨10,24,29⟩,⟨24,29,30⟩,⟨29,30,31⟩,
    ⟨30,31,2⟩,⟨31,2,4⟩,⟨2,4,32⟩,⟨4,32,30⟩,⟨32,30,33⟩,⟨30,33,25⟩,
    ⟨33,25,2⟩,⟨25,2,17⟩,⟨2,17,34⟩,⟨17,34,35⟩,⟨34,35,36⟩,⟨35,36,31⟩,
    ⟨36,31,1⟩,⟨31,1,10⟩,⟨1,10,11⟩,⟨8,9,1⟩,⟨9,1,2⟩,⟨1,2,37⟩,
    ⟨2,37,38⟩,⟨37,38,39⟩,⟨38,39,30⟩,⟨39,30,31⟩,⟨31,2,3⟩,⟨3,2,17⟩,
    ⟨34,35,23⟩,⟨35,23,2⟩,⟨23,2,40⟩,⟨2,40,41⟩,⟨40,41,14⟩,⟨41,14,6⟩,
    ⟨14,6,2⟩,⟨8,9,2⟩,⟨9,2,40⟩,⟨40,41,42⟩,⟨41,42,22⟩,⟨42,22,36⟩,
    ⟨22,36,31⟩,⟨36,31,2⟩,⟨27,28,43⟩,⟨28,43,29⟩,⟨43,29,30⟩,⟨29,30,33⟩,
    ⟨30,33,41⟩,⟨33,41,14⟩,⟨2,4,44⟩,⟨4,44,45⟩,⟨44,45,27⟩,⟨45,27,46⟩,
    ⟨27,46,1⟩,⟨46,1,2⟩,⟨1,2,40⟩,⟨25,2,4⟩,⟨4,44,22⟩,⟨44,22,36⟩,
    ⟨22,36,35⟩,⟨36,35,23⟩,⟨35,23,10⟩,⟨23,10,11⟩,⟨1,2,4⟩,⟨36,35,36⟩,
    ⟨35,36,47⟩,⟨36,47,32⟩,⟨47,32,30⟩,⟨39,30,35⟩,⟨30,35,23⟩,⟨7,8,48⟩,
    ⟨8,48,47⟩,⟨48,47,32⟩,⟨47,32,49⟩,⟨32,49,2⟩,⟨49,2,37⟩,⟨2,37,50⟩,
    ⟨37,50,23⟩,⟨50,23,2⟩,⟨23,2,3⟩,⟨33,41,29⟩,⟨41,29,30⟩,⟨33,41,51⟩,
    ⟨41,51,8⟩,⟨51,8,9⟩,⟨40,41,29⟩,⟨15,16,13⟩,⟨16,13,51⟩,⟨13,51,8⟩,
    ⟨2,40,25⟩,⟨40,25,2⟩,⟨44,45,52⟩,⟨45,52,48⟩,⟨52,48,33⟩,⟨48,33,25⟩,
    ⟨35,23,13⟩,⟨23,13,14⟩,⟨6,2,22⟩,⟨22,23,13⟩,⟨49,2,53⟩,⟨2,53,16⟩,
    ⟨53,16,13⟩,⟨16,13,42⟩,⟨13,42,22⟩,⟨25,2,22⟩,⟨4,44,3⟩,⟨44,3,19⟩,
    ⟨3,19,6⟩,⟨2,22,36⟩,⟨22,36,47⟩,⟨48,47,5⟩,⟨47,5,6⟩,⟨5,6,1⟩,
    ⟨6,1,10⟩,⟨12,2,3⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem closure : machine.Closure triples := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem valid : ∀ t ∈ triples, machine.test8 t := by decide +kernel

set_option maxRecDepth 8192 in
theorem start : machine.Start8 := by
  unfold Machine.Start8 Machine.pred
  decide +kernel

theorem correct {a : ℕ → ℤ} (h : Run T U a) (n : ℕ) :
    Occurs a n ↔ machine.word n = true :=
  machine.certify8 triples closure valid start h n

theorem automatic {a : ℕ → ℤ} (h : Run T U a) :
    Automatic 2 (fun n => Occurs a n) := by
  have eq : (fun n : ℕ => Occurs a n) = (fun n : ℕ => machine.word n = true) :=
    funext fun n => propext (correct h n)
  rw [eq]
  exact machine.automatic

def witness (i : Q) : ℕ := ([0,1,2,3,5,6,7,10,11,12,13,14,15,21,22,23,24,27,
    28,29,30,31,43,44,46,47,54,55,56,61,62,63,86,88,92,93,
    94,111,112,113,124,125,176,185,222,223,225,353,444,447,450,706,900,1801] : List ℕ)[i.val]?.getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem reachable : ∀ i, machine.atNum (witness i) = i := by decide +kernel

set_option maxRecDepth 8192 in
theorem reset : ∀ i, machine.suffix 10 602 i = 2 := by decide +kernel

end Greedy.Binary.TU
