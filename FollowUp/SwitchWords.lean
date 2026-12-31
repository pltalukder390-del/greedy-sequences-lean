module

public import FollowUp.SwitchCheck

/-!
# Four gap words with checked transitions
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch
open Finset Several Mixed

def start : Node := ⟨1,1,[],[0,1,2]⟩
def stable : Node := ⟨1,4,[3,8,3],[0,4,5]⟩

def initWord : List ℕ := [1,1,1,4,1,4,1,4,1,4]
def idleWord : List ℕ := [1,4]
def evenWord : List ℕ := [1,5,1,2,1,4,1,4,1,4]
def oddWord : List ℕ := [2,3,1,1,2,1,3,1,4,2,5,1,2,1,2,1,4,1,4,1,4]

set_option maxHeartbeats 2000000 in
theorem init_check : Checks start 0 initWord stable := by decide +kernel

theorem idle_check : Checks stable 0 idleWord stable := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem even_check : Checks stable 5 evenWord stable := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem odd_check : Checks stable 1 oddWord stable := by decide +kernel

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i : ℕ}

theorem at_start (r : Run (P L h) Q a) : At a 2 start := by
  obtain ⟨u,v,w⟩ := initial r
  refine ⟨by decide,?_,?_,?_,?_,?_⟩
  · change (1:ℤ)=a 1-a 0
    omega
  · change (1:ℤ)=a 2-a 1
    omega
  · intro t
    simp only [start,List.not_mem_nil,false_iff]
    rintro ⟨_,j,l,_⟩
    omega
  · intro t
    simp only [start,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨by decide,by decide,2,le_rfl,by omega⟩
      · exact ⟨by decide,by decide,1,by decide,by omega⟩
      exact ⟨by decide,by decide,0,by decide,by omega⟩
    rintro ⟨_,_,j,l,e⟩
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega
  intro k hk
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · change a 1-a 0≤5
    omega
  change a 2-a 1≤5
  omega

theorem at_25 (r : Run (P L h) Q a) :
    At a 12 stable ∧ a 12=25 := by
  have q : Mask L a 2 initWord.sum 0 := by
    change Mask L a 2 22 0
    intro t ht lt
    have := (initial r).2.2
    refine ⟨?_,by omega⟩
    rintro ⟨j,e⟩
    unfold mark at e
    have := b_low r j
    omega
  obtain ⟨p,e,_⟩ := init_check.sound r (at_start r) q
  change a 12=a 2+22 at e
  have := (initial r).2.2
  exact ⟨p,by omega⟩

end Greedy.Switch
