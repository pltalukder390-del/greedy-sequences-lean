module

public import FollowUp.CoincidenceThree
public import FollowUp.CoincidenceBackward
public import FollowUp.CoincidenceSeven

/-!
# Classification when both rules must contribute
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Coincidence
open Finset Several Mirror

/-- Both given rules are necessary to reproduce the specified single rule. -/
def Genuine (F G : Form) (h : ℕ) (hh : 0 < h) :=
  ∃ a, Several.Run F G a ∧ (Target h hh).Run a ∧ ¬F.Run a ∧ ¬G.Run a

variable {F : Form} {c : ℤ} {hc : 0 < c} {h : ℕ} {hh : 0 < h}

theorem sum_if_three (p : Positive F) {G : Form}
    (r : Several.Run F G three) (out : ∃ i, F.value three i = 3) : F.Run three := by
  obtain ⟨i,m⟩ := out
  by_cases e : i = 0
  · exact three_sum p (by rwa [e] at m)
  have step := Mixed.separated p r.inc (show 0 < i by omega)
  have two : 2 ≤ three (0+F.d) := by
    have := p.wide
    unfold three
    omega
  have hi : three (0+F.d) < F.value three 0 := p.above r.pos 0 (r.pos _)
  omega

theorem not_three_front (p : Positive F) : ¬Genuine F (front c hc) 1 (by decide) := by
  rintro ⟨a,r,s,nf,ng⟩
  rw [s.unique three_back] at r nf ng
  by_cases one : c = 1
  · subst c; exact ng three_front
  rcases missing p r (z := 3) 1 (by decide) (by decide) with out|⟨j,e⟩
  · exact nf (sum_if_three p r out)
  have := front_min r j
  omega

theorem not_three_back (p : Positive F) : ¬Genuine F (back c hc) 1 (by decide) := by
  rintro ⟨a,r,s,nf,ng⟩
  rw [s.unique three_back] at r nf ng
  by_cases one : c = 1
  · subst c; exact ng three_back
  apply nf
  apply sum_if_three p r
  have h := early_skip p r 1 (by rw [show three 1 = 2 by decide]; omega) (by decide)
  exact h

theorem no_positive_seven (p : Positive F) (part : Partners F) : ¬F.Run seven := by
  intro s
  have absent : ¬Occurs seven 6 := by rw [seven_spec,kept]; decide
  obtain ⟨i,v⟩ := (p.holes s (by decide : (0 : ℤ) < 6)).mp absent
  obtain ⟨k,lo,cs⟩ := seven_cases i
  rcases pair_output part seven i with ⟨_,e⟩|⟨_,e⟩ <;> omega

theorem no_front_seven : ¬(front 4 (by decide)).Run seven := by
  intro s
  have hi : seven (2+1) ≤ 4 := by
    apply s.least 2 4 (by decide)
    refine ⟨?_,by decide,?_⟩
    · intro j lt
      rw [front_value]
      have w := seven_inc (show j < j+1 by omega)
      have pos := s.pos j
      omega
    intro j hj
    have l := seven_inc (show j < 3 from hj)
    have e : (front 4 (by decide)).trial seven 2 4 = 8 := by decide
    have : seven 3 = 5 := by decide
    omega
  exact (by decide : ¬seven (2+1) ≤ 4) hi

theorem genuine_front (p : Positive F) :
    Genuine F (front c hc) h hh ↔ h = 2 ∧ c = 4 ∧ Partners F := by
  constructor
  · intro g
    by_cases one : h = 1
    · subst h; exact False.elim (not_three_front p g)
    obtain ⟨a,r,s,_⟩ := g
    exact rigidity p s (by omega) r
  rintro ⟨rfl,rfl,part⟩
  exact ⟨seven,seven_pair p part,seven_back,no_positive_seven p part,no_front_seven⟩

theorem not_genuine_back (p : Positive F) : ¬Genuine F (back c hc) h hh := by
  intro g
  by_cases one : h = 1
  · subst h; exact not_three_back p g
  obtain ⟨a,r,s,_,n⟩ := g
  have eq := same_backward p s (by omega) r
  subst c
  exact n s

end Greedy.Coincidence
