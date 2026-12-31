module

public import FollowUp.LagReduction

/-!
# Shrinking the intervals between digit cut points
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

/-- When one gap is at least two sites wide, only its endpoints and the
presence of interior digits matter. -/
def cut (a b : ℕ) := min (min a b) 2 + min (a-b) 2

structure Fits (a b c d : ℕ) : Prop where
  x : min a 2 = min c 2
  y : min b 2 = min d 2
  xy : min (a-b) 2 = min (c-d) 2
  yx : min (b-a) 2 = min (d-c) 2

structure Matches (a b c d j r : ℕ) : Prop where
  zero : j=0 ↔ r=0
  last : j=a+b ↔ r=c+d
  left : j<a ↔ r<c
  leftEq : j=a ↔ r=c
  right : j<b ↔ r<d
  rightEq : j=b ↔ r=d

variable {a b c d j r : ℕ}

theorem shrink (a b : ℕ) : Fits a b (cut a b) (cut b a) := by
  constructor <;> unfold cut <;> omega

theorem cut_le (a b : ℕ) : cut a b ≤ 4 ∧ cut a b + cut b a ≤ 6 := by
  unfold cut
  omega

theorem Fits.symm (p : Fits a b c d) : Fits c d a b :=
  ⟨p.x.symm,p.y.symm,p.xy.symm,p.yx.symm⟩

theorem Matches.symm (h : Matches a b c d j r) : Matches c d a b r j :=
  ⟨h.zero.symm,h.last.symm,h.left.symm,h.leftEq.symm,h.right.symm,h.rightEq.symm⟩

theorem Fits.zero (p : Fits a b c d) : Matches a b c d 0 0 := by
  obtain ⟨x,y,_,_⟩ := p
  constructor <;> omega

theorem Fits.last (p : Fits a b c d) : Matches a b c d (a+b) (c+d) := by
  obtain ⟨x,y,_,_⟩ := p
  constructor <;> omega

theorem Fits.forward (p : Fits a b c d) (u : j<a+b+1) :
    ∃ r<c+d+1, Matches a b c d j r := by
  by_cases z : j=0
  · exact ⟨0,by omega,z.symm ▸ p.zero⟩
  by_cases e : j=a+b
  · exact ⟨c+d,by omega,e.symm ▸ p.last⟩
  obtain ⟨x,y,l,g⟩ := p
  by_cases f : j=a
  · refine ⟨c,by omega,?_⟩
    constructor <;> omega
  by_cases h : j=b
  · refine ⟨d,by omega,?_⟩
    constructor <;> omega
  rcases lt_or_gt_of_ne f with v|v <;> rcases lt_or_gt_of_ne h with w|w
  · refine ⟨1,by omega,?_⟩
    constructor <;> omega
  · refine ⟨d+1,by omega,?_⟩
    constructor <;> omega
  · refine ⟨c+1,by omega,?_⟩
    constructor <;> omega
  · refine ⟨max c d+1,by omega,?_⟩
    constructor <;> omega

theorem Fits.similar (p : Fits a b c d) {T U : Delta}
    (h : ∀ j<a+b+1, ∀ r<c+d+1, Matches a b c d j r → ∀ f s, T f s j=U f s r) :
    Similar (a+b+1) (c+d+1) T U := by
  constructor
  · intro j u
    obtain ⟨r,l,e⟩ := p.forward u
    exact ⟨r,l,h _ u _ l e⟩
  · intro r l
    obtain ⟨j,u,e⟩ := p.symm.forward l
    exact ⟨j,u,h _ u _ l e.symm⟩
  · exact h _ (by omega) _ (by omega) p.zero
  · simpa using h (a+b) (by omega) (c+d) (by omega) p.last

end Greedy.Lag
