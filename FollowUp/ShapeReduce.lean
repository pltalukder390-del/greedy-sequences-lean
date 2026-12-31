module

public import FollowUp.ShapeTable

/-!
# Truncating the two integer parameters without changing the set of records
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

theorem yes_decide {U V : Prop} [Decidable V] : yes U=decide V ↔ (U ↔ V) := by
  have h : yes V=decide V := by simp [yes]
  rw [←h,yes_eq]

namespace Shape
variable (p : Shape)

noncomputable def compressed : ℤ → Code :=
  entry (min p.d 3) (min p.A 2) (yes p.gateP) (yes p.gateM) (yes p.gateQ) (yes p.gateN)

theorem entries :
    pulse p 0=p.compressed 0 ∧ pulse p 1=p.compressed 1 ∧
    pulse p p.A=p.compressed (min p.A 2) ∧
    pulse p p.alt=p.compressed (if min p.A 2=1 then min p.d 3-1 else 1) ∧
    pulse p p.d=p.compressed (min p.d 3) ∧
    pulse p p.span=p.compressed (min p.d 3+if yes p.gateQ then 1 else 0) := by
  have := p.first
  have := p.tight
  have := p.dpos
  have h : p.gateQ → 0<p.A := p.carry
  have e : p.E=if yes p.gateQ then 1 else 0 := by simp [E,gateQ]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [pulse,compressed,entry,alt,span,e,Code.mk.injEq,yes_decide,yes_true,true_and]
    grind

theorem reduce : p.roster=table (min p.d 3) (min p.A 2)
    (yes p.gateP) (yes p.gateM) (yes p.gateQ) (yes p.gateN) (yes p.shared) := by
  have a : (2≤p.A) = (2≤min p.A 2) := by apply propext; omega
  have b : (1≤p.A) = (1≤min p.A 2) := by apply propext; omega
  obtain ⟨e₀,e₁,e₂,e₃,e₄,e₅⟩ := p.entries
  unfold roster
  simp only [a,b,e₀,e₁,e₂,e₃,e₄,e₅]
  rfl

noncomputable def number := count p.d p.A
    (yes p.gateP) (yes p.gateM) (yes p.gateQ) (yes p.gateN) (yes p.shared)

theorem number_eq : p.number=count (min p.d 3) (min p.A 2)
    (yes p.gateP) (yes p.gateM) (yes p.gateQ) (yes p.gateN) (yes p.shared) := by
  have a : (p.A=0) ↔ min p.A 2=0 := by omega
  have b : (p.A=1) ↔ min p.A 2=1 := by omega
  have c : (p.d=1) ↔ min p.d 3=1 := by omega
  have d : (p.d=2) ↔ min p.d 3=2 := by omega
  simp only [number,count,← a,← b,← c,← d]

end Shape

end Greedy.Lag.Below
