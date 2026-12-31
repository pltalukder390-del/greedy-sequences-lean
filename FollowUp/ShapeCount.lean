module

public import FollowUp.ShapeReduce

/-!
# Exact cardinality and universal bounds
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

namespace Shape
variable (p : Shape)

theorem legal_case : legal (min p.d 3) (min p.A 2)
    (yes p.gateP) (yes p.gateM) (yes p.gateQ) (yes p.gateN) (yes p.shared) = true := by
  have a := p.first
  have b := p.tight
  have c := p.dpos
  have g := p.vpos
  have k := p.dsmall
  have h := p.low
  have l := p.lo
  have t := p.carry
  have j := p.double_carry
  have r : 0 ≤ p.E := by unfold E; split <;> omega
  simp only [legal,decide_eq_true_eq,yes_true,yes_false]
  refine ⟨by omega,?_,?_,?_,?_⟩
  · unfold gateP gateM
    omega
  · intro q
    change p.R<p.d at q
    have f := t q
    have := p.vsmall
    refine ⟨by omega,by unfold gateM; omega,?_⟩
    intro w
    have := j q w
    omega
  · intro n
    have q : p.R<p.d := by unfold gateN at n; omega
    have := t q
    exact ⟨q,p.last_left n,by unfold gateN at n; omega⟩
  · intro z
    obtain ⟨w,u,_⟩ := p.gates z
    exact ⟨by rw [z.1]; decide,w,u⟩

theorem card : p.roster.card = p.number ∧ 3≤p.number ∧ p.number≤9 := by
  have := p.first
  have := p.tight
  let d : Fin 4 := ⟨(min p.d 3).toNat,by omega⟩
  let a : Fin 3 := ⟨(min p.A 2).toNat,by omega⟩
  have u : (d.val:ℤ)=min p.d 3 := Int.toNat_of_nonneg (by omega)
  have v : (a.val:ℤ)=min p.A 2 := Int.toNat_of_nonneg (by omega)
  have h := table_checked d a (yes p.gateP) (yes p.gateM) (yes p.gateQ) (yes p.gateN) (yes p.shared)
  rw [u,v] at h
  simp only [valid,p.legal_case,Bool.not_true,Bool.false_or,decide_eq_true_eq] at h
  rw [p.reduce,p.number_eq]
  exact h

end Shape

def size (u v d : ℕ) : ℕ :=
  let s := (u:ℤ)+v
  let a := leftWidth s v d
  let r := residue s v d
  count d a (decide (s≤r+v)) (decide (r+v<s+d+(if r<(d:ℤ) then 1 else 0)))
      (decide (r<(d:ℤ))) (decide (r+v≤d)) (decide (a=0 ∧ r-a+v-s=0))

theorem size_eq {u v d : ℕ} {a : ℕ → ℤ} (h : Law u v d a) (hd : d<u+v) :
    (fromLaw h hd).number=size u v d := by
  unfold Shape.number size
  congr 1
  all_goals apply yes_decide.mpr; rfl

end Greedy.Lag.Below
