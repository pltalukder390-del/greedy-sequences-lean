module

public import FollowUp.EdgeCheck
public import FollowUp.EdgeBinary

/-!
# Short separating tests for the twelve remaining lags in base two
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Edge
open Finset

namespace Binary

def Sample.differ (c : Sample) (x y : ℕ) := (List.range 3).any fun k =>
  (List.range (2^k)).any fun j => decide (2^k*x+j≤c.val c.last ∧ 2^k*y+j≤c.val c.last ∧
    c.kept (2^k*x+j) ≠ c.kept (2^k*y+j))

def Sample.valid (c : Sample) (d : ℕ) := c.correct d &&
  decide (c.seeds.card=6 ∧ ∀ x ∈ c.seeds, ∀ y ∈ c.seeds, x<y → c.differ x y=true)

variable {a : ℕ → ℤ} {d x y : ℕ} {σ : Type} {F : ℤ → σ} {c : Sample}

theorem apart (h : Law 1 1 d a) (q : Observes 2 a F) (ok : c.correct d=true)
    (t : c.differ x y=true) : F x≠F y := by
  simp only [Sample.differ,List.any_eq_true,List.mem_range,decide_eq_true_eq] at t
  obtain ⟨k,_,j,r,l,u,z⟩ := t
  intro e
  have w := q.test (by omega) (by omega) e k j (by omega) (by exact_mod_cast r)
  have eq : (c.kept (2^k*x+j)=true ↔ c.kept (2^k*y+j)=true) := by
    rw [kept_iff h ok l,kept_iff h ok u]
    unfold Hole at w
    push_cast
    exact not_iff_not.mp w
  exact z (by grind)

theorem enough [Fintype σ] (h : Law 1 1 d a) (q : Observes 2 a F) (v : c.valid d=true) :
    6≤Fintype.card σ := by
  simp only [Sample.valid,Bool.and_eq_true,decide_eq_true_eq] at v
  let f := fun x : c.seeds => F x.val
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    rcases lt_trichotomy x.val y.val with l|l|l
    · exact (apart h q v.1 (v.2.2 _ x.property _ y.property l) e).elim
    · exact l
    exact (apart h q v.1 (v.2.2 _ y.property _ x.property l) e.symm).elim
  rw [←v.2.1,←Fintype.card_coe]
  exact Fintype.card_le_of_injective f inj

def sample : ℕ → Sample
  | 2 => ⟨10,[1,2,3,5,6,8,10,11,12,14,15],{0,1,2,3,4,7}⟩
  | 3 => ⟨14,[1,2,3,4,6,7,9,11,12,14,15,16,18,20,21],{0,1,2,4,8,10}⟩
  | 4 => ⟨16,[1,2,3,4,5,7,8,10,12,13,15,16,18,19,21,22,24],{0,1,3,4,6,11}⟩
  | 5 => ⟨24,[1,2,3,4,5,6,8,9,11,13,14,16,17,19,21,22,23,25,27,28,29,31,32,33,35],{0,1,3,5,7,8}⟩
  | 6 => ⟨15,[1,2,3,4,5,6,7,9,10,12,14,15,17,18,20,22],{0,1,2,4,5,11}⟩
  | 7 => ⟨13,[1,2,3,4,5,6,7,8,10,11,13,15,16,18],{0,1,2,4,6,9}⟩
  | 8 => ⟨15,[1,2,3,4,5,6,7,8,9,11,12,14,16,17,19,20],{0,1,2,5,6,10}⟩
  | 9 => ⟨20,[1,2,3,4,5,6,7,8,9,10,12,13,15,17,18,20,21,23,25,26,28],{0,1,2,5,7,14}⟩
  | 10 => ⟨18,[1,2,3,4,5,6,7,8,9,10,11,13,14,16,18,19,21,22,24],{0,1,3,6,7,12}⟩
  | 11 => ⟨23,[1,2,3,4,5,6,7,8,9,10,11,12,14,15,17,19,20,22,23,25,27,28,30,32],{0,1,3,6,8,16}⟩
  | 12 => ⟨21,[1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,18,20,21,23,24,26,28],{0,1,3,7,8,14}⟩
  | 13 => ⟨23,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,19,21,22,24,25,27,29,30],{0,1,3,7,9,15}⟩
  | _ => ⟨0,[],∅⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem certified : ∀ d : Fin 14, 2≤d.val → (sample d.val).valid d.val=true := by decide +kernel

theorem binary [Fintype σ] (h : Law 1 1 d a) (hd : 2≤d) (q : Observes 2 a F) :
    6≤Fintype.card σ := by
  rcases lt_or_ge d 14 with low|high
  · exact enough h q (certified ⟨d,low⟩ hd)
  exact large h high q

end Binary

end Greedy.Lag.Edge
