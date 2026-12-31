module

public import FollowUp.NineResidue

/-!
# A lower bound for all recognizers and a matching finite-state construction
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

namespace Residues
variable {a : ℕ → ℤ} {w m : ℕ} {z : ℕ → ℕ} {o : ℕ → Bool}

/-- A family of integers with pairwise different residues forces a family of
different reachable states, even for machines that distinguish leading zeros. -/
theorem lower (h : Residues a w z o) (values : Fin m → ℕ)
    (sep : Function.Injective (z ∘ values)) (σ : Type) [Fintype σ]
    (D : DFA (Fin 3) σ) (t : Lag.Reads D a) : m ≤ Fintype.card σ := by
  have words (i : Fin m) : ∃ u : List (Fin 3), readDigits u=values i :=
    readDigits_surjective (by decide) _
  choose u hu using words
  have inj : Function.Injective (fun i => D.eval (u i)) := by
    intro i j e
    have r := h.same t (u:=u i) (v:=u j) e
    rw [hu,hu] at r
    exact sep r
  simpa using Fintype.card_le_of_injective _ inj

/-- It suffices to check a quotient of the state table, its surjectivity,
and a sorted list of residues satisfying the three-child recurrence. -/
theorem optimal (h : Residues a w z o) (K : ℕ → Fin m)
    (cover : Function.Surjective K)
    (out : ∀ i j, K i=K j → o i=o j)
    (next : ∀ i j, K i=K j → ∀ r : Fin 3, K (3*i+r.val)=K (3*j+r.val))
    (apart : ∀ i j, z i=z j → K i=K j) : Lag.Minimal a 3 m := by
  constructor
  · obtain ⟨rep,D,hr,he,ha⟩ := machine_of_key K (fun n => Occurs a n) next
    refine ⟨Fin m,inferInstance,D,Fintype.card_fin _,fun ds => ?_⟩
    rw [DFA.mem_accepts,he,ha,←h.take,←h.take,out _ _ (hr _)]
  choose r er using cover
  apply h.lower r
  intro i j e
  have f := apart (r i) (r j) e
  rwa [er,er] at f

end Residues

/-- The quotient machine is numbered in increasing order of residue. -/
structure Small where
  size : ℕ
  out : ℕ → Bool
  step : ℕ → ℕ → ℕ
  rep : ℕ → ℕ
  number : ℕ → ℕ

namespace Small
variable (S : Small) (C : Packed) (i : ℕ)

def morph := C.project i<S.size ∧ S.out (C.project i)=(C.machine.cell i).take ∧
  S.step (C.project i) 0=C.project (C.machine.step i 0) ∧
  S.step (C.project i) 1=C.project (C.machine.step i 1) ∧
  S.step (C.project i) 2=C.project (C.machine.step i 2)
instance : Decidable (S.morph C i) := by unfold morph; infer_instance

def verify := S.rep i<C.size ∧ C.project (S.rep i)=i ∧
  (i+1<S.size → S.number i<S.number (i+1)) ∧
  S.number i=mix (S.out i) (S.number (S.step i 0)) (S.number (S.step i 1))
    (S.number (S.step i 2)) % 2^23
instance : Decidable (S.verify C i) := by unfold verify; infer_instance

def morphTest := decide (S.morph C i)
def verifyTest := decide (S.verify C i)

structure Valid : Prop where
  big : ∀ i<C.size, S.morph C i
  small : ∀ i<S.size, S.verify C i

theorem checked (u : Holds (S.morphTest C) 0 C.size) (v : Holds (S.verifyTest C) 0 S.size) :
    S.Valid C :=
  ⟨fun _ e => of_decide_eq_true (u _ (Nat.zero_le _) e),
   fun _ e => of_decide_eq_true (v _ (Nat.zero_le _) e)⟩

end Small

end Greedy.Ternary
