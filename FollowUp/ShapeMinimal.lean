module

public import FollowUp.ShapeBlock
public import FollowUp.ShapeSeparate

/-!
# Optimality from an exact enumeration of reachable records
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

variable {p : Shape} {a : ℕ → ℤ} {b : ℕ} {S : Finset Code}

def Complete (p : Shape) (a : ℕ → ℤ) (S : Finset Code) : Prop :=
  (∀ n : ℕ, state p a n ∈ S) ∧ (∀ f ∈ S, ∃ n : ℕ, state p a n=f)

theorem Realizes.upper (h : Realizes p a) (l : (b:ℤ)=p.s) (k : Complete p a S) :
    ∃ D : DFA (Fin b) S, Reads D a := by
  let F : ℕ → S := fun n => ⟨state p a n,k.1 n⟩
  have step (i j : ℕ) (eq : F i=F j) (r : Fin b) :
      F (b*i+r.val) = F (b*j+r.val) := by
    apply Subtype.ext
    change state p a (↑(b*i+r.val)) = state p a (↑(b*j+r.val))
    push_cast
    rw [l]
    exact h.child (by omega) (by omega) (congrArg Subtype.val eq)
      (by omega) (by have := r.isLt; omega)
  obtain ⟨rep,D,hr,he,ha⟩ := machine_of_key F (fun n => Occurs a n) step
  refine ⟨D,fun ds => ?_⟩
  rw [DFA.mem_accepts,he,ha,← h.output,← h.output]
  have e : state p a (rep (F (readDigits ds))) = state p a (readDigits ds) :=
    congrArg Subtype.val (hr _)
  rw [e]

theorem Realizes.minimal (h : Realizes p a) (l : (b:ℤ)=p.s) (k : Complete p a S) :
    Minimal a b S.card := by
  obtain ⟨D,hD⟩ := h.upper l k
  refine ⟨⟨S,inferInstance,D,Fintype.card_coe S,hD⟩,?_⟩
  intro σ _ M v
  have cover (s : S) : ∃ ds : List (Fin b), state p a (readDigits ds) = s.val := by
    obtain ⟨n,z⟩ := k.2 _ s.property
    obtain ⟨ds,rfl⟩ := readDigits_surjective (by have := p.base; omega : 2≤b) n
    exact ⟨ds,z⟩
  choose word hw using cover
  let f (s : S) := M.eval (word s)
  have inj : Function.Injective f := by
    intro i j e
    have meet : Meet M (readDigits (word i)) (readDigits (word j)) := ⟨_,_,rfl,rfl,e⟩
    apply Subtype.ext
    rw [← hw i,← hw j]
    exact h.separate (by omega) (by omega) (meet.see l v)
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective f inj

end Greedy.Lag.Below
