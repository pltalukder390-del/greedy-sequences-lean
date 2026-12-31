module

public import FollowUp.FactorUpper
public import FollowUp.Spacing

/-!
# Finite data for two shrinking integer maps

A small centre is identified by its exact position. For a larger centre
we retain the membership bits in a symmetric neighbourhood. Equality
of these data never requires a translation past the left endpoint.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.LocalFactors

variable {a : ℕ → ℤ} {x y R n : ℕ}

def Match (a : ℕ → ℤ) (D x y : ℕ) : Prop :=
  x=y ∨ (D < x ∧ D < y ∧ Agree a D x y)

theorem Match.agree (u : Match a R x y) : Agree a R x y := by
  rcases u with rfl|⟨_,_,eq⟩
  · exact fun _ _ => Iff.rfl
  exact eq

theorem Match.word (u : Match a R x y) (le : n ≤ R) :
    Factors.word (fun t => Occurs a t) n x = Factors.word (fun t => Occurs a t) n y := by
  apply Set.ext
  intro i
  change Occurs a ↑(x+1+i.val) ↔ Occurs a ↑(y+1+i.val)
  have m := u.agree (1+i.val) (by rw [abs_of_nonneg (by positivity)]; omega)
  push_cast
  rwa [add_assoc,add_assoc (y:ℤ)]

abbrev Code (D : ℕ) := Fin (D+1) ⊕ Set (Fin (2*D+1))

def code (a : ℕ → ℤ) (D x : ℕ) : Code D :=
  if h : x ≤ D then Sum.inl ⟨x,by omega⟩
  else Sum.inr {i | Occurs a ((x:ℤ)+(i.val-D))}

theorem match_of_code (u : code a R x = code a R y) : Match a R x y := by
  unfold code at u
  split at u <;> split at u
  · exact .inl (congrArg Fin.val (Sum.inl.inj u))
  · contradiction
  · contradiction
  refine .inr ⟨by omega,by omega,?_⟩
  intro z hz
  have h := abs_le.mp hz
  have eq := Set.ext_iff.mp (Sum.inr.inj u) ⟨(z+R).toNat,by omega⟩
  change Occurs a ((x:ℤ)+(↑(z+R).toNat-R)) ↔ Occurs a ((y:ℤ)+(↑(z+R).toNat-R)) at eq
  rwa [show (↑(z+R).toNat:ℤ)-R=z by omega] at eq

def capacity (R : ℕ) := R+2+2^(2*R+3)

theorem card_code (R : ℕ) : Fintype.card (Code (R+1)) = capacity R := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_set,Fintype.card_fin]
  rw [show 2*(R+1)+1=2*R+3 by omega]
  rfl

structure Shrinks (a : ℕ → ℤ) (s t m R : ℕ) : Prop where
  large : 2 ≤ m
  left : m ≤ s
  right : m ≤ t
  expand : ∀ N x y : ℕ, x%s=y%s → x%t=y%t →
    Match a (R+N) (x/s) (y/s) → Match a (R+N) (x/t) (y/t) → Match a (R+m*N) x y

end Greedy.LocalFactors
