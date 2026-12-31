module

public import FollowUp.WideMiddle

/-!
# Uniform discrepancy from periodic pieces of fixed relative size
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

namespace Patches
variable {f w : ℕ → Bool} {H : ℕ}

/-- E measures the unsigned discrepancy in a half-open interval.
Only subadditivity, bounded cost per site and bounded cost on intact
periodic pieces are needed. -/
structure Cost (f w : ℕ → Bool) (E : ℕ → ℕ → ℕ) (B M : ℕ) : Prop where
  add : ∀ a x y, E a (x+y)≤E a x + E (a+x) y
  coarse : ∀ a n, E a n≤B*n
  piece : ∀ a n t, (∀ i<n, f (a+i)=w (t+i)) → E a n≤M

def Uniform (E : ℕ → ℕ → ℕ) :=
  ∀ K : ℕ, ∃ N, ∀ a n : ℕ, N≤n → K*E a n≤n

def Bound (E : ℕ → ℕ → ℕ) (A c : ℕ) :=
  ∃ L, ∀ a n : ℕ, L≤n → A*E a n≤c*n

variable {E : ℕ → ℕ → ℕ} {B M A c : ℕ}

theorem improve (v : Patches f w H) (p : 0<H) (e : Cost f w E B M)
    (l : 8*H≤c) (g : Bound E A (c+1)) : Bound E A c := by
  obtain ⟨L,r⟩ := g
  obtain ⟨N,t⟩ := v.middle p (L+A*M)
  refine ⟨N,fun a n b => ?_⟩
  obtain ⟨x,y,z,i,s,lx,ly,lz,cover,h⟩ := t a n b
  have good := Nat.mul_le_mul_left A (e.piece _ _ _ h)
  have triangle : E a n≤E a x + E (a+x) y + E (a+x+y) z := by
    rw [s]
    exact (e.add _ _ _).trans (by rw [add_assoc a x y]; gcongr; exact e.add _ _ _)
  have main := Nat.mul_le_mul_left A triangle
  rw [mul_add,mul_add] at main
  have left := r a x (by omega)
  have right := r (a+x+y) z (by omega)
  have gain := cover.trans (Nat.mul_le_mul_right _ l)
  rw [Nat.succ_mul] at left right
  have rhs : c*n=c*x+c*y+c*z := by rw [s,mul_add,mul_add]
  omega

/-- A least integer bound at high resolution cannot exceed the inverse
proportion of a good piece. This gives uniform convergence without a
probabilistic argument. -/
theorem uniform (v : Patches f w H) (p : 0<H) (e : Cost f w E B M) :
    Uniform E := by
  classical
  intro K
  let A := 8*H*K
  have has : ∃ c, Bound E A c := by
    refine ⟨A*B,0,fun a n _ => ?_⟩
    rw [mul_assoc A B n]
    exact Nat.mul_le_mul_left A (e.coarse a n)
  have h := Nat.find_spec has
  have l : Nat.find has≤8*H := by
    by_contra! t
    have b := v.improve (c:=Nat.find has-1) p e (by omega)
      (by rw [Nat.sub_add_cancel (by omega : 1≤Nat.find has)]; exact h)
    have := Nat.find_min' has b
    omega
  obtain ⟨N,r⟩ := h
  refine ⟨N,fun a n m => ?_⟩
  have g := (r a n m).trans (Nat.mul_le_mul_right n l)
  unfold A at g
  rw [mul_assoc (8*H)] at g
  exact Nat.le_of_mul_le_mul_left g (by omega)

end Patches

end Greedy.DyadicPair
