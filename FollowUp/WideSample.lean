module

public import FollowUp.WideDistance

/-!
# Matching phases on progressions of step prime to thirteen
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

/-- A dilation with residue b reads b,b+d,b+2d,... . -/
def sample (f : ℕ → Bool) (b d : ℕ) := fun i => f (b+d*i)

def Scaled (f : ℕ → Bool) (H : ℕ) :=
  ∀ n k, ∃ j<H, ∃ t, ∀ i<2^k, f (2^k*(H*n+j)+i)=pattern (2^k*t+i)

open Binary in
theorem Binary.scaled : Scaled Binary.bits 65536 := by
  intro n k
  obtain ⟨j,r,t,e⟩ := pathsChecked.enter reduced valid (n:=n) 16
      (pathsChecked.paths _ (reduced.morphism valid n).1).1
  refine ⟨j,r,t,fun i l => ?_⟩
  rw [Binary.bits,show 65536=2^16 by decide,Function.comp_apply,
    Binary.pathsChecked.repeat_block Binary.reduced Binary.valid e k l]
  exact (Binary.pathsChecked.cycle _).1

namespace Scaled
variable {d H : ℕ} {f : ℕ → Bool}

theorem inverse : ∀ a : Fin 13, a.val≠0 →
    ∀ r : Fin 13, ∃ t : Fin 13, (a.val*t.val)%13=r.val := by decide +kernel

theorem solve (h : d%13≠0) (U T : ℕ) (e : U%2=0) (v : T%2=0) :
    ∃ j, (U+d*j)%26=T%26 := by
  let r := (T/2+13-U/2%13)%13
  obtain ⟨t,b⟩ := inverse ⟨d%13,by omega⟩ h ⟨r,by unfold r; omega⟩
  change (d%13*t.val)%13=r at b
  rw [Nat.mod_mul_mod] at b
  refine ⟨t.val*2,?_⟩
  rw [←mul_assoc]
  unfold r at b
  omega

theorem adjust (h : d%13≠0) {b U T l : ℕ} (e : U%2=0) (v : T%2=0)
    (g : U≤b+d*l) : ∃ t, ∀ i, pattern (T+(b+d*(l+i)-U))=sample pattern b d (t+i) := by
  obtain ⟨j,r⟩ := solve h U T e v
  refine ⟨l+j,fun i => ?_⟩
  unfold sample pattern
  rw [mul_add d l i,mul_add d (l+j) i,mul_add d l j]
  congr 1
  omega

end Scaled

end Greedy.DyadicPair
