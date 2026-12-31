module

public import FollowUp.WideTransfer

/-!
# Densities on progressions whose step is not divisible by thirteen
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

open Local

def mass (b d : ℕ) := if d%2=1 then 11 else if b%2=0 then 12 else 10

theorem sampled_cycle (b d : ℕ) : cyclic (sample pattern b d) 26 := by
  intro i
  unfold sample pattern
  rw [mul_add d i 26]
  congr 1
  omega

theorem residue_mass : ∀ d b : Fin 26, d.val%13≠0 →
    total (sample pattern b.val d.val) 0 26=mass b.val d.val := by decide +kernel

theorem frequency_numerator {d : ℕ} (h : d%13≠0) (b : ℕ) :
    total (sample pattern b d) 0 26=mass b d := by
  have eq : sample pattern b d=sample pattern (b%26) (d%26) := by
    funext i
    unfold sample pattern
    rw [Nat.add_mod b (d*i),Nat.add_mod (b%26) (d%26*i),Nat.mod_mod,Nat.mod_mul_mod]
  have same : mass b d=mass (b%26) (d%26) := by
    unfold mass
    rw [show b%26%2=b%2 by omega,show d%26%2=d%2 by omega]
  rw [eq,same]
  exact residue_mass ⟨d%26,by omega⟩ ⟨b%26,by omega⟩ (show d%26%13≠0 by omega)

/-- For all steps avoiding a factor 13, even arbitrary local tests
along the progression have uniform frequencies. -/
theorem sampled_frequencies {d : ℕ} (h : d%13≠0) (b : ℕ) :
    SameFrequencies (sample Binary.bits b d) (sample pattern b d) 26 :=
  Local.frequencies (Binary.scaled.transfer (by decide) h b) (by decide)
    (by decide) (sampled_cycle b d)

theorem sampled_density {d : ℕ} (h : d%13≠0) (b : ℕ) :
    Patches.Uniform (error (sample Binary.bits b d) (mass b d) 26) := by
  rw [←frequency_numerator h b]
  exact single (sampled_frequencies h b)

end Greedy.DyadicPair
