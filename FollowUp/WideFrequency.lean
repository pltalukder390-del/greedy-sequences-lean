module

public import FollowUp.WideLocal

/-!
# Uniform frequencies for all finite windows
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

namespace Local
variable {r d H : ℕ} {f w : ℕ → Bool}

def rate (F : Test r) (w : ℕ → Bool) (d : ℕ) := total (read F w) 0 d

theorem periodic_cost (F : Test r) (b : 0<d) (v : cyclic w d) :
    Patches.Cost f w (error (read F f) (rate F w d) d) d (d*(r+d)) := by
  have p : rate F w d≤d := size _ _ _
  refine ⟨triangle _ _ _,crude _ p,fun a n t h => ?_⟩
  by_cases l : n<r
  · exact (crude _ p _ _).trans (Nat.mul_le_mul_left _ (by omega))
  let k := (n-r)/d
  let m := d*k
  have div : m+(n-r)%d=n-r := Nat.div_add_mod _ _
  have rem := Nat.mod_lt (n-r) b
  have e := matching (m:=m) F h (by omega)
  rw [show m=d*k from rfl,rounds (read_periodic F v)] at e
  have zero : error (read F f) (rate F w d) d a m=0 := by
    unfold error rate m
    rw [e,show d*(total (read F w) 0 d*k)=total (read F w) 0 d*(d*k) by ring]
    simp [delta]
  have s := triangle (read F f) (rate F w d) d a m (n-m)
  rw [Nat.add_sub_of_le (by omega : m≤n),zero,zero_add] at s
  exact s.trans ((crude _ p _ _).trans (Nat.mul_le_mul_left _ (by omega)))

/-- A test can be equality with a word, membership in an arbitrary set
of words, or any Boolean function of r consecutive letters. -/
def SameFrequencies (f w : ℕ → Bool) (d : ℕ) :=
  ∀ r, ∀ F : Test r, Patches.Uniform (error (read F f) (rate F w d) d)

theorem frequencies (u : Patches f w H) (p : 0<H) (b : 0<d)
    (v : cyclic w d) : SameFrequencies f w d :=
  fun _ F => u.uniform p (periodic_cost F b v)

def letter : Test 1 := fun z => z 0
theorem singleton (f : ℕ → Bool) : read letter f=f := by
  funext i
  rfl

theorem single (u : SameFrequencies f w d) : Patches.Uniform (error f (total w 0 d) d) := by
  have e := u 1 letter
  rwa [rate,singleton,singleton] at e

theorem period : cyclic pattern 26 := by
  intro i
  simp [pattern]

theorem numerator : total pattern 0 26=11 := by decide +kernel

end Local

end Greedy.DyadicPair
