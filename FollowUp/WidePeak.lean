module

public import FollowUp.WideDistance

/-!
# Maximal gaps occur arbitrarily far out with uniform density zero
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

open Local

namespace Peak

def detect : Test 18 :=
  fun z => decide (∀ i : Fin 18, z i=true ↔ i.val=0 ∨ i.val=17)

theorem absent : rate detect pattern 26=0 := by decide +kernel

theorem rare : Patches.Uniform (error (read detect Binary.bits) 0 26) := by
  rw [←absent]
  exact Binary.frequencies 18 detect

open Binary
noncomputable def prefixState (n : ℕ) := Compact.key store n

theorem follow (i j : ℕ) (e : prefixState i=prefixState j) (z : ℕ) (l : z<2) :
    prefixState (2*i+z)=prefixState (2*j+z) := by
  unfold prefixState at *
  rw [reduced.move valid _ l,reduced.move valid _ l,e]

theorem returns : prefixState (2^12*428+1693)=prefixState 428 := by
  have t : S.locate store 21 (2^12*428+1693)=S.locate store 21 428 := by decide +kernel
  rw [reduced.evaluates valid (by decide : 2^12*428+1693<2^21),
      reduced.evaluates valid (by decide : 428<2^21)] at t
  exact t

theorem unbounded (N : ℕ) : ∃ n≥N, prefixState n=prefixState 428 := by
  induction N with
  | zero => exact ⟨428,by decide,rfl⟩
  | succ N ih =>
    obtain ⟨n,b,e⟩ := ih
    refine ⟨2^12*n+1693,by norm_num; omega,?_⟩
    exact (Blocks.block follow 12 _ _ e _ (by decide : 1693<2^12)).trans returns

theorem original : read detect bits 13700=true := by
  have t : detect (fun i => S.out (S.locate store 14 (13700+i.val)))=true := by
    decide +kernel
  have eq : (fun i : Fin 18 => S.out (S.locate store 14 (13700+i.val)))=
      fun i => bits (13700+i.val) := by
    funext i
    rw [reduced.evaluates valid (by norm_num; omega)]
    rfl
  unfold Local.read
  exact (congrArg detect eq).symm.trans t

theorem frequent_starts (N : ℕ) : ∃ n≥N, read detect bits n=true := by
  obtain ⟨n,b,e⟩ := unbounded N
  refine ⟨32*n+4,by omega,?_⟩
  have eq : (fun i : Fin 18 => bits (32*n+4+i.val))=
      fun i => bits (13700+i.val) := by
    funext i
    have t := Blocks.block follow 5 _ _ e (4+i.val) (by norm_num; omega)
    rw [show 2^5=32 by decide,show 32*428=13696 by decide,←add_assoc,←add_assoc,
      show 13696+4=13700 by decide] at t
    exact congrArg S.out t
  unfold Local.read
  have t := original
  unfold Local.read at t
  exact (congrArg detect eq).trans t

end Peak

theorem rare_and_unbounded {a : ℕ → ℤ} {f : ℕ → Bool} (h : Run plus backward a)
    (v : Represents f a) : Patches.Uniform (error (read Peak.detect f) 0 26) ∧
      ∀ N : ℕ, ∃ n≥N, read Peak.detect f n=true := by
  rw [canonical h v]
  exact ⟨Peak.rare,Peak.frequent_starts⟩

end Greedy.DyadicPair
