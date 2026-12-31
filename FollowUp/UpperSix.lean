module

public import FollowUp.UpperPacking

/-!
# A six-layer recurrence with a carried strip
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

structure Tests : Prop where
  mid : Local central
  lo : Local lower
  hi : Local higher

noncomputable section

def six (g : ℕ → ℕ) (d : ℕ) :=
  g d + g (d*4) + g (d*16) + g (d*64) + g (d*256) + g (d*1024)

def potential (A : Finset ℕ) (N d : ℕ) := mass A (N/d) + wide A N d

variable {A : Finset ℕ} {N d : ℕ}

set_option maxHeartbeats 1200000

theorem six_layers (good : Free A) (N d : ℕ) :
    2048*d*(mass A (N/d) + six (middle A N) d + six (sides A N) d) ≤
      2048*d*mass A (N/(d*4096)) + 1365*N + 18432*d := by
  have a := layer_scaled good N d
  have b := layer_scaled good N (d*4)
  have c := layer_scaled good N (d*16)
  have e := layer_scaled good N (d*64)
  have f := layer_scaled good N (d*256)
  have g := layer_scaled good N (d*1024)
  simp only [Nat.mul_assoc d,Nat.reduceMul] at b c e f g
  unfold six
  linarith only [a,b,c,e,f,g]

theorem six_centers (cert : Tests) (good : Free A) (N d : ℕ) (hd : 0 < d) :
    2730*N + 1728*256*d*wide A N d ≤
      1728*256*d*(six (middle A N) d + wide A N (d*4096)) + 3*52992*256*d := by
  have a := center_pack cert.mid good N d hd
  have b := center_pack cert.mid good N (d*16) (by omega)
  have c := center_pack cert.mid good N (d*256) (by omega)
  simp only [Nat.mul_assoc d,Nat.reduceMul] at b c
  unfold six
  unfold middle at a b c ⊢
  linarith only [a,b,c]

theorem six_sides (cert : Tests) (good : Free A) (N d : ℕ) (hd : 0 < d) :
    14560*N ≤ 34560*64*d*six (sides A N) d + 2*1620864*64*d := by
  have a := side_pack cert.lo cert.hi good N d hd
  have b := side_pack cert.lo cert.hi good N (d*64) (by omega)
  simp only [Nat.mul_assoc d,Nat.reduceMul] at b
  unfold six
  linarith only [a,b]

/-- The factor 4096 matches the least common repeat of two and three layers.
The exact additive cost of six layers is 974/5. -/
theorem six_step (cert : Tests) (good : Free A) (N d : ℕ) (hd : 0 < d) :
    2430*4096*d*potential A N d ≤ 2430*4096*d*potential A N (d*4096) +
      1589*4095*N + 486*4096*974*d := by
  have a := six_layers good N d
  have b := six_centers cert good N d hd
  have c := six_sides cert good N d hd
  unfold potential
  linarith only [a,b,c]

end

end Greedy.Upper
