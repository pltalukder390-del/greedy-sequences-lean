module

public import FollowUp.UpperLayer
public import FollowUp.UpperTiles

/-!
# Splitting one dyadic band into five strips
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

noncomputable section

def cut (A : Finset ℕ) (N d q : ℕ) := atCut A N (576*d) q

def stripe (A : Finset ℕ) (N d a b : ℕ) := cut A N d b - cut A N d a

def narrow (A : Finset ℕ) (N d : ℕ) := stripe A N d 324 384
def wide (A : Finset ℕ) (N d : ℕ) := stripe A N d 432 512

def middle (A : Finset ℕ) (N d : ℕ) := narrow A N d + wide A N d
def sides (A : Finset ℕ) (N d : ℕ) :=
  stripe A N d 288 324 + stripe A N d 384 432 + stripe A N d 512 576

def saving (A : Finset ℕ) (c : Test) (N d q r : ℕ) :=
  weighted A c N (576*d) r - weighted A c N (576*d) q

theorem slide (A : Finset ℕ) (N d k a b : ℕ) (pos : 0 < k) (e : b = k*a) :
    cut A N (d*k) b = cut A N d a := by
  unfold cut atCut
  rw [e,Nat.mul_assoc k,show 576*(d*k)=k*(576*d) by ring,Nat.mul_div_mul_left _ _ pos]

theorem slide_stripe (A : Finset ℕ) (N d k a b x y : ℕ) (pos : 0 < k)
    (hx : x = k*a) (hy : y = k*b) :
    stripe A N (d*k) x y = stripe A N d a b := by
  rw [stripe,stripe,slide _ _ _ _ a x pos hx,slide _ _ _ _ b y pos hy]

theorem split_band (A : Finset ℕ) (N d : ℕ) :
    holes A (N/d/2) + middle A N d + sides A N d = holes A (N/d) := by
  have l : cut A N d 288 = holes A (N/d/2) := by
    unfold cut atCut
    rw [Nat.div_div_eq_div_mul,show 576*d=288*(d*2) by ring,Nat.mul_div_mul_left _ _ (by decide)]
  have h : cut A N d 576 = holes A (N/d) := by
    unfold cut atCut
    rw [Nat.mul_div_mul_left _ _ (by decide)]
  have m : Monotone (cut A N d) := cut_mono _ _ _
  have := m (show 288 ≤ 324 by decide)
  have := m (show 324 ≤ 384 by decide)
  have := m (show 384 ≤ 432 by decide)
  have := m (show 432 ≤ 512 by decide)
  have := m (show 512 ≤ 576 by decide)
  unfold middle sides narrow wide stripe
  omega

theorem stripe_saving (A : Finset ℕ) (c : Test) (N d q r : ℕ) (le : q ≤ r) :
    saving A c N d q r =
    c.common * stripe A N d q r + c.triple * stripe A N d (3*q) (3*r) +
    c.four * stripe A N d (4*q) (4*r) + c.common * stripe A N d (12*q) (12*r) := by
  have m : Monotone (atCut A N (576*d)) := cut_mono _ _ _
  have := Nat.mul_le_mul_left c.common (m le)
  have := Nat.mul_le_mul_left c.triple (m (show 3*q ≤ 3*r by omega))
  have := Nat.mul_le_mul_left c.four (m (show 4*q ≤ 4*r by omega))
  have := Nat.mul_le_mul_left c.common (m (show 12*q ≤ 12*r by omega))
  unfold saving weighted stripe cut
  simp only [Nat.mul_sub]
  omega

/-- Scale both sides of the elementary bound before summing. -/
theorem layer_scaled {A : Finset ℕ} (good : Free A) (N d : ℕ) :
    2*(d*mass A (N/d)) + 2*(d*middle A N d) + 2*(d*sides A N d) ≤
      2*(d*mass A (N/(d*4))) + N + 3*d := by
  have h := layer good (N/d)
  have g := split_band A N d
  rw [Nat.div_div_eq_div_mul] at h
  have v : d*(N/d) ≤ N := Nat.mul_div_le N d
  have a := Nat.mul_le_mul_left d h
  have b := congrArg (d*·) g
  linarith only [a,b,v]

end

end Greedy.Upper
