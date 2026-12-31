module

public import FollowUp.BandEdges

/-!
# Transferring the error bound to rational endpoints

If t = floor(zN/scale)+1, then scale*t − zN lies between one and scale.
Only an increase of the rate at a joint endpoint can cause extra loss.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

theorem scale_pos : 0 < scale := by decide
theorem denom_pos : 0 < denom := by decide

def threshold (z N : ℕ) : ℕ := z*N/scale + 1

theorem threshold_gap (z N : ℕ) :
    z*N < scale * threshold z N ∧ scale * threshold z N ≤ z*N + scale := by
  have := Nat.mod_lt (z*N) scale_pos
  have := Nat.div_add_mod (z*N) scale
  rw [threshold,Nat.mul_succ]
  omega

theorem threshold_iff {z N x : ℕ} : x < threshold z N ↔ scale*x ≤ z*N := by
  rw [threshold,Nat.lt_succ_iff,Nat.le_div_iff_mul_le scale_pos,Nat.mul_comm]

def actual (s : Band) (z N : ℕ) : ℕ := scale*(denom*tally s (threshold z N))

def ideal (s : Band) (z N : ℕ) : ℕ := rate s * (z*N)

def surcharge (a d : Band) (u : ℕ) : ℕ := u+(rate d-rate a)

theorem Edge.at_endpoint {a d : Band} {u : ℕ} (he : Edge a d u) (z N : ℕ) :
    actual d z N + ideal a z N ≤
      actual a z N + ideal d z N + scale*surcharge a d u := by
  let t := threshold z N
  let gap := scale*t - z*N
  have h := threshold_gap z N
  have hz : z*N+gap = scale*t := Nat.add_sub_of_le h.1.le
  have hg : gap ≤ scale := by unfold gap t; omega
  have move : rate d * gap ≤ rate a * gap + scale*(rate d - rate a) := by
    have p := Nat.mul_le_mul_right gap (show rate d ≤ rate a+(rate d-rate a) by omega)
    have q := Nat.mul_le_mul_left (rate d-rate a) hg
    rw [Nat.add_mul] at p
    rw [Nat.mul_comm _ scale] at q
    omega
  apply Nat.le_of_add_le_add_right (b := rate a * gap)
  calc
    _ = scale*(denom*tally d t + rate a*t) := by
      unfold actual ideal
      rw [Nat.add_assoc,← Nat.mul_add,hz]
      unfold t
      ring
    _ ≤ scale*(denom*tally a t + rate d*t + u) := Nat.mul_le_mul_left _ (he t)
    _ = actual a z N + ideal d z N + scale*u + rate d * gap := by
      calc
        _ = scale*(denom*tally a t) + rate d * (z*N+gap) + scale*u := by rw [hz]; ring
        _ = _ := by unfold actual ideal t; ring
    _ ≤ _ := by
      rw [surcharge,Nat.mul_add scale u]
      omega

/-- Cost of passing from the preceding right endpoint to the next left endpoint. -/
def Between (a d : Band) (cost : ℕ) : Prop :=
  ∀ N, actual d d.lo N + ideal a a.hi N ≤
    actual a a.hi N + ideal d d.lo N + scale*cost

def emptyRow : Band := ⟨0,0,1,0,0⟩

@[simp] theorem empty_actual (z N : ℕ) : actual emptyRow z N = 0 := by
  simp [actual,tally,emptyRow]

@[simp] theorem empty_ideal (z N : ℕ) : ideal emptyRow z N = 0 := by
  simp [ideal,rate,emptyRow]

theorem Edge.meeting {a d : Band} {u : ℕ} (he : Edge a d u) (h : a.hi = d.lo) :
    Between a d (surcharge a d u) := by
  intro N
  rw [h]
  exact he.at_endpoint d.lo N

theorem Edge.entry {d : Band} {u : ℕ} (he : Edge emptyRow d u) :
    Between emptyRow d (surcharge emptyRow d u) := by
  intro N
  simpa using he.at_endpoint d.lo N

theorem Edge.exit {a : Band} {u : ℕ} (he : Edge a emptyRow u) :
    Between a emptyRow (surcharge a emptyRow u) := by
  intro N
  simpa using he.at_endpoint a.hi N

theorem Between.gap {a d : Band} {u v : ℕ} (ha : Between a emptyRow u)
    (hd : Between emptyRow d v) : Between a d (u+v) := by
  intro N
  have p := ha N
  have q := hd N
  simp at p q
  rw [Nat.mul_add scale u]
  omega

end Greedy.Bands
