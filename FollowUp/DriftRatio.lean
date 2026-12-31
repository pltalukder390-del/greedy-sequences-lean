module

public import FollowUp.DriftSublinear

/-!
# A ratio of powers near one by integer pigeonholing
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

variable {r s : ℕ}

def Common (r s : ℕ) : Prop := ∃ a b : ℕ, 0<b ∧ r^a=s^b

/-- Two normalized powers in one bin are close in both directions. -/
theorem bin {a b u v y : ℕ} (hu : 0<u) (vb : v≤b)
    (same : y*a/u=y*b/v) :
    y*a*v≤(y+1)*b*u := by
  have left := (Nat.div_lt_iff_lt_mul hu).mp
    (show y*a/u<y*b/v+1 by omega)
  have right := Nat.div_mul_le_self (y*b) v
  have x := Nat.mul_le_mul_right v left.le
  have z := Nat.mul_le_mul_right u right
  have t := Nat.mul_le_mul_right u vb
  linarith only [x,z,t]

theorem pick_close (hr : 1<r) (hs : 1<s) (y : ℕ) :
    ∃ i j u v : ℕ, i<j ∧ u≤v ∧
      y*r^j*s^u≤(y+1)*r^i*s^v ∧ y*r^i*s^v≤(y+1)*r^j*s^u := by
  let f (i : ℕ) := Nat.log s (r^i)
  have lo (i : ℕ) : s^(f i)≤r^i := Nat.pow_log_le_self _ (by positivity)
  have bound (i : ℕ) : y*r^i/s^(f i)<y*s+1 := by
    have u : r^i<s^(f i+1) := Nat.lt_pow_succ_log_self hs _
    rw [pow_succ] at u
    have z := Nat.mul_le_mul_left y u.le
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<s^(f i))).mpr
    have x : 0<s^(f i) := by positivity
    linarith only [z,x]
  let key (i : ℕ) : Fin (y*s+1) := ⟨_,bound i⟩
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite key
  have order : ∃ i j, i<j ∧ key i=key j := by
    rcases lt_or_gt_of_ne ne with a|a
    · exact ⟨i,j,a,eq⟩
    exact ⟨j,i,a,eq.symm⟩
  obtain ⟨i,j,lt,e⟩ := order
  have same : y*r^i/s^(f i)=y*r^j/s^(f j) := congrArg Fin.val e
  exact ⟨i,j,f i,f j,lt,Nat.log_mono_right (Nat.pow_lt_pow_right hr lt).le,
    bin (by positivity) (lo i) same.symm,
    bin (by positivity) (lo j) same⟩

theorem close (hr : 1<r) (hs : 1<s) (nc : ¬Common r s) (y : ℕ) :
    ∃ a b : ℕ, r^a≠s^b ∧ y*r^a≤(y+1)*s^b ∧ y*s^b≤(y+1)*r^a := by
  obtain ⟨i,j,u,v,lt,le,up,down⟩ := pick_close hr hs y
  have er : r^j=r^i*r^(j-i) := by rw [← pow_add,Nat.add_sub_of_le lt.le]
  have es : s^v=s^u*s^(v-u) := by rw [← pow_add,Nat.add_sub_of_le le]
  rw [er,es] at up down
  have pos : 0<r^i*s^u := by positivity
  refine ⟨j-i,v-u,?_,?_,?_⟩
  · intro eq
    have b : 0<v-u := by
      by_contra! t
      rw [show v-u=0 by omega,pow_zero] at eq
      have := Nat.one_lt_pow (show j-i≠0 by omega) hr
      omega
    exact nc ⟨_,_,b,eq⟩
  · apply Nat.le_of_mul_le_mul_right _ pos
    linarith only [up]
  apply Nat.le_of_mul_le_mul_right _ pos
  linarith only [down]

end Greedy.Drift
