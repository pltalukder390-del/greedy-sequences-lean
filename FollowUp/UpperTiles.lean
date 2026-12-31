module

public import FollowUp.UpperLogic
public import Mathlib.Tactic.Linarith

/-!
# From variable-width prefixes to rounded rational intervals
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

variable {A : Finset ℕ} {c : Test}

/-- Start at an even integer, using every successful prefix that fits. -/
theorem Local.tiles (loc : Local c) (good : Free A) {x y : ℕ}
    (large : 16 ≤ x) (even : x%2=0) (le : x ≤ y) :
    c.numerator*y + c.denominator*level A c x ≤
      c.numerator*(x+c.width-1) + c.denominator*level A c y := by
  by_cases h : x + c.width ≤ y
  · let u := (x-16)/2
    have e : 2*u+16=x := by unfold u; omega
    obtain ⟨w,wp,wb,we,cost⟩ := loc A good u
    have eq := bill_eq A c u w
    rw [e] at eq
    have recu := loc.tiles good (x:=x+w) (y:=y) (by omega) (by omega) (by omega)
    rw [show x+w+c.width-1=x+c.width-1+w by omega, Nat.mul_add] at recu
    have yq := congrArg (c.denominator * ·) eq
    rw [Nat.mul_add] at yq
    omega
  · exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
      (Nat.mul_le_mul_left _ (level_mono A c le))
termination_by y-x
decreasing_by omega

noncomputable section

def atCut (A : Finset ℕ) (N D q : ℕ) := holes A (q*N/D)

theorem cut_mono (A : Finset ℕ) (N D : ℕ) : Monotone (atCut A N D) :=
  fun _ _ h => holes_mono _ (Nat.div_le_div_right (Nat.mul_le_mul_right _ h))

def weighted (A : Finset ℕ) (c : Test) (N D q : ℕ) :=
  c.common * atCut A N D q + c.triple * atCut A N D (3*q) +
  c.four * atCut A N D (4*q) + c.common * atCut A N D (12*q)

theorem weighted_mono (A : Finset ℕ) (c : Test) (N D : ℕ) : Monotone (weighted A c N D) := by
  intro x y h
  unfold weighted
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (cut_mono A N D h))
    (Nat.mul_le_mul_left _ (cut_mono A N D (by omega))))
    (Nat.mul_le_mul_left _ (cut_mono A N D (by omega))))
    (Nat.mul_le_mul_left _ (cut_mono A N D (by omega)))

theorem cut_lower (A : Finset ℕ) (c : Test) {N D q x : ℕ}
    (hd : 0 < D) (h : q*N ≤ x*D) : weighted A c N D q ≤ level A c x := by
  have u (r : ℕ) : atCut A N D (r*q) ≤ holes A (r*x) := by
    apply holes_mono
    have m := Nat.mul_le_mul_left r h
    rw [← Nat.mul_assoc,← Nat.mul_assoc] at m
    exact (Nat.div_le_div_right (c:=D) m).trans (by rw [Nat.mul_div_cancel _ hd])
  have p := u 1
  rw [Nat.one_mul,Nat.one_mul] at p
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ p)
    (Nat.mul_le_mul_left _ (u 3))) (Nat.mul_le_mul_left _ (u 4))) (Nat.mul_le_mul_left _ (u 12))

theorem cut_upper (A : Finset ℕ) (c : Test) {N D q x : ℕ}
    (hd : 0 < D) (h : x*D ≤ q*N) : level A c x ≤ weighted A c N D q := by
  have u (r : ℕ) : holes A (r*x) ≤ atCut A N D (r*q) := by
    apply holes_mono
    rw [Nat.le_div_iff_mul_le hd,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h
  have p := u 1
  rw [Nat.one_mul,Nat.one_mul] at p
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ p)
    (Nat.mul_le_mul_left _ (u 3))) (Nat.mul_le_mul_left _ (u 4))) (Nat.mul_le_mul_left _ (u 12))

end

theorem round_start (z D : ℕ) (hd : 0 < D) :
    ∃ x : ℕ, x%2=0 ∧ z ≤ x*D ∧ x*D < z+2*D := by
  let k := (z+2*D-1)/(2*D)
  have pd : 0 < 2*D := by omega
  have a : k*(2*D) ≤ z+2*D-1 := (Nat.le_div_iff_mul_le pd).mp le_rfl
  have b : z+2*D-1 < (k+1)*(2*D) :=
    (Nat.div_lt_iff_lt_mul pd).mp (show k < k+1 by omega)
  rw [Nat.add_mul,Nat.one_mul] at b
  refine ⟨k*2,by omega,?_⟩
  rw [Nat.mul_assoc]
  omega

/-- Pay for fewer than two units at the left and fewer than a full width at the right. -/
theorem Local.rounded (loc : Local c) (good : Free A) (wide : 16 ≤ c.width)
    (q s N D : ℕ) (hd : 0 < D) (short : s ≤ q) :
    c.numerator*(s*N) ≤ D*(c.denominator *
      (weighted A c N D (q+s) - weighted A c N D q) + c.numerator*(c.width+2)) := by
  let lhs := weighted A c N D q
  let rhs := weighted A c N D (q+s)
  have small : s*N ≤ 16*D → c.numerator*(s*N) ≤
      D*(c.denominator*(rhs-lhs)+c.numerator*(c.width+2)) := by
    intro h
    calc
      _ ≤ c.numerator*((c.width+2)*D) := Nat.mul_le_mul_left _
        (h.trans (Nat.mul_le_mul_right _ (by omega)))
      _ = D*(c.numerator*(c.width+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  obtain ⟨x,even,lo,hi⟩ := round_start (q*N) D hd
  by_cases large : 16 ≤ x
  case neg =>
    exact small ((Nat.mul_le_mul_right N short).trans
      (lo.trans (Nat.mul_le_mul_right _ (by omega))))
  let y := (q+s)*N/D
  have stop : (q+s)*N < (y+1)*D :=
    (Nat.div_lt_iff_lt_mul hd).mp (show y < y+1 by omega)
  have yb : y*D ≤ (q+s)*N := (Nat.le_div_iff_mul_le hd).mp le_rfl
  by_cases le : x ≤ y
  case neg =>
    have z := stop.trans_le (Nat.mul_le_mul_right D (show y+1 ≤ x by omega))
    rw [Nat.add_mul] at z
    exact small (by omega)
  have tt := loc.tiles good large even le
  have l := Nat.mul_le_mul_left c.denominator (cut_lower A c hd lo)
  have r := Nat.mul_le_mul_left c.denominator (cut_upper A c hd yb)
  have hw := weighted_mono A c N D (show q ≤ q+s by omega)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le le
  rw [hm,show x+c.width-1=x+(c.width-1) by omega,Nat.mul_add,Nat.mul_add] at tt
  rw [hm] at r stop
  rw [Nat.add_mul q s N] at stop
  have fit : s*N ≤ (m+3)*D := by
    simp only [Nat.add_mul,Nat.one_mul] at stop ⊢
    omega
  have cost : c.numerator*(m+3) ≤ c.denominator *
      (weighted A c N D (q+s) - weighted A c N D q) + c.numerator*(c.width+2) := by
    rw [show c.width+2=c.width-1+3 by omega, Nat.mul_sub c.denominator,
      Nat.mul_add,Nat.mul_add]
    omega
  calc
    _ ≤ c.numerator*((m+3)*D) := Nat.mul_le_mul_left _ fit
    _ = D*(c.numerator*(m+3)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ cost

end Greedy.Upper
