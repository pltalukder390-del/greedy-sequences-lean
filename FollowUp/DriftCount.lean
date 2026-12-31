module

public import FollowUp.DriftAutomatic
public import FollowUp.SwitchResult
public import FollowUp.Density

/-!
# Counting below a threshold in the counterexample family
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch
open Finset Several Drift

def below (a : ℕ → ℤ) (n : ℕ) : ℤ := countTerms a ((n:ℤ)-1)

def disc (L : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  (100*(L:ℤ)-15)*below a n-40*(L:ℤ)*n

theorem start_zero (L : ℕ) (a : ℕ → ℤ) : disc L a 0=0 := by
  simp [disc,below,countTerms]

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ}
variable (r : Run (P L h) Q a)
include r

theorem before (i : ℕ) : below a (a i).toNat=i := by
  have u := r.pos i
  unfold below
  rw [Int.toNat_of_nonneg u.le]
  cases i with
  | zero => simp [r.first,countTerms]
  | succ i =>
    have s := r.inc (show i<i+1 by omega)
    rw [r.count_gap (i:=i) (by omega) (by omega)]
    omega

theorem hit (n : ℕ) (p : Occurs a (n:ℤ)) : dif (disc L a) n=60*(L:ℤ)-15 := by
  obtain ⟨i,e⟩ := p
  have b : below a n=i := by simpa [e] using before r i
  have t : below a (n+1)=(i:ℤ)+1 := by
    have s := r.inc (show i<i+1 by omega)
    exact r.count_gap (i:=i) (by omega) (by omega)
  rw [dif,disc,disc,b,t]
  push_cast
  ring

theorem miss (n : ℕ) (p : ¬Occurs a (n:ℤ)) : dif (disc L a) n= -40*(L:ℤ) := by
  have t : below a (n+1)=below a n := by
    by_cases pos : 0<n
    · obtain ⟨i,lo,hi⟩ := r.bracket (x:=(n:ℤ)) (by omega)
      have ne : a i≠n := fun e => p ⟨i,e⟩
      unfold below
      rw [r.count_gap (i:=i) (by omega) (by omega),
        r.count_gap (i:=i) (by omega) (by omega)]
    rw [show n=0 by omega]
    simp [below,countTerms]
  rw [dif,disc,disc,t,Nat.cast_succ]
  ring

theorem increment (n : ℕ) : |disc L a (n+1)-disc L a n|≤100*(L:ℤ) := by
  change |dif (disc L a) n|≤_
  by_cases p : Occurs a (n:ℤ)
  · rw [hit r n p,abs_le]; omega
  rw [miss r n p,abs_le]
  omega

theorem travel (x y : ℕ) : |disc L a y-disc L a x|≤|(y:ℤ)-x| * (100*(L:ℤ)) := by
  have aux (x y : ℕ) (l : x≤y) :
      |disc L a y-disc L a x|≤|(y:ℤ)-x| * (100*(L:ℤ)) := by
    have e := walk (n:=x) (k:=y-x) (increment r)
    rw [Nat.add_sub_of_le l,Nat.cast_sub l] at e
    rwa [abs_of_nonneg (show (0:ℤ)≤(y:ℤ)-x by omega)]
  rcases le_total x y with l|l
  · exact aux x y l
  rw [abs_sub_comm,abs_sub_comm (y:ℤ)]
  exact aux y x l

theorem at_term (i : ℕ) :
    disc L a (a i).toNat=5*height L a i+20*L*(a (i+1)-a i) := by
  rw [disc,before r,Int.toNat_of_nonneg (r.pos i).le,height,b]
  ring

theorem large_disc : Unbounded (disc L a) := by
  intro M
  obtain ⟨i,w⟩ := unbounded r (M.toNat+1)
  have g := mul_pos (show (0:ℤ)<20*L by omega)
    (sub_pos.mpr (r.inc (show i<i+1 by omega)))
  refine ⟨(a i).toNat,?_⟩
  rw [at_term r]
  exact lt_of_lt_of_le (by omega) (le_abs_self _)

end Greedy.Switch
