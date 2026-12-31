module

public import FollowUp.DriftCount

/-!
# The discrepancy recurrence from the two selected terms at each mark
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch
open Finset Several Drift

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ}
variable (r : Run (P L h) Q a)
include r

theorem near_term (n i : ℕ) {w : ℤ} (d : |(n:ℤ)-a i|≤w) :
    |disc L a n-5*height L a i|≤(w+1)*(100*(L:ℤ)) := by
  have far := abs_le.mp (travel r (a i).toNat n)
  rw [at_term r,Int.toNat_of_nonneg (r.pos i).le] at far
  have g := gaps r i
  have a1 := r.inc (show i<i+1 by omega)
  have v := mul_le_mul_of_nonneg_right g (show 0≤20*(L:ℤ) by omega)
  have u := mul_pos (show 0<20*(L:ℤ) by omega) (sub_pos.mpr a1)
  have w' := mul_le_mul_of_nonneg_right d (show 0≤100*(L:ℤ) by omega)
  rw [abs_le]
  constructor <;> linarith only [far.1,far.2,v,u,w',h,Nat.cast_nonneg (α:=ℤ) L]

theorem child_distance {n i : ℕ} (lo : a i≤n) (hi : (n:ℤ)<a (i+1)) :
    |(↑(10*L*n:ℕ):ℤ)-a (J L a i)|≤25*(L:ℤ)+1 := by
  have u := gaps r i
  have e := (event r i).hit
  rw [e,mark,b,abs_le]
  push_cast
  have v := mul_le_mul_of_nonneg_left
    (show a i+a (i+1)≤2*(n:ℤ)+5 by omega) (Int.natCast_nonneg L)
  have w := mul_le_mul_of_nonneg_left
    (show 2*(n:ℤ)≤a i+a (i+1)+5 by omega) (Int.natCast_nonneg L)
  constructor <;> linarith only [v,w]

theorem scale_disc (n : ℕ) :
    |2*disc L a (10*L*n)-3*disc L a n|≤6000*(L:ℤ)^2 := by
  by_cases pos : 0<n
  · obtain ⟨i,lo,hi⟩ := r.bracket (x:=n) (by omega)
    have d := gaps r i
    have e := abs_le.mp (near_term r n i (w:=5) (by rw [abs_le]; omega))
    have f := abs_le.mp (near_term r _ _ (child_distance r lo hi))
    have g := recurrence r i
    have v : 0≤shift L (i%2) ∧ shift L (i%2)≤56*(L:ℤ) := by
      unfold shift
      rcases (show i%2=0 ∨ i%2=1 by omega) with z|z <;> rw [z] <;> push_cast <;> omega
    have size := mul_le_mul_of_nonneg_right (show 5≤(L:ℤ) by omega)
      (Int.natCast_nonneg L)
    rw [abs_le]
    constructor <;> linarith only [e.1,e.2,f.1,f.2,g,v.1,v.2,size,Int.natCast_nonneg L]
  rw [show n=0 by omega,mul_zero,start_zero]
  simp only [mul_zero,sub_zero,abs_zero]
  positivity

theorem law : Law (10*L) 3 2 (6000*(L:ℤ)^2) (disc L a) := by
  refine ⟨by omega,by decide,by decide,by omega,?_,by positivity,start_zero L a,?_,scale_disc r⟩
  · exact ⟨-1,1,by decide⟩
  intro n
  have size := mul_le_mul_of_nonneg_right (show 5≤(L:ℤ) by omega)
    (Int.natCast_nonneg L)
  exact (increment r n).trans (by linarith [Int.natCast_nonneg L])

theorem no_base (r' : ℕ) : ¬Automatic r' (fun n => Occurs a (n:ℤ)) :=
  (law r).no_automatic (large_disc r) (by decide) (hit r) (miss r) r'

end Greedy.Switch
