module

public import Conjectures.Jump.Theorem
public import Conjectures.Greedy.Counting

/-!
# Counting the selected integers

By strict increase and positivity only indices below x can give terms
at most x. We give exact values at the jump endpoints and two bounds
covering every sufficiently large integer, with logarithmic errors.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Jump

abbrev count := Greedy.countTerms

variable {a : ℕ → ℤ} {n : ℕ} {x y m : ℤ}

theorem count_mono (a : ℕ → ℤ) : Monotone (count a) := by
  intro x y h
  unfold count countTerms
  apply Nat.cast_le.mpr
  exact card_le_card (fun i hi => by
    obtain ⟨hm,hl⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hm).trans_le (Int.toNat_le_toNat h)),
      hl.trans h⟩)

theorem count_at (h : form.Run a) (n : ℕ) : count a (a n) = (n:ℤ)+1 := by
  exact count_in_gap h n le_rfl (h.inc (by omega))

theorem witnesses (h : form.Run a) (r : ℕ) :
    ∃ x y : ℤ, 4^r ≤ x ∧ 4^r ≤ y ∧
      2*count a x = x+3*r+6 ∧ 13*count a y = 8*y+12*r+50 := by
  obtain ⟨n,hn,hi,hy,hg⟩ := jumps h r
  have := pow_lower r
  refine ⟨a n,a (n-1),by omega,by omega,?_,?_⟩
  · rw [count_at h]; omega
  · rw [count_at h]; omega

theorem stripe_estimate (s : Start a n y m) (h : form.Run a)
    (hl : y+12 ≤ x) (hu : x < y+36*m-27) :
    ∃ r : ℕ, (r:ℤ) ≤ 12*m-13 ∧ y+12+3*r ≤ x ∧ x < y+15+3*r ∧
      (n:ℤ)+15+2*r ≤ count a x ∧ count a x ≤ (n:ℤ)+17+2*r := by
  let r := ((x-y-12)/3).toNat
  have hr : r = ((x-y-12)/3).toNat := rfl
  refine ⟨r,by omega,by omega,by omega,?_,?_⟩
  · have hp := (s.extend h r (by omega)).view.now
    have hc := count_mono a (show a (n+9+2*r+5) ≤ x by rw [hp]; omega)
    rw [count_at h] at hc
    omega
  · have hp := (s.extend h (r+1) (by omega)).view.now
    have hc := count_mono a (show x ≤ a (n+9+2*(r+1)+5) by rw [hp]; omega)
    rw [count_at h] at hc
    omega

/-- An estimate for the entire interval [y_r,y_{r+1}). The small
allowances absorb the two fixed-length ends of a stage. -/
theorem stage_estimate (s : Start a n y m) (h : form.Run a) {r : ℕ}
    (hg : 3*m = 14*4^r+1) (hn : 3*((n:ℤ)+5) = 112*4^r-10+12*r)
    (hy : 3*y = 224*4^r-32+15*r)
    (hl : y ≤ x) (hu : x < y+48*m-11) :
    x-60 ≤ 2*count a x ∧ 13*count a x ≤ 8*x+12*r+250 := by
  have hm := s.size
  have ht := pow_lower r
  by_cases h1 : x < y+12
  · have hlow := count_mono a (show a (n+5) ≤ x by rw [s.view.now]; omega)
    have hhigh := count_mono a (show x ≤ a (n+9+5) by rw [(s.opening h).view.now]; omega)
    rw [count_at h] at hlow hhigh
    omega
  by_cases h2 : x < y+36*m-27
  · obtain ⟨t,ht,hx1,hx2,lo,hi⟩ := stripe_estimate s h (by omega) h2
    omega
  have hlow := count_mono a
    (show a (n+9+2*(12*m-13).toNat+5) ≤ x by rw [(s.stripe h).view.now]; omega)
  have hhigh := count_mono a
    (show x ≤ a (n+(24*m-4).toNat+5) by rw [(s.next h).view.now]; omega)
  rw [count_at h] at hlow hhigh
  omega

theorem estimates (h : form.Run a) (hx : 64 ≤ x) :
    ∃ r : ℕ, 4^r ≤ x ∧ x-60 ≤ 2*count a x ∧ 13*count a x ≤ 8*x+12*r+250 := by
  let late (r : ℕ) : Prop := 3*x < 224*4^(r+1)-32+15*((r:ℤ)+1)
  have hex : ∃ r, late r := by
    refine ⟨x.toNat,?_⟩
    have := pow_lower (x.toNat+1)
    unfold late
    omega
  classical
  let r := Nat.find hex
  obtain ⟨i,y,m,s,hg,hn,hy⟩ := starts h r
  have hu : late r := Nat.find_spec hex
  unfold late at hu
  rw [pow_succ] at hu
  have hl : y ≤ x := by
    by_cases hr : r = 0
    · rw [hr,pow_zero] at hy
      omega
    have hnlt : ¬ late (r-1) := Nat.find_min hex (show r-1 < r by omega)
    unfold late at hnlt
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hnlt
    omega
  have := pow_lower r
  exact ⟨r,by omega,stage_estimate s h hg hn hy hl (by omega)⟩

end Greedy.Jump
