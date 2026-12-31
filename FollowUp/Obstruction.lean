module

public import FollowUp.Arithmetic

/-!
# An obstruction from two progressions of holes

Write b = 2t. For every k ≥ 0, both b²(1+bk)−t and b²(1+bk)+t
are missing. Conversely, translating this pair back by D, when b does
not divide D, forces at least one selected preimage. This excludes
all nontrivial multipliers prime to b.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Dilations
open Spectral

variable {t : ℕ} {ht : 2 ≤ t} {a : ℕ → ℤ}

theorem after_block (h : (pair t ht).Run a) {k : ℤ} (hk : 0 ≤ k) :
    Occurs a ((radix t:ℤ)*k+1) :=
  other h hk (by decide) (by have := base_lb ht; omega) (by omega)

theorem before_block (h : (pair t ht).Run a) {k : ℤ} (hk : 0 < k) :
    Occurs a ((radix t:ℤ)*k-1) := by
  have := base_lb ht
  rw [show (radix t:ℤ)*k-1 = radix t*(k-1)+((radix t:ℤ)-1) by ring]
  apply other h (by omega) (by omega) (by omega)
  unfold radix
  omega

theorem flanking_holes (h : (pair t ht).Run a) {k : ℤ} (hk : 0 ≤ k) :
    let b := (radix t:ℤ)
    (¬ Occurs a (b^2-t+b^3*k)) ∧ (¬ Occurs a (b^2+t+b^3*k)) := by
  let b := (radix t:ℤ)
  have b4 : 4 ≤ b := by unfold b; have := base_lb ht; omega
  have bt : b = 2*t := by simp [b,radix]
  let z := b*k+1
  have hz : 0 < z := by unfold z; positivity
  have mid : Occurs a (b*z) := (scale h hz.le).mpr (after_block h hk)
  have bz : 0 < b*z := by positivity
  have left : b^2-t+b^3*k = b*(b*z-1)+t := by
    unfold z
    linarith
  have right : b^2+t+b^3*k = b*(b*z)+t := by unfold z; ring
  change (¬ Occurs a (b^2-t+b^3*k)) ∧ (¬ Occurs a (b^2+t+b^3*k))
  rw [left,right]
  exact ⟨(middle h (x := b*z-1) (by omega)).mpr
      ⟨before_block h hz,by simpa only [sub_add_cancel] using mid⟩,
    (middle h bz.le).mpr ⟨mid,after_block h hz.le⟩⟩

/-- If t divides w, then it divides D as well. The parity condition on D/t
then makes w divisible by the full radix. -/
theorem selected_preimage (h : (pair t ht).Run a) {w D : ℤ} (hw : 0 < w)
    (nd : ¬ (radix t:ℤ) ∣ D) (div : (radix t:ℤ) ∣ w+D+t) :
    Occurs a w ∨ Occurs a (w+radix t) := by
  by_cases hit : Occurs a w
  · exact Or.inl hit
  have m := multiple h hw hit
  have b : (radix t:ℤ) = 2*t := by simp [radix]
  have tb : (t:ℤ) ∣ radix t := ⟨2,by rw [b,mul_comm]⟩
  have d : (t:ℤ) ∣ D := by
    have e := dvd_sub (dvd_trans tb div) (dvd_add m (dvd_refl (t:ℤ)))
    simpa only [show w+D+t-(w+t) = D by ring] using e
  obtain ⟨q,hq⟩ := d
  have odd : q%2 = 1 := by
    by_contra bad
    have e : q = 2*(q/2) := by omega
    exact nd ⟨q/2,by rw [hq,b]; nth_rw 1 [e]; ring⟩
  have dt : (radix t:ℤ) ∣ D+t := by
    have e : q = 2*(q/2)+1 := by omega
    exact ⟨q/2+1,by rw [hq,b]; nth_rw 1 [e]; ring⟩
  have bw := dvd_sub div dt
  rw [show w+D+t-(D+t) = w by ring] at bw
  obtain ⟨x,eq⟩ := bw
  subst w
  have hx := pos_of_mul_pos_right hw (Int.natCast_nonneg _)
  right
  rw [← mul_add_one,scale h (by omega)]
  exact (adjacent h hx.le).resolve_left (fun ax => hit ((scale h hx.le).mpr ax))

/-- A map close to the identity in base b, followed by a nonzero shift
modulo b, cannot map all the selected integers back to selected integers. -/
theorem affine_obstruction (h : (pair t ht).Run a) {M k D : ℤ}
    (hk : 0 ≤ k) (hD : 0 < D) (nd : ¬ (radix t:ℤ) ∣ D)
    (eq : M = 1+(radix t:ℤ)^3*k) :
    ∃ w : ℤ, 0 < w ∧ Occurs a w ∧ ¬ Occurs a (M*w+D) := by
  let b := (radix t:ℤ)
  have b4 : 4 ≤ b := by unfold b; have := base_lb ht; omega
  have bt : b = 2*t := by simp [b,radix]
  let w := b^2-t+(b^3-1)*D
  have b3 : 1 < b^3 := by
    have := pow_lt_pow_left₀ (show (1:ℤ) < b by omega) (by decide) (show 3 ≠ (0:ℕ) by decide)
    simpa using this
  have hw : 0 < w := by
    have : 0 < b^2-t := by nlinarith
    unfold w
    exact add_pos this (mul_pos (by omega) hD)
  have div : b ∣ w+D+t := ⟨b+b^2*D, by unfold w; ring⟩
  rcases selected_preimage h hw nd div with left|right
  · refine ⟨w,hw,left,?_⟩
    rw [show M*w+D = b^2-t+b^3*(D+k*w) by rw [eq]; change (1+b^3*k)*w+D = _; unfold w; ring]
    exact (flanking_holes h (k := D+k*w) (by positivity)).1
  · refine ⟨w+b,by omega,right,?_⟩
    have e : M*(w+b)+D = b^2+t+b^3*(D+k*(w+b)) := by
      rw [eq]
      change (1+b^3*k)*(w+b)+D = _
      unfold w
      linarith
    rw [e]
    exact (flanking_holes h (k := D+k*(w+b)) (by positivity)).2

end Greedy.Dilations
