module

public import FollowUp.OutputSpan
public import FollowUp.SharedLevels

/-!
# Lifting agreement on both parent intervals to a larger child interval

The proof translates whole consecutive windows, preserving gaps inside
a window. It applies to all nonnegative coefficient vectors covered by
the forward greedy model.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.LocalFactors
open Several

variable {F G : Form} {a : ℕ → ℤ} {R s t m N x y : ℕ} {z : ℤ}

theorem split_int (x s : ℕ) : (x:ℤ) = s*(↑(x/s):ℤ) + ↑(x%s) := by
  exact_mod_cast (Nat.div_add_mod _ _).symm

theorem Controlled.inside (ctrl : Controlled F a R) (slope : F.slope = s)
    (low : 2 ≤ m) (ms : m ≤ s) {i : ℕ} (val : F.value a i = ↑x+z)
    (radius : |z| ≤ ((R+m*N:ℕ):ℤ)) :
    ∀ j ≤ F.d, |a (i+j)-(↑(x/s):ℤ)| ≤ ((R+N:ℕ):ℤ) := by
  intro j hj
  have term := ctrl i j hj
  rw [slope,val] at term
  have ps : 0 < (s:ℤ) := by omega
  have rem : (↑(x%s):ℤ) ≤ (s:ℤ)-1 := by have := Nat.mod_lt x (show 0 < s by omega); omega
  have sub : (m:ℤ)*N ≤ (s:ℤ)*N :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have w := split_int x s
  have t₁ := abs_le.mp term
  have t₂ := abs_le.mp radius
  push_cast at t₂
  rw [Nat.cast_add]
  have gap : (s:ℤ)*|a (i+j)-↑(x/s)| < (s:ℤ)*((R:ℤ)+N+1) := by
    rw [← abs_of_pos ps,← abs_mul,abs_of_pos ps]
    apply abs_lt.mpr
    have r := Int.natCast_nonneg (x%s)
    constructor <;> linarith only [w,t₁.1,t₁.2,t₂.1,t₂.2,sub,rem,ps,r]
  have := lt_of_mul_lt_mul_left gap ps.le
  omega

theorem Controlled.transfer (ctrl : Controlled F a R) (slope : F.slope = s)
    (inc : StrictMono a) (low : 2 ≤ m) (ms : m ≤ s) (same : x%s = y%s)
    (old : Agree a ((R+N:ℕ):ℤ) (x/s:ℕ) (y/s:ℕ))
    (radius : |z| ≤ ((R+m*N:ℕ):ℤ)) (out : Output F a (↑x+z)) :
    Output F a (↑y+z) := by
  obtain ⟨i,eq⟩ := out
  obtain ⟨j,e⟩ := Form.translate_block inc old (ctrl.inside slope low ms eq radius)
  refine ⟨j,?_⟩
  rw [Form.translate_value e,eq,slope]
  have dx := split_int x s
  have dy := split_int y s
  rw [same] at dx
  linarith only [dx,dy]

theorem Controlled.output_iff (ctrl : Controlled F a R) (slope : F.slope = s)
    (inc : StrictMono a) (low : 2 ≤ m) (ms : m ≤ s) (same : x%s = y%s)
    (old : Match a (R+N) (x/s) (y/s)) (radius : |z| ≤ ((R+m*N:ℕ):ℤ)) :
    Output F a (↑x+z) ↔ Output F a (↑y+z) :=
  ⟨ctrl.transfer slope inc low ms same old.agree radius,
   ctrl.transfer slope inc low ms same.symm old.agree.symm radius⟩

theorem parent_large (low : 2 ≤ m) (ms : m ≤ s) (big : R+N < x/s) :
    R+m*N < x := by
  have e := Nat.mul_lt_mul_of_pos_left big (show 0 < s by omega)
  have v := Nat.le_mul_of_pos_left R (show 0 < s by omega)
  have w := Nat.mul_le_mul_right N ms
  rw [mul_add] at e
  have := Nat.div_add_mod x s
  omega

theorem shrinks (h : Run F G a) (f : Rule F) (g : Rule G)
    (u : Controlled F a R) (v : Controlled G a R)
    (fs : F.slope = s) (gt : G.slope = t)
    (low : 2 ≤ m) (ms : m ≤ s) (mt : m ≤ t) : Shrinks a s t m R := by
  refine ⟨low,ms,mt,?_⟩
  intro N x y ex ey left right
  have l := left
  rcases l with eq|⟨bx,byy,_⟩
  · exact .inl (Nat.ext_div_modEq eq ex)
  have lx := parent_large low ms bx
  have ly := parent_large low ms byy
  refine .inr ⟨lx,ly,?_⟩
  intro z hz
  have := abs_le.mp hz
  rw [← not_iff_not,h.hole f.forward g.forward (by omega),
    h.hole f.forward g.forward (by omega)]
  exact or_congr (u.output_iff fs h.inc low ms ex left hz)
    (v.output_iff gt h.inc low mt ey right hz)

end Greedy.LocalFactors
