module

public import FollowUp.StrideGreedy
public import Mathlib.Analysis.Real.Sqrt

/-!
# When a depressed cubic stays positive on a left ray
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

def down (D W v : ℝ) := W+3*D*v-v^3

def gate (D W u : ℝ) : Prop :=
  D≤0 ∨ (u≤0 ∧ D≤u^2) ∨ (0<W ∧ 4*D^3<W^2)

variable {D W u v : ℝ}

theorem descent (endpos : 0<down D W u) (le : v≤u)
    (h : 3*D≤u^2+u*v+v^2) : 0<down D W v := by
  unfold down at *
  linarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr h)]

theorem ray_pos (endpos : 0<down D W u) (g : gate D W u) (le : v≤u) :
    0<down D W v := by
  rcases g with a|⟨b,c⟩|⟨b,c⟩
  · apply descent endpos le
    linarith [sq_nonneg u,sq_nonneg v,sq_nonneg (u+v)]
  · apply descent endpos le
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr le) b,sq_nonneg (u-v)]
  by_cases non : D≤0
  · apply descent endpos le
    linarith [sq_nonneg u,sq_nonneg v,sq_nonneg (u+v)]
  let s := Real.sqrt D
  have ss : s^2=D := Real.sq_sqrt (le_of_not_ge non)
  have s0 : 0≤s := Real.sqrt_nonneg _
  have more : 2*s^3<W := by
    by_contra! bad
    have h : (2*s^3)^2=4*D^3 := by rw [← ss]; ring
    linarith [pow_le_pow_left₀ b.le bad 2]
  rcases le_total v (2*s) with low|high
  · unfold down
    rw [← ss]
    linarith [mul_nonneg (sub_nonneg.mpr low) (sq_nonneg (v+s))]
  apply descent endpos le
  have v0 : 0≤v := by linarith
  linarith [pow_le_pow_left₀ (show 0≤2*s by positivity) high 2,
    mul_nonneg (v0.trans le) v0,sq_nonneg u]

theorem ray_gate (h : ∀ v≤u, 0<down D W v) : gate D W u := by
  unfold gate
  by_cases non : D≤0
  · exact Or.inl non
  right
  let s := Real.sqrt D
  have ss : s^2=D := Real.sq_sqrt (le_of_not_ge non)
  have s0 : 0≤s := Real.sqrt_nonneg _
  rcases le_total u (-s) with low|high
  · left
    refine ⟨by linarith,?_⟩
    linarith [pow_le_pow_left₀ s0 (show s≤ -u by linarith) 2]
  right
  have b := h (-s) high
  rw [down,← ss] at b
  have v : 2*s^3<W := by linarith
  have y : 0≤2*s^3 := by positivity
  have w : (2*s^3)^2=4*D^3 := by rw [← ss]; ring
  have z := mul_pos (sub_pos.mpr v) (show 0<W+2*s^3 by linarith)
  exact ⟨y.trans_lt v,by linarith⟩

def tri (z p b t : ℝ) := z-(z+b)*t+(1+b+p)*t^2-p*t^3
def C (p b : ℝ) := 1+b+p
def disc (z p b : ℝ) := C p b ^ 2-3*p*(z+b)
def mid (z p b : ℝ) := 27*p^2*z-9*p*C p b*(z+b)+2*C p b^3

variable {z p b : ℝ}

theorem change_var (z p b t : ℝ) :
    down (disc z p b) (mid z p b) (3*p*t-C p b) = 27*p^2*tri z p b t := by
  unfold down tri disc mid C
  ring

theorem tri_pos (hz : 0<z) (hp : 0<p) (hb : 0≤b) :
    (∀ t : ℝ, 0≤t → t≤1 → 0<tri z p b t) ↔
    gate (disc z p b) (mid z p b) (3*p-C p b) := by
  have h : 0<27*p^2 := by positivity
  constructor
  · intro good
    apply ray_gate
    intro v hv
    let t := (v+C p b)/(3*p)
    have e : 3*p*t-C p b=v := by
      unfold t
      rw [mul_div_cancel₀ _ (show 3*p≠0 by positivity)]
      ring
    have hi : t≤1 := by
      apply (div_le_iff₀ (show 0<3*p by positivity)).mpr
      linarith
    have r : 0<tri z p b t := by
      rcases le_total 0 t with ht|ht
      · exact good _ ht hi
      unfold tri
      have a : 0<1+b+p := by linarith
      have c : t^3≤0 := by linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) ht]
      linarith [mul_nonpos_of_nonneg_of_nonpos (add_nonneg hz.le hb) ht,
        mul_nonneg a.le (sq_nonneg t),mul_nonpos_of_nonneg_of_nonpos hp.le c]
    rw [← e,change_var]
    exact mul_pos h r
  intro g t _ ht
  have e := change_var z p b 1
  rw [mul_one,show tri z p b 1=1 by unfold tri; ring,mul_one] at e
  have endpos : 0<down (disc z p b) (mid z p b) (3*p-C p b) := e.symm ▸ h
  have le : 3*p*t-C p b≤3*p-C p b := by linarith [mul_le_mul_of_nonneg_left ht hp.le]
  have v := ray_pos endpos g le
  rw [change_var] at v
  exact pos_of_mul_pos_right v h.le

end Greedy.Mixed.Stride
