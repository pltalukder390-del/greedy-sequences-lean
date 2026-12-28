module

public import Conjectures.Index.EigenData
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IntermediateValue

/-! # A real root isolated by integer arithmetic -/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Index

def horner (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => x*horner x i + coeff (i+1)

def P (x : ℝ) : ℝ := horner x 23

def numerator (a b : ℤ) : ℕ → ℤ
  | 0 => 1
  | i+1 => a*numerator a b i + coeff (i+1)*b^(i+1)

theorem integral {x : ℝ} {a b : ℤ} (hx : x*b=a) (i : ℕ) :
    (numerator a b i : ℝ) = horner x i * (b:ℝ)^i := by
  induction i with
  | zero => simp [numerator,horner]
  | succ i ih =>
    rw [numerator,horner]
    push_cast
    rw [ih,← hx,pow_succ]
    ring

theorem continuous_P : Continuous P := by
  have aux (i : ℕ) : Continuous (fun x => horner x i) := by
    induction i with
    | zero => exact continuous_const
    | succ i ih => exact (continuous_id.mul ih).add continuous_const
  exact aux 23

noncomputable def leftEnd : ℝ := 1781668504740113 / 1000000000000000
noncomputable def rightEnd : ℝ := 1781668504740114 / 1000000000000000

theorem endpoints : P leftEnd < 0 ∧ 0 < P rightEnd := by
  have h₁ : numerator 1781668504740113 1000000000000000 23 < 0 := by decide +kernel
  have h₂ : 0 < numerator 1781668504740114 1000000000000000 23 := by decide +kernel
  have hl := integral (x := leftEnd) (a := 1781668504740113) (b := 1000000000000000)
    (by norm_num [leftEnd]) 23
  have hr := integral (x := rightEnd) (a := 1781668504740114) (b := 1000000000000000)
    (by norm_num [rightEnd]) 23
  have pos : 0 < ((↑(1000000000000000:ℤ):ℝ)^23) := by positivity
  constructor
  · apply lt_of_mul_lt_mul_right _ pos.le
    unfold P
    rw [← hl,zero_mul]
    exact_mod_cast h₁
  · apply lt_of_mul_lt_mul_right _ pos.le
    unfold P
    rw [← hr,zero_mul]
    exact_mod_cast h₂

structure Root (x : ℝ) : Prop where
  lo : leftEnd < x
  hi : x < rightEnd
  zero : P x = 0

theorem root_exists : ∃ x : ℝ, Root x := by
  have lt : leftEnd ≤ rightEnd := by norm_num [leftEnd,rightEnd]
  obtain ⟨hl,hr⟩ := endpoints
  obtain ⟨x,⟨lx,ux⟩,e⟩ := intermediate_value_Icc lt continuous_P.continuousOn
    (show (0:ℝ) ∈ Set.Icc (P leftEnd) (P rightEnd) from ⟨hl.le,hr.le⟩)
  refine ⟨x,lt_of_le_of_ne lx ?_,lt_of_le_of_ne ux ?_,e⟩
  · rintro rfl; exact hl.ne e
  · rintro rfl; exact hr.ne e.symm

variable {x : ℝ}

theorem Root.bounds (p : Root x) : (7:ℝ)/4 ≤ x ∧ x ≤ 2 := by
  have hl := p.lo
  have hr := p.hi
  unfold leftEnd at hl
  unfold rightEnd at hr
  constructor <;> linarith

theorem Root.sixth (p : Root x) : x^6 < 2^5 := by
  have hx : 0 ≤ x := by linarith [p.bounds.1]
  exact (pow_le_pow_left₀ hx p.hi.le 6).trans_lt (by norm_num [rightEnd])

end Greedy.Index
