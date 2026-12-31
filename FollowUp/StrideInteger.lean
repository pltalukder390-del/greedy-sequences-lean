module

public import FollowUp.StridePass

/-!
# Integer verification of the ratio mesh
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

def checkAt (Q : Form) (s N T A q : ℕ) : Prop :=
  (N:ℤ)*(q+1)*(A:ℤ)^T ≤ Q.last*(A:ℤ)^(T+1) +
    ∑ j ∈ range T, fee Q s j*(q:ℤ)^(j+2)*(A:ℤ)^(T-1-j)

def test (Q : Form) (s N T A : ℕ) : Prop :=
  0<A ∧ ∀ q≤A, checkAt Q s N T A q

instance (Q : Form) (s N T A : ℕ) : Decidable (test Q s N T A) := by
  unfold test checkAt
  infer_instance

variable {Q : Form} {s N T A : ℕ}

theorem scaled (Q : Form) (s q T : ℕ) (h : 0<A) :
    poly Q s T ((q:ℝ)/A)*(A:ℝ)^(T+1)=
    ∑ j ∈ range T, (fee Q s j:ℝ)*(q:ℝ)^(j+2)*(A:ℝ)^(T-1-j) := by
  have a : 0<(A:ℝ) := by exact_mod_cast h
  rw [poly,sum_mul]
  refine sum_congr rfl ?_
  intro j hj
  have e : (A:ℝ)^(T+1)=(A:ℝ)^(j+2)*A^(T-1-j) := by
    rw [← pow_add,show j+2+(T-1-j)=T+1 by have := mem_range.mp hj; omega]
  rw [e,div_pow,← mul_assoc,mul_assoc _ (_/_) _,div_mul_cancel₀ _ (by positivity)]

theorem test_iff : test Q s N T A ↔ Certificate Q s N T A := by
  have aux (h : 0<A) (q : ℕ) : checkAt Q s N T A q ↔
      (N:ℝ)*(((q:ℝ)+1)/A) ≤ (Q.last:ℝ)+poly Q s T ((q:ℝ)/A) := by
    have a : 0<(A:ℝ) := by exact_mod_cast h
    have e : (N:ℝ)*(((q:ℝ)+1)/A)*(A:ℝ)^(T+1)=N*((q:ℝ)+1)*(A:ℝ)^T := by
      rw [pow_succ',← mul_assoc,mul_assoc _ (_/_) _,div_mul_cancel₀ _ a.ne']
    rw [← mul_le_mul_iff_left₀ (show (0:ℝ)<(A:ℝ)^(T+1) by positivity),e,add_mul,
      scaled Q s q T h]
    unfold checkAt
    exact_mod_cast Iff.rfl
  exact ⟨fun h => ⟨h.1,fun q hq => (aux h.1 q).mp (h.2 q hq)⟩,
    fun h => ⟨h.pos,fun q hq => (aux h.pos q).mpr (h.bound q hq)⟩⟩

theorem finite_iff (f : Focus Q s N) (z : 0<Q.last) :
    Pass Q s N ↔ ∃ T A, test Q s N T A := by
  simp only [test_iff,equivalent f z]

end Greedy.Mixed.Stride
