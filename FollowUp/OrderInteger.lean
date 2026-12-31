module

public import FollowUp.OrderGrid

/-!
# The mesh test in integer arithmetic
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Ordered
open Finset Several

/-- Numerator with denominator n^j. -/
def score (Q : Form) (u n : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => n*score Q u n j + u*max (pref Q j*(n:ℤ)^j-score Q u n j) 0

def numerator (Q : Form) (i n : ℕ) : ℤ :=
  (Q.last*i+((n:ℤ)-i))*(n:ℤ)^(Q.d-1)-((n:ℤ)-i)*score Q (i+1) n (Q.d-1)

def test (Q : Form) (n D : ℕ) : Prop :=
  0<D ∧ 0<n ∧ ∀ i<n, (n:ℤ)^(Q.d-1+1) ≤ D*numerator Q i n

instance (Q : Form) (n D : ℕ) : Decidable (test Q n D) := by
  unfold test
  infer_instance

variable {Q : Form} {n D : ℕ}

theorem score_eq (Q : Form) (hn : 0<n) (u j : ℕ) :
    (score Q u n j:ℝ) = (n:ℝ)^j*env Q ((u:ℝ)/n) j := by
  have h : (0:ℝ)<n := by exact_mod_cast hn
  induction j with
  | zero => simp [score,env]
  | succ j ih =>
    rw [score,env]
    push_cast
    rw [ih]
    have e : (pref Q j:ℝ)*(n:ℝ)^j-(n:ℝ)^j*env Q ((u:ℝ)/n) j =
        (n:ℝ)^j*((pref Q j:ℝ)-env Q ((u:ℝ)/n) j) := by ring
    have a := mul_max_of_nonneg ((pref Q j:ℝ)-env Q ((u:ℝ)/n) j) 0 (pow_nonneg h.le j)
    rw [mul_zero] at a
    rw [e,← a,pow_succ]
    field_simp

theorem numerator_eq (Q : Form) (i : ℕ) (hn : 0<n) :
    (numerator Q i n:ℝ) = (n:ℝ)^(Q.d-1+1)*floorOn Q ((i:ℝ)/n) (((i:ℝ)+1)/n) := by
  have h : (0:ℝ)<n := by exact_mod_cast hn
  rw [numerator,floorOn]
  push_cast
  rw [score_eq Q hn,Nat.cast_succ,pow_succ]
  field_simp

theorem mesh_iff : test Q n D ↔ Mesh Q n D := by
  have aux (hn : 0<n) (i : ℕ) :
      (n:ℤ)^(Q.d-1+1) ≤ D*numerator Q i n ↔
      1≤D*floorOn Q ((i:ℝ)/n) (((i:ℝ)+1)/n) := by
    rw [← mul_le_mul_iff_right₀ (show (0:ℝ)<(n:ℝ)^(Q.d-1+1) by positivity),
      mul_one,mul_left_comm,← numerator_eq _ _ hn]
    exact_mod_cast Iff.rfl
  exact ⟨fun h => ⟨h.1,h.2.1,fun i hi => (aux h.2.1 i).mp (h.2.2 i hi)⟩,
    fun h => ⟨h.scale,h.grid,fun i hi => (aux h.grid i).mpr (h.gap i hi)⟩⟩

theorem verified (z : 0<Q.last) (proof : test Q n D) : Criterion Q D :=
  sound z (mesh_iff.mp proof)

theorem test_iff (z : 0<Q.last) :
    (∃ n D, test Q n D) ↔ ∃ D, Criterion Q D := by
  constructor
  · rintro ⟨_,D,h⟩
    exact ⟨D,verified z h⟩
  rintro ⟨D,c⟩
  let n := (2*(D:ℤ)*mass Q).toNat+1
  exact ⟨n,2*D,mesh_iff.mpr (necessary c (by unfold n; omega) (by unfold n; omega))⟩

end Greedy.Mixed.Ordered
