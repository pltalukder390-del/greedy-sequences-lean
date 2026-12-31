module

public import FollowUp.DriftGrowth

/-!
# Pigeonholing a bounded integer error along powers
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

variable {s r : ℕ} {p q C : ℤ} {D : ℕ → ℤ}

/-- A bounded integer function with a finite coloring of aligned blocks
repeats on two distinct power subsequences. -/
theorem repeat_bounded (col : Colored r D) {B : ℤ} (bd : ∀ n, |D n|≤B) :
    ∃ n m : ℕ, n<m ∧ ∀ x, D (r^n*x)=D (r^m*x) := by
  classical
  obtain ⟨σ,fs,key,good⟩ := col
  let : Finite σ := fs
  let : Fintype σ := Fintype.ofFinite _
  let : Fintype (σ → ↥(Icc (-2*B) (2*B))) := inferInstance
  let rep (w : σ) := if u : ∃ t, key t=w then u.choose else 0
  have same (t : ℕ) : key (rep (key t))=key t := by
    have u : ∃ v, key v=key t := ⟨t,rfl⟩
    unfold rep
    rw [dite_eq_left u]
    exact u.choose_spec
  have mem (t x : ℕ) : block D t x∈Icc (-2*B) (2*B) := by
    have a := abs_le.mp (bd ((t+1)*x))
    have b := abs_le.mp (bd (t*x))
    rw [mem_Icc,block]
    constructor <;> omega
  let pairs (n : ℕ) (c : σ) : ↥(Icc (-2*B) (2*B)) := ⟨_,mem (rep c) (r^n)⟩
  obtain ⟨n,m,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite pairs
  have ordered : ∃ i j, i<j ∧ pairs i=pairs j := by
    rcases lt_or_gt_of_ne ne with a|a
    · exact ⟨n,m,a,eq⟩
    exact ⟨m,n,a,eq.symm⟩
  obtain ⟨i,j,lt,e⟩ := ordered
  refine ⟨i,j,lt,?_⟩
  intro x
  induction x with
  | zero => simp
  | succ t ih =>
    have u : block D t (r^i)=block D t (r^j) := by
      rw [← good _ _ (same t) i,← good _ _ (same t) j]
      exact congrArg Subtype.val (congrFun e (key t))
    unfold block at u
    rw [mul_comm (t+1),mul_comm t,mul_comm (t+1),mul_comm t] at u
    omega

theorem integral_growth {A B : ℤ} {F : ℕ → ℕ} (ab : IsCoprime B A) (big : 2≤B)
    (eq : ∀ x, B*D (F x)=A*D x) (x : ℕ) : D x=0 := by
  have div (n : ℕ) (u : ℕ) : B^n ∣ D u := by
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      apply ab.pow_left.dvd_of_dvd_mul_left
      rw [← eq,pow_succ']
      exact mul_dvd_mul_left B (ih (F u))
  let k := (D x).natAbs
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (div k x)
  rw [Int.natAbs_pow]
  exact (Nat.lt_two_pow_self (n:=k)).trans_le (Nat.pow_le_pow_left (by omega) _)

end Greedy.Drift
