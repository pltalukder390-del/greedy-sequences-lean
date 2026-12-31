module

public import FollowUp.PhaseCeiling
public import FollowUp.PhaseTail

/-!
# Explicit upper and lower estimates, uniform in the parameter
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}
variable (r : Run (P L h) Q a)
include r

theorem start_ceiling (e : j≤12) : height L a j≤36*(L:ℤ) := by
  rcases (show j<2 ∨ j=12 ∨ (2≤j ∧ j<12) by omega) with p|p|⟨p,q⟩
  · have := b_low r j
    have := mul_le_mul_of_nonneg_left (show (j:ℤ)≤1 by omega)
      (show (0:ℤ)≤20*L-3 by omega)
    unfold height; omega
  · rw [p]
    have f := (at_25 r).2
    have v := r.inc (show 12<12+1 by omega)
    have u := mul_le_mul_of_nonneg_left
      (show 51≤a 12+a (12+1) by omega) (Int.natCast_nonneg L)
    rw [height,b]
    push_cast
    linarith only [u]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le p
  have l : u<initWord.length := by change u<10; omega
  have z := mul_le_mul_of_nonneg_left (upper_tables.1 u l) (Int.natCast_nonneg L)
  rw [height,b,pair_trace (seed_trace r) l,(initial r).2.2]
  unfold seedCoeff at z
  push_cast
  linarith only [z,Int.natCast_nonneg u]

theorem passed (lo : entry L a i≤j) : 10*(L:ℤ)*a i≤a j := by
  have e := (arrive r i).2.1
  have := r.inc.monotone lo
  have gap := r.inc (show i<i+1 by omega)
  have w := mul_le_mul_of_nonneg_left (show a i+1≤a (i+1) by omega)
    (Int.natCast_nonneg L)
  unfold mark b at e
  split at e <;> linarith

theorem upper_step (j : ℕ) :
    height L a j≤36*(L:ℤ) ∨
      ∃ i, 10*(L:ℤ)*a i≤a j ∧ 2*height L a j≤3*height L a i+132*L := by
  by_cases p : j≤12
  · exact Or.inl (start_ceiling r p)
  obtain ⟨i,l,u⟩ := block r (by omega : 12≤j)
  by_cases w : entry L a i≤j
  · exact Or.inr ⟨i,passed r w,event_ceiling r w u⟩
  have q := idle_ceiling r l (le_of_not_ge w)
  cases i with
  | zero =>
    rw [opening] at q
    exact Or.inl (q.trans (start_ceiling r le_rfl))
  | succ i =>
    rw [opening] at q l
    have le : entry L a i≤lastIdx L a i := Nat.le_add_right _ _
    have := exit_ceiling r i
    exact Or.inr ⟨i,passed r (le.trans l),by omega⟩

theorem ceiling_scale (m : ℕ) (small : a j≤8*(10*(L:ℤ))^m) :
    2^m*(height L a j+132*(L:ℤ))≤3^m*(168*(L:ℤ)) := by
  induction m generalizing j with
  | zero =>
    have := (at_25 r).2
    rw [pow_zero,mul_one] at small
    have lp : j≤12 := r.inc.le_iff_le.mp (by omega)
    have := start_ceiling r lp
    simp only [pow_zero,one_mul]
    omega
  | succ m ih =>
    rcases upper_step r j with low|⟨i,ge,eq⟩
    · exact (mul_le_mul_of_nonneg_left (show height L a j+132*(L:ℤ)≤168*L by omega)
        (by positivity : (0:ℤ)≤2^(m+1))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by decide) (by decide) _) (by positivity))
    have bound : a i≤8*(10*(L:ℤ))^m := by
      apply le_of_mul_le_mul_left _ (show 0<10*(L:ℤ) by omega)
      rw [pow_succ] at small
      linarith only [ge,small]
    have e := mul_le_mul_of_nonneg_left eq (show 0≤(2:ℤ)^m by positivity)
    rw [pow_succ,pow_succ]
    linarith only [e,ih bound]

end Greedy.Switch.Phase
