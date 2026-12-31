module

public import FollowUp.StrideBound

/-!
# Eliminating the choice of how much past to retain
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

def reduced (Q : Form) (s N T : ℕ) (t : ℝ) :=
  (Q.last:ℝ)+poly Q s T t-(N:ℝ)*t

/-- The rational tail has been cleared. -/
def profile (Q : Form) (s N : ℕ) (t : ℝ) :=
  (1-t)*reduced Q s N Q.d t+t^(Q.d+2)

variable {Q : Form} {s N T A : ℕ} {t : ℝ}

theorem outside (f : Focus Q s N) (ht : Q.d≤T) : fee Q s T=1 := by
  have lo : 1≤s := f.pos
  have up : T+2≤s*(T+2) := by simpa using Nat.mul_le_mul_right (T+2) lo
  rw [fee,coef,ite_eq_right (by omega : ¬s*(T+2)<Q.d),sub_zero]

theorem extend (f : Focus Q s N) (ht : Q.d≤T) (t : ℝ) :
    reduced Q s N (T+1) t=reduced Q s N T t+t^(T+2) := by
  rw [reduced,reduced,poly,poly,sum_range_succ,outside f ht]
  push_cast
  ring

theorem tails (f : Focus Q s N) (ht : Q.d≤T) (t : ℝ) :
    profile Q s N t=(1-t)*reduced Q s N T t+t^(T+2) := by
  induction T, ht using Nat.le_induction with
  | base => rfl
  | succ T ht ih =>
    rw [ih,extend f ht,show T+1+2=T+2+1 by omega,pow_succ t (T+2)]
    ring

theorem poly_nn (f : Focus Q s N) (T : ℕ) (ht : 0≤t) : 0≤poly Q s T t := by
  apply sum_nonneg
  intro j _
  exact mul_nonneg (by exact_mod_cast f.fee_nonneg j) (pow_nonneg ht _)

theorem tail_bound (f : Focus Q s N) (ht : 0≤t) (hu : t≤1) (k : ℕ) :
    (Q.last:ℝ) - N*t + (k:ℝ)*t^(Q.d+k+2) ≤ reduced Q s N (Q.d+k) t := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,reduced]
    linarith [poly_nn f Q.d ht]
  | succ k ih =>
    rw [← Nat.add_assoc,extend f (by omega),Nat.cast_succ]
    have u : t^(Q.d+k+1+2)≤t^(Q.d+k+2) := by
      rw [show Q.d+k+1+2=Q.d+k+2+1 by omega,pow_succ t (Q.d+k+2)]
      exact mul_le_of_le_one_right (pow_nonneg ht _) hu
    linarith [mul_le_mul_of_nonneg_left u (show 0≤(k:ℝ) by positivity)]

structure PositiveProfile (Q : Form) (s N D : ℕ) : Prop where
  pos : 0<D
  lower : ∀ t : ℝ, 0≤t → t≤1 → 1≤D*profile Q s N t

variable {D : ℕ}

theorem truncate (f : Focus Q s N) (z : 0<Q.last)
    (h : PositiveProfile Q s N D) (ht : 0≤t) (hu : t≤1) :
    1≤2*(D:ℝ)*reduced Q s N (Q.d+2*D*N) t := by
  let k := 2*D*N
  have dr : (1:ℝ)≤D := by exact_mod_cast (show 1≤D from h.pos)
  have zr : (1:ℝ)≤Q.last := by exact_mod_cast (show 1≤Q.last by omega)
  have lo := h.lower t ht hu
  rw [tails f (show Q.d≤Q.d+k by omega)] at lo
  change 1≤2*(D:ℝ)*reduced Q s N (Q.d+k) t
  by_cases high : 1≤2*(D:ℝ)*t^(Q.d+k+2)
  · have b := tail_bound f ht hu k
    have e : (k:ℝ)=2*D*N := by unfold k; push_cast; rfl
    rw [e] at b
    have nn : 0≤(N:ℝ) := by positivity
    have low : 1≤reduced Q s N (Q.d+k) t := by
      linarith [mul_le_mul_of_nonneg_right high nn,mul_le_mul_of_nonneg_left hu nn]
    exact one_le_mul_of_one_le_of_one_le (by linarith) low
  have d0 : 0<(D:ℝ) := by linarith
  have p : 0<reduced Q s N (Q.d+k) t := by
    by_contra! hbad
    have u := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hbad
    linarith [mul_nonpos_of_nonneg_of_nonpos d0.le u]
  linarith [mul_nonneg d0.le (mul_nonneg ht p.le)]

theorem make (f : Focus Q s N) (z : 0<Q.last)
    (h : PositiveProfile Q s N D) :
    Certificate Q s N (Q.d+2*D*N) (2*D*N) := by
  have pos : 0<2*D*N := by have := h.pos; have := f.gain; positivity
  refine ⟨pos,?_⟩
  intro q hq
  have p : 0<((2*D*N:ℕ):ℝ) := by exact_mod_cast pos
  have hu : (q:ℝ)/(2*D*N:ℕ)≤1 := by rw [div_le_iff₀ p,one_mul]; exact_mod_cast hq
  have t := truncate f z h (by positivity) hu
  rw [reduced] at t
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2*D by have := h.pos; positivity)
  have v : (2*(D:ℝ))*N=((2*D*N:ℕ):ℝ) := by push_cast; rfl
  rw [← mul_assoc,v,mul_div_cancel₀ _ p.ne']
  have r : 2*(D:ℝ)*N*((q:ℝ)/(2*D*N:ℕ))=q := by rw [v,mul_div_cancel₀ _ p.ne']
  linarith

end Greedy.Mixed.Stride
