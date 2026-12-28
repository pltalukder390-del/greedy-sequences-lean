module

public import Conjectures.Jump.Count

/-!
# Lower density 1/2 and upper density 8/13

The usual definitions are written with integer cross-products. For
q,k,x > 0, k*(q*C(x)-p*x) ≤ x means C(x)/x ≤ p/q + 1/(k*q).
Taking every positive integer k gives a cofinal family of tolerances.
This avoids any real-arithmetic or floating-point dependencies.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Jump

def LowerDensity (a : ℕ → ℤ) (p q : ℤ) : Prop :=
  0 < q ∧
  (∀ k : ℤ, 0 < k → ∃ N : ℤ, ∀ x ≥ N, k*(p*x-q*count a x) ≤ x) ∧
  ∀ k : ℤ, 0 < k → ∀ N : ℤ, ∃ x ≥ N, k*(q*count a x-p*x) ≤ x

def UpperDensity (a : ℕ → ℤ) (p q : ℤ) : Prop :=
  0 < q ∧
  (∀ k : ℤ, 0 < k → ∃ N : ℤ, ∀ x ≥ N, k*(q*count a x-p*x) ≤ x) ∧
  ∀ k : ℤ, 0 < k → ∀ N : ℤ, ∃ x ≥ N, k*(p*x-q*count a x) ≤ x

theorem square_lower (r : ℕ) : ((r:ℤ)+1)*((r:ℤ)+1) ≤ 4^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ,Nat.cast_succ]
    refine (Int.mul_self_le_mul_self (by omega)
      (show (r:ℤ)+1+1 ≤ 2*(r+1) by omega)).trans ?_
    linarith

private theorem absorb {k x e : ℤ} {r : ℕ} (hk : 0 < k)
    (h1 : (250*k)*(250*k) ≤ x) (h2 : 4^r ≤ x)
    (he : e ≤ 250*((r:ℤ)+1)) : k*e ≤ x := by
  have le := mul_le_mul_of_nonneg_left he hk.le
  rw [← mul_assoc,mul_comm k 250] at le
  refine le.trans ?_
  rcases le_total (250*k) ((r:ℤ)+1) with hlo|hhi
  · exact (mul_le_mul_of_nonneg_right hlo (by omega)).trans ((square_lower r).trans h2)
  · exact (mul_le_mul_of_nonneg_left hhi (by omega)).trans h1

variable {a : ℕ → ℤ}

theorem lower_density (h : form.Run a) : LowerDensity a 1 2 := by
  refine ⟨by decide,?_,?_⟩
  · intro k hk
    refine ⟨(250*k)*(250*k)+64,fun x hx => ?_⟩
    have hq : 0 ≤ (250*k)*(250*k) := by positivity
    obtain ⟨r,hr,hlo,_⟩ := estimates h (show 64 ≤ x by omega)
    exact absorb hk (by omega) hr (by omega)
  · intro k hk N
    let r := N.toNat + ((250*k)*(250*k)).toNat
    have hr : N ≤ (r:ℤ)+1 ∧ (250*k)*(250*k) ≤ (r:ℤ)+1 := by unfold r; omega
    obtain ⟨x,_,hx,_,he,_⟩ := witnesses h r
    have := pow_lower r
    exact ⟨x,by omega,absorb hk (by omega) hx (by omega)⟩

theorem upper_density (h : form.Run a) : UpperDensity a 8 13 := by
  refine ⟨by decide,?_,?_⟩
  · intro k hk
    refine ⟨(250*k)*(250*k)+64,fun x hx => ?_⟩
    have hq : 0 ≤ (250*k)*(250*k) := by positivity
    obtain ⟨r,hr,_,hhi⟩ := estimates h (show 64 ≤ x by omega)
    exact absorb hk (by omega) hr (by omega)
  · intro k hk N
    obtain ⟨_,x,_,hx,_,he⟩ := witnesses h N.toNat
    have := pow_lower N.toNat
    refine ⟨x,by omega,?_⟩
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hk.le (by omega)) (by omega)

/-- Explicit separation of two tails. The counting ratios fail even the
Cauchy criterion, with a difference larger than 1/20 arbitrarily far out. -/
theorem no_density (h : form.Run a) (N : ℤ) :
    ∃ x ≥ N, ∃ y ≥ N, 0 < x ∧ 0 < y ∧ 20*count a x < 11*x ∧ 3*y < 5*count a y := by
  obtain ⟨x,y,hx,hy,he,hf⟩ := witnesses h (N.toNat+5)
  have hp := pow_lower N.toNat
  rw [pow_add] at hx hy
  norm_num at hx hy
  exact ⟨x,by omega,y,by omega,by omega,by omega,by omega,by omega⟩

theorem densities (h : form.Run a) : LowerDensity a 1 2 ∧ UpperDensity a 8 13 :=
  ⟨lower_density h,upper_density h⟩

end Greedy.Jump
