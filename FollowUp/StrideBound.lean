module

public import FollowUp.StrideRise

/-!
# Explicit gap bounds from the arithmetic progression of lags
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Stride
open Finset Several Ordered

variable {F Q : Form} {a : ℕ → ℤ} {s N T A w P b d : ℕ} {H K : ℤ}

def factor (Q : Form) (s T A : ℕ) : ℤ := (A:ℤ)*err Q s T (A+1)

def cutoff (Q : Form) (w s T A P b : ℕ) : ℤ :=
  factor Q s T A * length w Q.d (P*b) (depth Q s T*(A+1))

theorem packing_bound (hp : 0<P) (hb : (P:ℤ)*d*K<2^b) (hh : 0<H) :
    (P:ℤ)^(P*b) * (P*(d*(K*H))) < (P+1:ℤ)^(P*b)*H := by
  have k := mul_lt_mul_of_pos_right hb hh
  calc
    _ < (P:ℤ)^(P*b)*(2^b*H) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = 2^b*(P:ℤ)^(P*b)*H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (multiple hp b) hh.le

theorem effective (room : Room F w) (hw : 0<w)
    (unit : Q.slope=1) (f : Focus Q s N) (z : 0<Q.last)
    (c : Certificate Q s N T A)
    (hp : 0<P) (low : ∀ j<Q.d, -(P:ℤ)≤pref Q j)
    (hb : (P:ℤ)*Q.d*factor Q s T A<2^b) (r : Run F Q a) (n : ℕ) :
    diff a n ≤ cutoff Q w s T A P b := by
  let M := depth Q s T*(A+1)
  let H := length w Q.d (P*b) M
  let K := factor Q s T A
  have hh : 0<H := by unfold H length; positivity
  have bigger : 2≤K := by
    have e := err_ge f z T (A+1)
    have v := mul_le_mul_of_nonneg_left e (show 0≤(A:ℤ) by omega)
    have := c.pos
    unfold K factor
    omega
  change diff a n ≤ K*H
  induction n using Nat.strong_induction_on with
  | ind n past =>
    by_contra! high
    let l := n-M
    have right : n≤l+M := by unfold l; omega
    have cap := packing_bound hp hb hh
    have long : H+length w Q.d (P*b) M≤diff a n := by
      change H+H≤_
      linarith [mul_le_mul_of_nonneg_right bigger hh.le]
    have pos := (needed room r unit (f.pos.trans f.short) z
      (by omega : 0<(P:ℤ)) low cap hh past right long).1
    have left : l+M≤n := by unfold l at pos ⊢; omega
    have h : Zone Q a s N T l n H := zone room r unit f z
      (by omega : 0<(P:ℤ)) low cap hh rfl right past
    have up := wins h c left high
    have lt : n-s<n := by have := f.pos; omega
    exact high.not_ge (up.le.trans (past _ lt))

theorem bounded (room : Room F w) (hw : 0<w)
    (unit : Q.slope=1) (f : Focus Q s N) (z : 0<Q.last)
    (c : Certificate Q s N T A) :
    ∃ G : ℤ, ∀ a, Run F Q a → ∀ i, diff a i≤G := by
  obtain ⟨u,_,top⟩ := exists_max_image (range Q.d) (fun j => -pref Q j)
    ⟨s,mem_range.mpr f.short⟩
  let P := (-pref Q u).toNat+1
  let b := ((P:ℤ)*Q.d*factor Q s T A).toNat
  have hb : (P:ℤ)*Q.d*factor Q s T A < 2^b := by
    have t : (b:ℤ)<2^b := by exact_mod_cast Nat.lt_two_pow_self (n:=b)
    apply lt_of_le_of_lt _ t
    unfold b
    omega
  refine ⟨cutoff Q w s T A P b,fun _ => effective room hw unit f z c
    (by unfold P; omega) ?_ hb⟩
  intro j hj
  have h : -pref Q j≤ -pref Q u := top j (mem_range.mpr hj)
  unfold P
  omega

end Greedy.Mixed.Stride
