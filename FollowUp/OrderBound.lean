module

public import FollowUp.OrderChain

/-!
# Explicit parameters for the ordered prefix test
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Ordered
open Finset Several

def limit (w d P A b : ℕ) : ℤ :=
  (A:ℤ)^(A+1)*length w d (P*b) (d*(A+1))

variable {F Q : Form} {a : ℕ → ℤ} {w d P D A b : ℕ} {H : ℤ}

theorem stretch (hp : 0<P) (hb : P*d*A^(A+1)<2^b) (hh : 0<H) :
    (P:ℤ)^(P*b) * (P*(d*((A:ℤ)^(A+1)*H))) < (P+1:ℤ)^(P*b)*H := by
  have e : (P:ℤ)*d*(A:ℤ)^(A+1)<2^b := by exact_mod_cast hb
  have k := mul_lt_mul_of_pos_right e hh
  calc
    _ < (P:ℤ)^(P*b)*(2^b*H) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = 2^b*(P:ℤ)^(P*b)*H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (multiple hp b) hh.le

theorem effective (room : Room F w) (hw : 0<w) (r : Run F Q a)
    (unit : Q.slope=1) (wide : 0<Q.d) (z : 0<Q.last)
    (c : Criterion Q D) (aa : 2≤A) (size : (D:ℤ)*(mass Q+Q.last)≤A)
    (hp : 0<P) (low : ∀ j<Q.d, -(P:ℤ)≤pref Q j)
    (hb : P*Q.d*A^(A+1)<2^b) (n : ℕ) :
    diff a n≤limit w Q.d P A b := by
  have hh : 0<length w Q.d (P*b) (Q.d*(A+1)) := by unfold length; positivity
  exact capped room r unit wide z (by omega : 0<(P:ℤ)) low (stretch hp hb hh)
    hh c aa size rfl rfl n

theorem bounded (room : Room F w) (hw : 0<w)
    (unit : Q.slope=1) (wide : 0<Q.d) (z : 0<Q.last) (c : Criterion Q D) :
    ∃ G : ℤ, ∀ a, Run F Q a → ∀ i, diff a i≤G := by
  obtain ⟨u,_,top⟩ := exists_max_image (range Q.d) (fun j => -pref Q j)
    ⟨0,mem_range.mpr wide⟩
  let P := (-pref Q u).toNat+1
  let A := ((D:ℤ)*(mass Q+Q.last)).toNat+2
  let b := P*Q.d*A^(A+1)
  refine ⟨limit w Q.d P A b, fun _ r => effective room hw r unit wide z c
    (by unfold A; omega) (by unfold A; omega) (by unfold P; omega) ?_ Nat.lt_two_pow_self⟩
  intro j hj
  have h : -pref Q j≤ -pref Q u := top j (mem_range.mpr hj)
  unfold P
  omega

theorem joint (fp : Positive F) (unit : Q.slope=1) (wide : 0<Q.d)
    (z : 1<Q.last) (c : Criterion Q D) :
    (∃! a, Run F Q a) ∧ ∃ G : ℤ, ∀ a, Run F Q a → ∀ i, diff a i≤G :=
  ⟨unique_survival (positive_room fp) z.ne',
   bounded (positive_room fp) (by decide) unit wide (by omega) c⟩

end Greedy.Mixed.Ordered
