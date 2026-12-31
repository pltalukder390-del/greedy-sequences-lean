module

public import FollowUp.SaturationSlide

/-!
# Consecutive input windows along a saturated row of marks
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

def Bridge (F : Form) (h : ℕ) : Prop :=
  ∀ j < F.d, ∃ l ≤ j, 0 < F.c l ∧ j < l+h

def Ready (F : Form) (M N : ℤ) : Prop :=
  M+F.slope-1 ≤ N ∧ ∃ h : ℕ, Bridge F h ∧ ((h:ℤ)+1)*F.slope ≤ N

def offset (F : Form) : ℤ := F.value (fun i => (i:ℤ)) 0

variable {F : Form} {L : List Form} {a : ℕ → ℤ} {x y z M N : ℤ} {i j k h : ℕ}

theorem bridge_all (p : Positive F) : Bridge F F.d :=
  fun j l => ⟨0,Nat.zero_le _,p.first,by omega⟩

theorem bridge_one (p : ∀ j < F.d, 0 < F.c j) : Bridge F 1 :=
  fun j l => ⟨j,le_rfl,p _ l,by omega⟩

theorem value_on_run (F : Form) (a : ℕ → ℤ) (k : ℕ)
    (r : ∀ j ≤ F.d, a (k+j) = a k+j) :
    F.value a k = offset F + F.slope*a k := by
  have e : (∑ j ∈ range F.d, F.c j * a (k+j)) =
      ∑ j ∈ range F.d, F.c j * (a k+j) :=
    sum_congr rfl fun j hj => by rw [r j (mem_range.mp hj).le]
  unfold offset Form.value Form.trial Form.slope
  rw [r _ le_rfl,e]
  simp only [Nat.zero_add,mul_add,sum_add_distrib,← sum_mul]
  ring

theorem Critical.row (c : Critical L M) (inc : StrictMono a)
    (w : Covered L a x y) (f : F ∈ L) (long : M+F.slope-1 ≤ y-x)
    (lo : x ≤ F.value a k) (hi : F.value a k+j*F.slope < y) :
    F.value a (k+j) = F.value a k+j*F.slope := by
  induction j with
  | zero => simp
  | succ j ih =>
    have s := (c.rules F f).1.large
    have t : 0 ≤ (j:ℤ)*F.slope := mul_nonneg (by omega) (by omega)
    rw [Nat.cast_succ,add_mul,one_mul] at hi ⊢
    have e := ih (by omega)
    rw [← Nat.add_assoc,(c.advance inc w f long (i := k+j) (by omega) (by omega)).1]
    omega

theorem bridged_run (p : Positive F) (inc : StrictMono a) (b : Bridge F h)
    (r : ∀ j ≤ h, F.value a (k+j) = F.value a k+j*F.slope) :
    ∀ j ≤ F.d, a (k+j) = a k+j := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨l,t,q,u⟩ := b j (by omega)
    let v := j-l
    have vt : v+1 ≤ h := by unfold v; omega
    have lt : l < F.d := by omega
    have e : F.value a (k+v+1) = F.value a (k+v)+F.slope := by
      rw [Nat.add_assoc,r _ vt,r v (by omega),Nat.cast_succ,add_mul,one_mul,add_assoc]
    have step := (tight_step p inc e).2 l lt q
    have eq : v+l = j := by unfold v; omega
    rw [show k+v+1+l = k+j.succ by omega,show k+v+l = k+j by omega] at step
    rw [step,ih (by omega)]
    omega

end Greedy.Saturation
