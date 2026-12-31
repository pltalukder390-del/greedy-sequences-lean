module

public import FollowUp.Model
public import Conjectures.Spectral.Machine
public import Mathlib.Data.Nat.ModEq

/-!
# Dilations of the omitted integers

For the form (t,t) a hole has either the shape (2t)x, with x already
a hole, or the shape t(2x+1), with both x and x+1 selected. This file
proves closure under every odd multiplier sharing a divisor with t.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Dilations
open Spectral Several

variable {t : ℕ} {ht : 2 ≤ t} {a : ℕ → ℤ} {m n : ℕ}

def Stable (a : ℕ → ℤ) (m : ℕ) : Prop :=
  ∀ x : ℤ, 0 < x → ¬ Occurs a x → ¬ Occurs a (m*x)

theorem Stable.one (a : ℕ → ℤ) : Stable a 1 := by
  intro x _ hole
  simpa using hole

theorem Stable.mul (p : Stable a m) (q : Stable a n) (hn : 0 < n) :
    Stable a (m*n) := by
  intro x hx hole
  rw [Nat.cast_mul,mul_assoc]
  exact p _ (by positivity) (q x hx hole)

theorem Stable.pow (p : Stable a m) (hm : 0 < m) (k : ℕ) : Stable a (m^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one a
  | succ k ih => rw [pow_succ]; exact ih.mul p hm

theorem scale_iff (h : (pair t ht).Run a) :
    Stable a (radix t*m) ↔ Stable a m := by
  unfold Stable
  simp only [Nat.cast_mul,mul_assoc]
  exact forall_congr' fun x => forall_congr' fun hx =>
    forall_congr' fun _ => not_congr (scale h (mul_nonneg (Int.natCast_nonneg _) hx.le))

theorem scale_pow (h : (pair t ht).Run a) (k : ℕ) {x : ℤ} (hx : 0 ≤ x) :
    Occurs a ((radix t : ℤ)^k * x) ↔ Occurs a x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,scale h (by positivity)]
    exact ih

theorem multiple (h : (pair t ht).Run a) {x : ℤ} (hx : 0 < x)
    (absent : ¬ Occurs a x) : (t:ℤ) ∣ x := by
  obtain ⟨i,e⟩ := (hole h hx).mp absent
  exact ⟨_,e.symm⟩

theorem selected (h : (pair t ht).Run a) {x : ℤ} (hx : 0 < x)
    (nd : ¬ (t:ℤ) ∣ x) : Occurs a x :=
  Classical.byContradiction fun miss => nd (multiple h hx miss)

theorem stable_of_seeds (h : (pair t ht).Run a)
    (seed : ∀ x : ℤ, 0 < x → Occurs a x → Occurs a (x+1) →
      ¬ Occurs a (m*((radix t:ℤ)*x+t))) : Stable a m := by
  intro y hy missing
  have bound := show y.toNat < y.toNat+1 by omega
  generalize y.toNat+1 = k at bound
  induction k generalizing y with
  | zero => omega
  | succ k ih =>
    obtain ⟨i,e⟩ := (hole h hy).mp missing
    have hi := h.pos i
    have hj := h.inc (show i < i+1 by omega)
    have upper := gap h i
    by_cases g : a (i+1) = a i+1
    · rw [show y = (radix t:ℤ)*a i+t by rw [← e, g]; simp [radix]; ring]
      exact seed _ hi ⟨i,rfl⟩ ⟨i+1,g⟩
    have g' : a (i+1) = a i+2 := by omega
    let z := a i+1
    have hz : 0 < z := by unfold z; omega
    have old : ¬ Occurs a z :=
      (sum_even h hz).mp ⟨i,by unfold z; omega⟩
    have shape : y = (radix t:ℤ)*z := by
      rw [← e,g']
      simp [radix,z]
      ring
    have down : z < y := by
      rw [shape]
      have bx : (1:ℤ) < radix t := by have := base_lb ht; omega
      simpa using mul_lt_mul_of_pos_right bx hz
    rw [shape,mul_left_comm,scale h (by positivity)]
    exact ih z hz old (by omega)

/-- A common divisor separates the midpoint and its successor from
the only possible residue class of a hole. -/
theorem odd_common (h : (pair t ht).Run a) (odd : m % 2 = 1)
    (shared : ¬ m.Coprime t) : Stable a m := by
  let g := Nat.gcd m t
  have gt : (g:ℤ) ∣ t := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m t)
  have gm : (g:ℤ) ∣ m := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m t)
  have bad : ¬ (g:ℤ) ∣ 1 := by
    intro d
    have q : g ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using d)
    exact shared (Nat.dvd_one.mp q)
  apply stable_of_seeds h
  intro x hx _ _
  let z := (m:ℤ)*x + ↑(m/2)
  have mz : 0 < m := by omega
  have pos : 0 < z := by unfold z; positivity
  have odd' : (m:ℤ) = 2*↑(m/2)+1 := by omega
  have lin : 2*z+1 = (m:ℤ)*(2*x+1) := by
    unfold z
    linarith
  have mid : (g:ℤ) ∣ 2*z+1 := lin.symm ▸ dvd_mul_of_dvd_left gm (2*x+1)
  have p : Occurs a z := by
    apply selected h pos
    intro dz
    have l := dvd_sub mid (dvd_mul_of_dvd_right (dvd_trans gt dz) 2)
    exact bad (by simpa using l)
  have q : Occurs a (z+1) := by
    apply selected h (by omega)
    intro dz
    have l := dvd_sub (dvd_mul_of_dvd_right (dvd_trans gt dz) 2) mid
    rw [show 2*(z+1) - (2*z+1) = 1 by ring] at l
    exact bad l
  have eq : (m:ℤ)*((radix t:ℤ)*x+t) = (radix t:ℤ)*z+t := by
    simp only [radix,Nat.cast_mul,Nat.cast_ofNat]
    have hlin := congrArg (fun y : ℤ => (t:ℤ)*y) lin
    linarith
  rw [eq]
  exact (middle h pos.le).mpr ⟨p,q⟩

theorem pair_trial (ht : 2 ≤ t) (a : ℕ → ℤ) (k : ℕ) (x : ℤ) :
    (pair t ht).trial a k x = t*(a k+x) := by
  simp [Form.trial,pair,mul_add]

theorem extra_iff (h : (pair t ht).Run a) {u : ℕ} (hu : 2 ≤ u) :
    Several.Run (pair t ht) (pair u hu) a ↔
    ∀ i, ¬ Occurs a ((u:ℤ)*(a i+a (i+1))) := by
  constructor
  · intro hr i
    rintro ⟨j,e⟩
    exact hr.swap.avoids (by exact Nat.zero_lt_one) i j (by rw [value,e])
  intro out
  apply (inherit_iff rfl h).mpr
  intro i
  apply (short rfl _ _ _).mpr
  have gt : a (i+1) < (pair u hu).trial a i (a (i+1)) := by
    rw [pair_trial]
    have p := h.pos i
    have q := h.pos (i+1)
    have v := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ u by omega)
      (show 0 ≤ a i+a (i+1) by omega)
    linarith
  refine ⟨fun j _ e => out j ⟨i+1,by rw [← e,value]⟩,gt.ne',?_⟩
  intro j hj
  exact ((h.inc (show j < i+1 from hj)).trans gt).ne'

theorem joint_iff (h : (pair t ht).Run a) (hu : 2 ≤ t*m) :
    Several.Run (pair t ht) (pair (t*m) hu) a ↔ Stable a m := by
  rw [extra_iff h]
  constructor
  · intro out x hx miss
    obtain ⟨i,hi⟩ := (hole h hx).mp miss
    rw [← hi,← mul_assoc,mul_comm (m:ℤ),← Nat.cast_mul]
    exact out i
  intro st i
  rw [Nat.cast_mul,mul_comm (t:ℤ),mul_assoc]
  have h1 := h.pos i
  have h2 := h.pos (i+1)
  exact st _ (by positivity) ((hole h (by positivity)).mpr ⟨i,rfl⟩)

end Greedy.Dilations
