module

public import FollowUp.BandCount

/-!
# Certificates for adjacent endpoints

Compare the two periodic prefix errors at every common integer endpoint.
An arithmetic guard bounds both sides in all 44-bit fields.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

def side (s : Band) (r f g u : ℕ) : ℕ :=
  running 44 f g u s * denom + ramp 44 f * r

theorem side_correct {s : Band} {r f g u n : ℕ}
    (hr : r ≤ denom) (hp : 0 < s.p)
    (size : n < bits 44) (limit : n*denom*2 < bits 43)
    (hf : n ≤ bits f) (hg : s.p ≤ bits g) (hu : n ≤ s.p*bits u) :
    ∀ i < n, digit 44 (side s r f g u) i = denom*tally s (i+1) + r*(i+1) ∧
      digit 44 (side s r f g u) i < bits 43 := by
  have big : bits 43 < bits 44 := by decide +kernel
  have lin (i : ℕ) (hi : i < n) : digit 44 (ramp 44 f * r) i = r*(i+1) := by
    have bound (j : ℕ) (hj : j ≤ i) : digit 44 (ramp 44 f) j * r < bits 44 := by
      have lt : j < n := by omega
      rw [ramp_digit (by decide) size hf lt]
      have : (j+1)*r ≤ n*denom := Nat.mul_le_mul lt hr
      omega
    rw [digit_mul bound,ramp_digit (by decide) size hf hi,Nat.mul_comm]
  have both (j : ℕ) (hj : j < n) :
      digit 44 (running 44 f g u s) j * denom + digit 44 (ramp 44 f * r) j < bits 43 := by
    rw [lin j hj,running_digit (by decide) size hf hp hg hu hj]
    have := Nat.mul_le_mul_right denom (le_trans (tally_bound s (j+1)) hj)
    have : (j+1)*r ≤ n*denom := Nat.mul_le_mul hj hr
    rw [Nat.mul_comm r]
    omega
  intro i hi
  have h := digit_scaled (i := i) (fun j hj => lt_trans (both j (by omega)) big)
  unfold side
  refine ⟨?_,by rw [h]; exact both i hi⟩
  rw [h,lin i hi,running_digit (by decide) size hf hp hg hu hi,Nat.mul_comm _ denom]

def compareWords (a d : Band) (n u f ga ua gd ud : ℕ) : Bool :=
  let l := side d (rate a) f gd ud
  let r := side a (rate d) f ga ua + grow 44 u f
  sweeps 43 f n l r

def edgeOK (a d : Band) (n u f ga ua gd ud : ℕ) : Bool :=
  0 < n && n % a.p == 0 && n % d.p == 0 &&
  n < bits 44 && n*denom*2 < bits 43 && u < bits 43 &&
  n ≤ bits f && a.p ≤ bits ga && n ≤ a.p*bits ua &&
  d.p ≤ bits gd && n ≤ d.p*bits ud && compareWords a d n u f ga ua gd ud

theorem edge_of_check {a d : Band} {n u f ga ua gd ud : ℕ}
    (ha : Counted a) (hd : Counted d)
    (h : edgeOK a d n u f ga ua gd ud = true) : Edge a d u := by
  simp only [edgeOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn,pa⟩,pd⟩,size⟩,limit⟩,small⟩,hf⟩,hga⟩,hua⟩,hgd⟩,hud⟩,check⟩ := h
  have left := side_correct ha.rate_le hd.pos size limit hf hgd hud
  have right := side_correct hd.rate_le ha.pos size limit hf hga hua
  have big : bits 44 = bits 43 * 2 := bits_step 43
  have du (j : ℕ) (hj : j < n) : digit 44 (grow 44 u f) j = u :=
    digit_grow (by omega) (lt_of_lt_of_le hj hf)
  apply edge_of_period ha hd hn (Nat.dvd_of_mod_eq_zero pa) (Nat.dvd_of_mod_eq_zero pd)
  intro x hx
  cases x with
  | zero => simp
  | succ i =>
    have fit (j : ℕ) (hj : j ≤ i) :
        digit 44 (side a (rate d) f ga ua) j + digit 44 (grow 44 u f) j < bits 44 := by
      have lt : j < n := by omega
      rw [du j lt]
      have := (right j lt).2
      omega
    have hle := sweeps_le hf (fun i hi => (left i hi).2) check i hx
    rw [(left i hx).1,digit_add fit,du i hx,(right i hx).1] at hle
    exact hle

end Greedy.Bands
