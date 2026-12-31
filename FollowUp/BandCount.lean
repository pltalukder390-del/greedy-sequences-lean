module

public import FollowUp.BandPrefix

/-!
# From a finite periodic count to all prefixes

Counts and rates are kept as naturals. All row periods divide the common
denominator, so no rounding is needed in the rate itself.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

def rate (s : Band) : ℕ := denom / s.p * s.cnt

structure Counted (s : Band) : Prop where
  pos : 0 < s.p
  exact_count : tally s s.p = s.cnt
  exact_rate : s.p * rate s = denom * s.cnt

def countOK (s : Band) (g : ℕ) : Bool :=
  0 < s.p && s.p ≤ bits g && s.p < bits 44 && s.p * rate s == denom * s.cnt &&
  digit 44 (running 44 g g 0 s) (s.p-1) == s.cnt

theorem counted_of_check {s : Band} {g : ℕ} (h : countOK s g = true) : Counted s := by
  simp only [countOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hp,hg⟩,hb⟩,hr⟩,hc⟩ := h
  rw [running_digit (by decide) hb hg hp hg (by simp) (by omega),Nat.sub_add_cancel hp] at hc
  exact ⟨hp,hc,hr⟩

theorem Counted.rate_le {s : Band} (h : Counted s) : rate s ≤ denom := by
  apply (Nat.mul_le_mul_left_iff h.pos).mp
  rw [h.exact_rate,Nat.mul_comm s.p,← h.exact_count]
  exact Nat.mul_le_mul_left _ (tally_bound s _)

theorem tally_shift (s : Band) (x : ℕ) : tally s (x+s.p) = tally s x + tally s s.p := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [show x+1+s.p = (x+s.p)+1 by omega,tally_step,ih,Nat.add_mod_right,tally_step s x]
    omega

theorem tally_repeat (s : Band) (x t : ℕ) :
    tally s (x+s.p*t) = tally s x + t*tally s s.p := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,tally_shift,ih,Nat.succ_mul,Nat.add_assoc]

theorem Counted.block {s : Band} (hs : Counted s) {n : ℕ} (hn : s.p ∣ n) (x : ℕ) :
    denom * tally s (x+n) = denom * tally s x + rate s * n := by
  obtain ⟨t,rfl⟩ := hn
  rw [tally_repeat,hs.exact_count,Nat.mul_add,
    show denom * (t*s.cnt) = t*(denom*s.cnt) by ring,← hs.exact_rate]
  ring

/-- The difference of the two prefix errors is at most u/denom. -/
def Edge (a d : Band) (u : ℕ) : Prop :=
  ∀ x, denom*tally d x + rate a*x ≤ denom*tally a x + rate d*x + u

theorem edge_of_period {a d : Band} {n u : ℕ} (ha : Counted a) (hd : Counted d)
    (hn : 0 < n) (pa : a.p ∣ n) (pd : d.p ∣ n)
    (first : ∀ x, x ≤ n →
      denom*tally d x + rate a*x ≤ denom*tally a x + rate d*x + u) : Edge a d u := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h : x ≤ n
    · exact first x h
    have recBound := ih (x-n) (by omega)
    have e : x = x-n+n := by omega
    calc
      _ = denom*tally d (x-n+n) + rate a*(x-n+n) := by rw [← e]
      _ ≤ denom*tally a (x-n+n) + rate d*(x-n+n) + u := by
        rw [hd.block pd,ha.block pa,Nat.mul_add (rate a),Nat.mul_add (rate d)]
        omega
      _ = _ := by rw [← e]

end Greedy.Bands
