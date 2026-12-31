module

public import FollowUp.RateLayers

/-!
# Integer geometric weights and two one-sided Bernoulli bounds
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def tickets (L B a : ℕ) := L^a * (L+1)^(B-a)

theorem tickets_pos {L : ℕ} (pl : 0 < L) (B a : ℕ) : 0 < tickets L B a :=
  Nat.mul_pos (Nat.pow_pos pl) (Nat.pow_pos (Nat.succ_pos _))

theorem tickets_shift {a d B : ℕ} (ad : a+d ≤ B) (L : ℕ) :
    tickets L B (a+d) * (L+1)^d = tickets L B a * L^d := by
  unfold tickets
  rw [Nat.pow_add L, Nat.mul_assoc, ← Nat.pow_add (L+1), show B-(a+d)+d = B-a by omega]
  ring

theorem geometric_upper (L d : ℕ) :
    L*(L+1)^d ≤ L*L^d + d*(L+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have pm := Nat.pow_le_pow_left (Nat.le_succ L) (d+1)
    rw [Nat.pow_succ, Nat.pow_succ] at pm ⊢
    have step := Nat.mul_le_mul_right (L+1) ih
    nlinarith only [step,pm]

theorem geometric_lower (L d : ℕ) :
    (L+d)*L^d ≤ L*(L+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have step := Nat.mul_le_mul_right (L+1) ih
    nlinarith only [step, Nat.zero_le (d*L^d)]

theorem geometric_block {L d r : ℕ} (pl : 0 < L) (h : r*L ≤ d) :
    2^r * L^d ≤ (L+1)^d := by
  have unit : 2*L^L ≤ (L+1)^L := by
    apply (Nat.mul_le_mul_left_iff pl).mp
    calc
      _ = (L+L)*L^L := by ring
      _ ≤ _ := geometric_lower L L
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm r L, Nat.pow_mul, Nat.pow_mul,
    ← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left unit r) (Nat.pow_le_pow_left (Nat.le_succ _) u)

theorem tickets_block {a B L r d : ℕ} (pl : 0 < L) (ad : a+d ≤ B) (h : r*L ≤ d) :
    2^r * tickets L B (a+d) ≤ tickets L B a := by
  apply (Nat.mul_le_mul_right_iff (Nat.pow_pos (n:=d) pl)).mp
  rw [← tickets_shift ad L, Nat.mul_right_comm _ (tickets L B (a+d)), Nat.mul_comm _ (tickets L B (a+d))]
  exact Nat.mul_le_mul_left _ (geometric_block pl h)

theorem tickets_decay {a B L d : ℕ} (ad : a+d ≤ B) :
    tickets L B (a+d) ≤ tickets L B a ∧
    L*tickets L B a ≤ L*tickets L B (a+d) + d*tickets L B a := by
  have u := Nat.pow_pos (n:=d) (Nat.succ_pos L)
  constructor
  · apply (Nat.mul_le_mul_right_iff u).mp
    rw [tickets_shift ad L]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
  apply (Nat.mul_le_mul_right_iff u).mp
  rw [Nat.add_mul, Nat.mul_assoc L (tickets L B (a+d)), tickets_shift ad L]
  have h := Nat.mul_le_mul_left (tickets L B a) (geometric_upper L d)
  nlinarith only [h]

theorem tickets_growth {a B L d k : ℕ} (ad : a+d ≤ B) (dk : d ≤ k) (lk : 2*k ≤ L) :
    L*tickets L B a ≤ L*tickets L B (a+d) + 2*k*tickets L B (a+d) := by
  obtain ⟨le, hu⟩ := tickets_decay (L:=L) ad
  have hv := Nat.mul_le_mul_right (tickets L B a) dk
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le le
  rw [hm] at hu hv ⊢
  have hw := Nat.mul_le_mul_right m lk
  nlinarith only [hu,hv,hw]

theorem tickets_close {a b B L k : ℕ} (ha : a ≤ B) (hb : b ≤ B)
    (ab : a ≤ b+k) (ba : b ≤ a+k) (lk : 2*k ≤ L) :
    L*tickets L B a ≤ L*tickets L B b + k*tickets L B a ∧
    L*tickets L B b ≤ L*tickets L B a + 2*k*tickets L B a := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨le,hu⟩ := tickets_decay (L:=L) hb
    exact ⟨hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _),
      (Nat.mul_le_mul_left _ le).trans (Nat.le_add_right _ _)⟩
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have le := (tickets_decay (L:=L) ha).1
    exact ⟨(Nat.mul_le_mul_left _ le).trans (Nat.le_add_right _ _),
      tickets_growth ha (by omega) lk⟩

end Greedy.Rates
