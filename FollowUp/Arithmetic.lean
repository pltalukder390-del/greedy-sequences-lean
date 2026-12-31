module

public import FollowUp.Dilations

/-!
# Two elementary arithmetic tools

We use only the pigeonhole principle on residues, and division by the
entire radix; the radix need not be a prime power.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Dilations
open Spectral

theorem remove_base {b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    ∃ e d : ℕ, 0 < d ∧ ¬ b ∣ d ∧ n = b^e*d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : b ∣ n
    · obtain ⟨q,rfl⟩ := h
      have hq : 0 < q := Nat.pos_of_mul_pos_left hn
      have lt : q < b*q := by
        simpa using Nat.mul_lt_mul_of_pos_right hb hq
      obtain ⟨e,d,hd,nd,eq⟩ := ih q lt hq
      exact ⟨e+1,d,hd,nd,by rw [pow_succ',mul_assoc,← eq]⟩
    exact ⟨0,n,hn,h,by simp⟩

theorem return_power {m L : ℕ} (hm : 1 < m) (hl : 0 < L)
    (co : L.Coprime m) : ∃ j k : ℕ, 0 < k ∧ m^j = 1 + L*k := by
  let f (i : ℕ) : Fin L := ⟨m^i%L,Nat.mod_lt _ hl⟩
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have ordered : ∃ u v, u < v ∧ f u = f v := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,eq⟩
    exact ⟨j,i,h,eq.symm⟩
  obtain ⟨u,v,lt,eq⟩ := ordered
  have ev : m^u ≡ m^v [MOD L] := congrArg Fin.val eq
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_lt lt
  rw [hr,Nat.add_assoc,pow_add] at ev
  have h : 1 ≡ m^(r+1) [MOD L] := by
    apply Nat.ModEq.cancel_left_of_coprime (co.pow_right u)
    simpa only [mul_one] using ev
  have big := Nat.one_lt_pow (show r+1 ≠ 0 by omega) hm
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' big.le).mp h
  have pos : 0 < k := by
    by_contra bad
    rw [show k = 0 by omega,mul_zero] at hk
    omega
  exact ⟨r+1,k,pos,by omega⟩

theorem radix_return {m t : ℕ} (ht : 2 ≤ t) (hm : 1 < m)
    (odd : m%2 = 1) (co : m.Coprime t) :
    ∃ j k : ℕ, 0 < k ∧ m^j = 1 + 2*(radix t)^3*k := by
  have c2 : Nat.Coprime 2 m := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec 2 m,odd]
    decide
  have cb : (radix t).Coprime m := c2.mul_left co.symm
  have := base_lb ht
  exact return_power hm (by positivity) (c2.mul_left (cb.pow_left 3))

end Greedy.Dilations
