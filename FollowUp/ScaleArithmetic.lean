module

public import FollowUp.HolePowers
public import FollowUp.SuffixObstruction
import FollowUp.Access

/-!
# Arithmetic used to separate equal-width suffixes

Only the reduced fraction p/C needs to be in lowest terms. In particular
the multipliers in the two rules need not be prime.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.TwoScales

theorem align {m c : ℕ} (co : m.Coprime c) (i : ℕ) {r : ℕ} (lt : r < m) :
    ∃ v u : ℕ, c*v+i = r+m*u := by
  obtain ⟨v,h⟩ := Decimal.affine_residue (by omega) co i ⟨r,lt⟩
  change (c*v.val+i)%m=r at h
  exact ⟨v.val,(c*v.val+i)/m,by rw [← h,Nat.mod_add_div]⟩

theorem reduce_ratio {p C : ℕ} (pp : 0 < p) (nd : ¬ p ∣ C) :
    ∃ g P c, 0 < g ∧ 1 < P ∧ p=g*P ∧ C=g*c ∧ P.Coprime c := by
  let g := p.gcd C
  have pg : 0 < g := Nat.gcd_pos_of_pos_left C pp
  have ep : p = g*(p/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p C)).symm
  have eC : C = g*(C/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p C)).symm
  refine ⟨g,p/g,C/g,pg,?_,ep,eC,Nat.coprime_div_gcd_div_gcd pg⟩
  by_contra lt
  generalize p/g = Z at ep lt
  rcases (show Z = 0 ∨ Z = 1 by omega) with h|h
  · rw [h,mul_zero] at ep
    omega
  rw [h,mul_one] at ep
  exact nd ⟨C/g,eC.trans (congrArg (· * (C/g)) ep.symm)⟩

theorem reduce_four {C : ℕ} (nd : ¬ 4 ∣ C) :
    ∃ w c : ℕ, Odd c ∧ C*w = 4*c := by
  by_cases e : Even C
  · obtain ⟨c,h⟩ := e
    exact ⟨2,c,by rw [Nat.odd_iff]; omega,by omega⟩
  exact ⟨4,C,Nat.not_even_iff_odd.mp e,by ring⟩

theorem no_other {q y : ℕ} (hq : 1 < q) (co : q.Coprime y) (x : ℕ) :
    ¬ q ∣ y*(1+8*(q*x)) := by
  intro h
  have d : q ∣ 8*(q*x) := ⟨8*x,by ring⟩
  have small := (Nat.dvd_add_iff_left d).mpr (co.dvd_of_dvd_mul_left h)
  exact (ne_of_gt hq) (Nat.dvd_one.mp small)

theorem apart {P i j N y : ℕ} (hp : 1 < P) (ji : j < i) (hi : i < N)
    (d : P^(N+1) ∣ y+i) : ¬ P^(N+1) ∣ y+j := by
  intro e
  have large : N+1 < P^(N+1) := Nat.lt_pow_self hp
  have := Nat.le_of_dvd (show 0 < y+i-(y+j) by omega) (Nat.dvd_sub d e)
  omega

theorem odd_step (u : ℕ) : Odd (1+2*u) := by rw [Nat.odd_iff]; omega

theorem coprime16 {p : ℕ} (op : Odd p) : p.Coprime 16 :=
  (four_coprime op).pow_right 2

end Greedy.TwoScales
