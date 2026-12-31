module

public import FollowUp.LocalStates
import Mathlib.Data.Fintype.BigOperators

/-!
# Only k+1 centres after k divisions by two possible integers

The order of floor divisions does not matter. The centre residue modulo
lcm(s,t)^k controls every discarded remainder at every smaller depth.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.LocalFactors

variable {a : ℕ → ℤ} {x y R k m s t D n : ℕ}

theorem div_residue {d M : ℕ} (pos : 0 < d) (dvd : d*D ∣ M) (e : x%M=y%M) :
    x/d%D = y/d%D := by
  obtain ⟨c,eq⟩ := dvd
  have reduce (z : ℕ) : z/d%D=z%M/d%D := by
    have u : z = z%M+d*(D*(c*(z/M))) := by
      rw [← mul_assoc D,← mul_assoc d,← mul_assoc d,← eq]
      exact (Nat.mod_add_div _ _).symm
    calc
      z/d%D = (z%M+d*(D*(c*(z/M))))/d%D := congrArg (fun w => w/d%D) u
      _ = z%M/d%D := by rw [Nat.add_mul_div_left _ _ pos,Nat.add_mul_mod_self_left]
  rw [reduce x,reduce y,e]

theorem step_residues {d : ℕ} (pos : 0 < d) (dvd : d ∣ D)
    (e : x%D^(k+1)=y%D^(k+1)) :
    x%d=y%d ∧ x/d%D^k = y/d%D^k := by
  have f : d*D^k ∣ D^(k+1) := by
    rw [pow_succ']
    exact Nat.mul_dvd_mul_right dvd _
  exact ⟨Nat.ModEq.of_dvd (dvd_trans (dvd_mul_right _ _) f) e,div_residue pos f e⟩

theorem Shrinks.recover (h : Shrinks a s t m R) (ds : s ∣ D) (dt : t ∣ D)
    (e : x%D^k=y%D^k)
    (data : ∀ i j : ℕ, i+j=k → Match a (R+1) (x/(s^i*t^j)) (y/(s^i*t^j))) :
    Match a (R+m^k) x y := by
  induction k generalizing x y with
  | zero =>
    simpa only [pow_zero,one_mul,Nat.div_one] using data 0 0 rfl
  | succ k ih =>
    have hs : 0 < s := by have := h.large; have := h.left; omega
    have ht : 0 < t := by have := h.large; have := h.right; omega
    obtain ⟨rs,cs⟩ := step_residues hs ds e
    obtain ⟨rt,ct⟩ := step_residues ht dt e
    rw [pow_succ']
    apply h.expand _ _ _ rs rt
    · apply ih cs
      intro i j ij
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← mul_assoc,← pow_succ']
      exact data (i+1) j (by omega)
    apply ih ct
    intro i j ij
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_left_comm t,← pow_succ']
    exact data i (j+1) (by omega)

theorem Shrinks.level_bound (h : Shrinks a s t m R) (size : n ≤ m^k) :
    Factors.count (fun x => Occurs a x) n ≤ (s.lcm t)^k * (capacity R)^(k+1) := by
  classical
  let D := s.lcm t
  have sm := h.left
  have tm := h.right
  have mm := h.large
  have pos : 0 < D := Nat.lcm_pos (by omega) (by omega)
  let tag (x : ℕ) : Fin (D^k) × (Fin (k+1) → Code (R+1)) :=
    (⟨x%(D^k),Nat.mod_lt _ (by positivity)⟩,fun i =>
      code a (R+1) (x/(s^i.val*t^(k-i.val))))
  have c : Fintype.card (Fin (D^k) × (Fin (k+1) → Code (R+1))) =
      D^k * (capacity R)^(k+1) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,card_code]
  apply le_trans _ c.le
  apply Factors.upper tag
  intro x y same
  have e : x%D^k=y%D^k := congrArg (fun z => z.1.val) same
  have u : Match a (R+m^k) x y := by
    apply h.recover (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) e
    intro i j ij
    have v := congrFun (congrArg Prod.snd same) ⟨i,by omega⟩
    change code a (R+1) (x/(s^i*t^(k-i))) = code a (R+1) (y/(s^i*t^(k-i))) at v
    rw [show k-i=j by omega] at v
    exact match_of_code v
  exact u.word (by omega)

theorem Shrinks.polynomial (h : Shrinks a s t m R) {e : ℕ}
    (exp : (s.lcm t)*capacity R ≤ m^e) (pn : 0 < n) :
    Factors.count (fun x => Occurs a x) n ≤ capacity R*(m*n)^e := by
  obtain ⟨k,lo,hi⟩ := Factors.first_power h.large pn
  apply le_trans (h.level_bound lo)
  rw [pow_succ' (capacity R),mul_left_comm,← mul_pow]
  apply Nat.mul_le_mul_left
  apply le_trans (Nat.pow_le_pow_left exp k)
  rw [← pow_mul,mul_comm e k,pow_mul]
  exact Nat.pow_le_pow_left hi e

end Greedy.LocalFactors
