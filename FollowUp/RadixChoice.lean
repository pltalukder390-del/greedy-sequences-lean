module

public import FollowUp.ScaleArithmetic
public import FollowUp.Arithmetic

/-!
# Choosing between two multiplicatively independent radices

Remove all whole factors of either radix from b^L. If the remaining
factors stayed bounded in both decompositions, two exponents would
give identical pairs of remainders. Their quotient would be a common
positive power of the two radices.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.TwoScales

variable {p q b r s i j : ℕ}

theorem exponent_le (op : Odd p) (e : (4*p)^i = (4*q)^j) : j ≤ i := by
  by_contra bad
  have d : 4^(i+1) ∣ (4*p)^i := by
    rw [e,mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  rw [mul_pow,pow_succ] at d
  have dvd := Nat.dvd_of_mul_dvd_mul_left (by positivity) d
  have odd : Odd (p^i) := op.pow
  exact (show ¬ Odd (4:ℕ) by decide) (odd.of_dvd_nat dvd)

theorem no_equal_powers (op : Odd p) (oq : Odd q) (ne : p ≠ q)
    (hi : 0 < i) (j : ℕ) : (4*p)^i ≠ (4*q)^j := by
  intro eq
  have e := Nat.le_antisymm (exponent_le oq eq.symm) (exponent_le op eq)
  subst j
  have u := (Nat.pow_left_inj hi.ne').mp eq
  omega

theorem power_ratio (hb : 1 < b) (hr : 1 < r) {C u v : ℕ}
    (lt : i < j) (ei : b^i=r^u*C) (ej : b^j=r^v*C) :
    ∃ k, 0 < k ∧ b^(j-i)=r^k := by
  have bigger := Nat.pow_lt_pow_right hb lt
  rw [ei,ej] at bigger
  have uv := (Nat.pow_lt_pow_iff_right hr).mp (Nat.lt_of_mul_lt_mul_right bigger)
  refine ⟨v-u,by omega,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (show 0 < b^i by positivity)
  rw [Nat.pow_sub_mul_pow _ lt.le,ej,ei,← mul_assoc,Nat.pow_sub_mul_pow _ uv.le]

def HasRoom (b r A : ℕ) :=
  ∃ L t C, b^L = r^t*C ∧ ¬ r ∣ C ∧ A < C

theorem large_factor (hb : 1 < b) (hr : 1 < r) (hs : 1 < s)
    (apart : ∀ i, 0 < i → ∀ j, r^i ≠ s^j) (A B : ℕ) :
    HasRoom b r A ∨ HasRoom b s B := by
  by_contra bad
  have strip (d : ℕ) (hd : 1 < d) (L : ℕ) :=
    Dilations.remove_base hd (show 0 < b^L by positivity)
  choose u C _ nd e using strip r hr
  choose v D _ ne f using strip s hs
  have small (l : ℕ) : C l < A+1 := by
    by_contra n
    exact bad (.inl ⟨l,u l,C l,e l,nd l,by omega⟩)
  have short (l : ℕ) : D l < B+1 := by
    by_contra n
    exact bad (.inr ⟨l,v l,D l,f l,ne l,by omega⟩)
  let pair (l : ℕ) : Fin (A+1) × Fin (B+1) := (⟨C l,small l⟩,⟨D l,short l⟩)
  obtain ⟨i,j,diff,eq⟩ := Finite.exists_ne_map_eq_of_infinite pair
  have ordered : ∃ i j, i < j ∧ pair i = pair j := by
    rcases lt_or_gt_of_ne diff with lt|lt
    · exact ⟨i,j,lt,eq⟩
    exact ⟨j,i,lt,eq.symm⟩
  obtain ⟨i,j,lt,same⟩ := ordered
  have a : C i=C j := congrArg (fun x => x.1.val) same
  have z : D i=D j := congrArg (fun x => x.2.val) same
  obtain ⟨k,pos,rk⟩ := power_ratio hb hr lt (e i) (by rw [a]; exact e j)
  obtain ⟨l,_,sl⟩ := power_ratio hb hs lt (f i) (by rw [z]; exact f j)
  exact apart k pos l (rk.symm.trans sl)

end Greedy.TwoScales
