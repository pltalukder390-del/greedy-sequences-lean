module

public import FollowUp.ShapeTheorem

/-!
# Three states force adjacent equal coefficients
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

theorem eval_size {s v d : ℕ} {a r : ℤ} (vs : v≤s) (lo : 1≤r) (hi : r<s)
    (e : (v:ℤ)*d = (s-1:ℤ)*a+r) :
    size (s-v) v d = count d a (decide ((s:ℤ)≤r+v))
      (decide (r+v<s+(d:ℤ)+(if r<(d:ℤ) then 1 else 0)))
      (decide (r<(d:ℤ))) (decide (r+v≤d)) (decide (a=0 ∧ r-a+v-s=0)) := by
  have b : (v:ℤ)*d-1=r-1+(s-1:ℤ)*a := by omega
  have g : ((s-v:ℕ):ℤ)+v=s := by omega
  simp only [size,g,leftWidth,residue,b,Int.add_mul_ediv_left _ _ (by omega : (s-1:ℤ) ≠ 0),
    Int.ediv_eq_zero_of_lt (by omega : 0≤r-1) (by omega : r-1<s-1),Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega : 0≤r-1) (by omega : r-1<s-1),zero_add,sub_add_cancel]

theorem three_only {d a : ℤ} {P M Q N Z : Bool} (e : count d a P M Q N Z=3) :
    d=1 ∧ Z=true := by
  unfold count at e
  split_ifs at e <;> grind

theorem three_iff {u v d : ℕ} (hu : 0<u) (hv : 0<v) : size u v d=3 ↔ d=1 ∧ u=v := by
  constructor
  · intro w
    unfold size at w
    obtain ⟨e,g⟩ := three_only w
    have D : d=1 := by omega
    rw [D] at g
    simp only [decide_eq_true_eq,residue,Nat.cast_one,mul_one,
      Int.emod_eq_of_lt (by omega : 0≤(v:ℤ)-1) (by omega : (v:ℤ)-1<u+(v:ℤ)-1)] at g
    exact ⟨D,by omega⟩
  · rintro ⟨rfl,rfl⟩
    have w := eval_size (s:=u+u) (v:=u) (d:=1) (a:=0) (r:=u)
      (by omega) (by omega) (by omega) (by simp)
    rw [show u+u-u=u by omega] at w
    rw [w]
    simp only [count,Nat.cast_one,Nat.cast_add,decide_eq_true_eq,Bool.not_eq_true',
      decide_eq_false_iff_not]
    split_ifs <;> grind

end Greedy.Lag.Below
