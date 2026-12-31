module

public import FollowUp.WideSample

/-!
# Transferring uniform frequencies to arithmetic progressions
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

namespace Scaled
variable {d H : ℕ} {f : ℕ → Bool}

/-- One parent block at a dyadic scale within a factor two of the
physical sample length fits inside the test interval. -/
theorem parent (h : 0<d) (k : ℕ) :
    ∃ r, 2*(d*2^k)≤2^r ∧ 2^r≤4*(d*2^k) ∧ 0<r := by
  obtain ⟨m,l,w⟩ := Patches.scale (n:=4*d-1) (by decide : 0<1) (by omega)
  rw [one_mul] at l w
  have q : 0<m := Nat.pos_of_ne_zero (by rintro rfl; simp at w; omega)
  refine ⟨m+k,?_,?_,by omega⟩
  · rw [pow_add,←mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [pow_add,←mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem fit {L M : ℕ} (a : ℕ) (p : 0<H) (s : 0<L)
    (u : 2*L≤M) (v : M≤4*L) :
    ∃ q, ∀ i<H, ∃ j<8*H, M*(H*q+i)≤a+L*j ∧ a+L*j+L≤M*(H*q+i)+M := by
  let A := M*H
  have Apos : 0<A := Nat.mul_pos (by omega) p
  let q := a/A+1
  refine ⟨q,fun i l => ?_⟩
  let U := M*(H*q+i)
  have m : U=A*(a/A)+A+M*i := by unfold U A q; ring
  have t : M*i+M≤A := by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ l
  have ad := Nat.div_add_mod a A
  have am := Nat.mod_lt a Apos
  have big : A≤4*(L*H) := by
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right H v
  let j := (U-a)/L+1
  have eq : L*j=L*((U-a)/L)+L := Nat.mul_succ ..
  have := Nat.div_add_mod (U-a) L
  have := Nat.mod_lt (U-a) s
  change ∃ j<8*H, U≤a+L*j ∧ a+L*j+L≤U+M
  refine ⟨j,?_,by omega,by omega⟩
  have bound : L*j<L*(8*H) := by rw [mul_left_comm L 8]; omega
  exact Nat.lt_of_mul_lt_mul_left bound

theorem even_pow {k : ℕ} (l : 0<k) (y : ℕ) : 2^k*y%2=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [pow_succ',mul_assoc]
  omega

theorem transfer (u : Scaled f H) (p : 0<H) (h : d%13≠0) (b : ℕ) :
    Patches (sample f b d) (sample pattern b d) (8*H) := by
  intro n k
  have s : 0<d := by omega
  obtain ⟨r,x,y,z⟩ := parent s k
  let a := b+d*(2^k*(8*H*n))
  obtain ⟨q,e⟩ := fit a p (by positivity) x y
  obtain ⟨i,l,t,m⟩ := u q r
  obtain ⟨j,w,g,c⟩ := e i l
  let L := 2^k*(8*H*n+j)
  have eq : a+d*2^k*j=b+d*L := by unfold a L; ring
  rw [eq] at g c
  obtain ⟨t',f'⟩ := adjust h (even_pow z _) (even_pow z t) g
  refine ⟨j,w,t',fun i' r' => ?_⟩
  have bnd := Nat.mul_lt_mul_of_pos_left r' s
  let I := b+d*(L+i')-2^r*(H*q+i)
  have hI : I<2^r := by unfold I; rw [mul_add d L i']; omega
  have o := m I hI
  rw [show 2^r*(H*q+i)+I=b+d*(L+i') by unfold I; rw [mul_add d L i']; omega] at o
  exact o.trans (f' i')

end Scaled

end Greedy.DyadicPair
