module

public import Conjectures.Hidden.Discrepancy

/-!
# An eigenvalue invisible to the output

The final six-state block is the all-ones matrix minus an involution.
On the next six states the transient diagonal block has only two
distinct rows. We use only the eigenvector equations over a field.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Hidden

def act {K : Type} [Add K] (v : State → K) (s : State) : K :=
  v (go s 0)+v (go s 1)+v (go s 2)+v (go s 3)+v (go s 4)

def Eigen {K : Type} [Field K] (z : K) : Prop :=
  ∃ v : State → K, v ≠ 0 ∧ ∀ s, z*v s = act v s

variable {K : Type} [Field K] {z : K}

private theorem all_states (v : State → K) (h0 : v 0 = 0) (h1 : v 1 = 0)
    (h2 : v 2 = 0) (h3 : v 3 = 0) (h4 : v 4 = 0) (h5 : v 5 = 0)
    (h6 : v 6 = 0) (h7 : v 7 = 0) (h8 : v 8 = 0) (h9 : v 9 = 0)
    (h10 : v 10 = 0) (h11 : v 11 = 0) (h12 : v 12 = 0)
    (h13 : v 13 = 0) (h14 : v 14 = 0) : v = 0 := by
  have cases_all : ∀ s : State,
      s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨
      s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 := by decide
  funext s
  rcases cases_all s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    change v _ = 0 <;> assumption

private theorem pair_zero (hp : z ≠ 1) (hm : z ≠ -1) {x y : K}
    (h1 : z*x = -y) (h2 : z*y = -x) : x = 0 ∧ y = 0 := by
  have h : (z-1)*(z+1)*x = 0 := by
    rw [show (z-1)*(z+1)*x = z*(z*x)-x by ring,h1,mul_neg,h2,neg_neg,sub_self]
  have hx := (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hp) (fun e => hm (eq_neg_of_add_eq_zero_left e)))
  exact ⟨hx,by rw [hx,mul_zero] at h1; exact neg_eq_zero.mp h1.symm⟩

private theorem last_block (v : State → K) (hv : ∀ s, z*v s = act v s)
    (h5 : z ≠ 5) (hp : z ≠ 1) (hm : z ≠ -1) :
    v 4 = 0 ∧ v 6 = 0 ∧ v 7 = 0 ∧ v 8 = 0 ∧ v 11 = 0 ∧ v 12 = 0 := by
  let S := v 4+v 6+v 7+v 8+v 11+v 12
  have p4 : z*v 4 = v 8+v 11+v 12+v 4+v 6 := hv 4
  have p6 : z*v 6 = v 7+v 8+v 11+v 12+v 4 := hv 6
  have p7 : z*v 7 = v 6+v 7+v 8+v 11+v 12 := hv 7
  have p8 : z*v 8 = v 4+v 6+v 7+v 8+v 11 := hv 8
  have p11 : z*v 11 = v 12+v 4+v 6+v 7+v 8 := hv 11
  have p12 : z*v 12 = v 11+v 12+v 4+v 6+v 7 := hv 12
  have total : S = 0 := by
    apply (mul_eq_zero.mp (show (z-5)*S = 0 from ?_)).resolve_left (sub_ne_zero.mpr h5)
    unfold S
    rw [sub_mul]
    simp only [mul_add,p4,p6,p7,p8,p11,p12]
    ring
  have h4 : z*v 4 = -v 7 := by rw [p4,← zero_sub (v 7),← total]; unfold S; ring
  have h7 : z*v 7 = -v 4 := by rw [p7,← zero_sub (v 4),← total]; unfold S; ring
  have h6 : z*v 6 = -v 6 := by rw [p6,← zero_sub (v 6),← total]; unfold S; ring
  have h8 : z*v 8 = -v 12 := by rw [p8,← zero_sub (v 12),← total]; unfold S; ring
  have h12 : z*v 12 = -v 8 := by rw [p12,← zero_sub (v 8),← total]; unfold S; ring
  have h11 : z*v 11 = -v 11 := by rw [p11,← zero_sub (v 11),← total]; unfold S; ring
  obtain ⟨a,b⟩ := pair_zero hp hm h4 h7
  obtain ⟨c,d⟩ := pair_zero hp hm h8 h12
  exact ⟨a,(pair_zero hp hm h6 h6).1,b,c,(pair_zero hp hm h11 h11).1,d⟩

theorem restrict_eigen (hz : Eigen z) : z = 5 ∨ z = 3 ∨ z = 1 ∨ z = 0 ∨ z = -1 := by
  by_contra! bad
  obtain ⟨h5,h3,h1,h0,hm⟩ := bad
  obtain ⟨v,ne,hv⟩ := hz
  obtain ⟨q4,q6,q7,q8,q11,q12⟩ := last_block v hv h5 h1 hm
  have p3 : z*v 3 = v 8+v 9+v 3+v 10+v 7 := hv 3
  have p5 : z*v 5 = v 7+v 8+v 9+v 3+v 10 := hv 5
  have p9 : z*v 9 = v 13+v 14+v 5+v 6+v 7 := hv 9
  have p10 : z*v 10 = v 8+v 11+v 13+v 14+v 5 := hv 10
  have p13 : z*v 13 = v 9+v 3+v 10+v 7+v 8 := hv 13
  have p14 : z*v 14 = v 11+v 13+v 14+v 5+v 6 := hv 14
  have q5 : v 5 = v 3 := mul_left_cancel₀ h0 (by rw [p5,p3]; ring)
  have q13 : v 13 = v 3 := mul_left_cancel₀ h0 (by rw [p13,p3]; ring)
  have q10 : v 10 = v 9 := mul_left_cancel₀ h0 (by rw [p10,p9,q8,q11,q6,q7]; ring)
  have q14 : v 14 = v 9 := mul_left_cancel₀ h0 (by rw [p14,p9,q11,q7]; ring)
  rw [q8,q10,q7] at p3
  rw [q13,q14,q5,q6,q7] at p9
  have eq : v 3 = v 9 := by
    apply sub_eq_zero.mp
    have e : (z+1)*(v 3-v 9) = 0 := by rw [add_mul,mul_sub,p3,p9]; ring
    exact (mul_eq_zero.mp e).resolve_left (fun h => hm (eq_neg_of_add_eq_zero_left h))
  have q3 : v 3 = 0 := by
    have e : (z-3)*v 3 = 0 := by rw [sub_mul,p3,← eq]; ring
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr h3)
  have q9 := eq.symm.trans q3
  have p1 : z*v 1 = v 3+v 3+v 3+v 3+v 3 := hv 1
  have p2 : z*v 2 = v 3+v 4+v 5+v 6+v 7 := hv 2
  have p0 : z*v 0 = v 0+v 1+v 1+v 2+v 3 := hv 0
  have q1 : v 1 = 0 := mul_left_cancel₀ h0 (by rw [p1,q3]; ring)
  have q2 : v 2 = 0 := mul_left_cancel₀ h0 (by rw [p2,q5,q3,q4,q6,q7]; ring)
  have q0 : v 0 = 0 := by
    have e : (z-1)*v 0 = 0 := by rw [sub_mul,p0,q1,q2,q3]; ring
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr h1)
  exact ne (all_states v q0 q1 q2 q3 q4 (q5.trans q3) q6 q7 q8 q9 (q10.trans q9)
    q11 q12 (q13.trans q3) (q14.trans q9))

private theorem of_int [CharZero K] (n : ℤ) (xs : List ℤ)
    (nonzero : entry xs 0 ≠ 0) (eq : ∀ s, n*entry xs s = act (entry xs) s) : Eigen (n:K) := by
  let v : State → K := fun s => (entry xs s : K)
  refine ⟨v,fun he => nonzero (Int.cast_eq_zero.mp (show (entry xs 0 : K) = 0 from
    congrFun he 0)),?_⟩
  intro s
  have e := congrArg (fun a : ℤ => (a:K)) (eq s)
  simp only [act,Int.cast_mul,Int.cast_add] at e
  exact e

set_option maxRecDepth 3000 in
theorem spectrum [CharZero K] (z : K) :
    Eigen z ↔ z = 5 ∨ z = 3 ∨ z = 1 ∨ z = 0 ∨ z = -1 := by
  refine ⟨restrict_eigen,?_⟩
  rintro (rfl|rfl|rfl|rfl|rfl)
  · simpa using of_int (K := K) 5 [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
      (by decide) (by decide +kernel)
  · simpa using of_int (K := K) 3 [15,10,4,6,0,6,0,0,0,6,6,0,0,6,6]
      (by decide) (by decide +kernel)
  · simpa using of_int (K := K) 1 [1] (by decide) (by decide +kernel)
  · simpa using of_int (K := K) 0 [-2,1] (by decide) (by decide +kernel)
  · simpa using of_int (K := K) (-1) [-1,0,2,0,0,0,-2,0,0,2,-2,2] (by decide)
      (by decide +kernel)

end Greedy.Hidden
