module

public import FollowUp.OrderCompare

/-!
# A finite interval certificate for the continuous criterion
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Ordered
open Finset Several

variable {Q : Form} {t u : ℝ} {n D : ℕ}

theorem growth (Q : Form) (ht : 0≤t) (h : t≤u) (hu : u≤1) (m : ℕ) :
    env Q t m ≤ env Q u m ∧
      env Q u m-env Q t m ≤ (u-t)*(weight Q m:ℝ) := by
  induction m with
  | zero => simp [env,weight]
  | succ m ih =>
    have h1 := mul_le_mul_of_nonneg_right h (le_max_right ((pref Q m:ℝ)-env Q t m) 0)
    have hu0 := ht.trans h
    constructor
    · have h2 : env Q t (m+1) ≤ env Q t m+u*max ((pref Q m:ℝ)-env Q t m) 0 := by
        rw [env]
        exact add_le_add (le_refl _) h1
      refine h2.trans ?_
      rw [env_step _ hu0,mul_max_of_nonneg _ _ hu0,add_max,mul_zero,add_zero]
      apply max_le
      · refine le_max_of_le_right ?_
        linarith [mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr hu)]
      exact le_max_of_le_left ih.1
    have wm : weight Q (m+1) = weight Q m+max (pref Q m) 0 := sum_range_succ _ _
    have a := max_le_max (sub_le_sub_left ih.1 (pref Q m:ℝ)) (le_refl (0:ℝ))
    have b := max_le_max (sub_le_self (pref Q m:ℝ) (env_nonneg ht Q m)) (le_refl (0:ℝ))
    rw [env,env,wm]
    push_cast
    linarith [ih.2,mul_le_mul_of_nonneg_left a hu0,
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h)]

/-- Lower bound for the margin throughout an interval. -/
def floorOn (Q : Form) (x y : ℝ) :=
  (Q.last:ℝ)*x+(1-x)-env Q y (Q.d-1)*(1-x)

theorem interval {x y : ℝ} (z : 0<Q.last)
    (hx : 0≤x) (lo : x≤t) (hi : t≤y) (hy : y≤1) :
    floorOn Q x y≤margin Q t := by
  have hz : 1≤(Q.last:ℝ) := by exact_mod_cast (show 1≤Q.last by omega)
  have e := (growth Q (hx.trans lo) hi hy (Q.d-1)).1
  have b := mul_le_mul e (sub_le_sub_left lo 1) (sub_nonneg.mpr (hi.trans hy))
    (env_nonneg ((hx.trans lo).trans hi) _ _)
  unfold margin floorOn
  linarith [mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr lo)]

theorem losses {x y : ℝ} (hx : 0≤x) (hy : y≤1) (h : x≤y) :
    margin Q x-(y-x)*(mass Q:ℝ) ≤ floorOn Q x y := by
  obtain ⟨u,v⟩ := growth Q hx h hy (Q.d-1)
  have e : weight Q (Q.d-1)=mass Q := rfl
  rw [e] at v
  unfold margin floorOn
  linarith [mul_nonneg (sub_nonneg.mpr u) hx]

theorem cover (hn : 0<n) (ht : 0≤t) (hu : t≤1) :
    ∃ i : ℕ, i<n ∧ (i:ℝ)/n≤t ∧ t≤((i:ℝ)+1)/n := by
  have nr : 0<(n:ℝ) := by exact_mod_cast hn
  have aux (m : ℕ) (hm : 0<m) (hm' : t*n≤(m:ℝ)) :
      ∃ i : ℕ, i<m ∧ (i:ℝ)≤t*n ∧ t*n≤(i:ℝ)+1 := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [Nat.cast_succ] at hm'
      by_cases b : (m:ℝ)≤t*n
      · exact ⟨m,by omega,b,hm'⟩
      have pos : 0<m := by
        by_contra! h
        have := mul_nonneg ht nr.le
        rw [show m=0 by omega,Nat.cast_zero] at b
        contradiction
      obtain ⟨i,l,w⟩ := ih pos (le_of_not_ge b)
      exact ⟨i,by omega,w⟩
  obtain ⟨i,l,w,v⟩ := aux n hn (by simpa using mul_le_mul_of_nonneg_right hu nr.le)
  exact ⟨i,l,(div_le_iff₀ nr).mpr w,(le_div_iff₀ nr).mpr v⟩

structure Mesh (Q : Form) (n D : ℕ) : Prop where
  scale : 0<D
  grid : 0<n
  gap : ∀ i : ℕ, i<n → 1≤D*floorOn Q ((i:ℝ)/n) (((i:ℝ)+1)/n)

theorem sound (z : 0<Q.last) (h : Mesh Q n D) : Criterion Q D := by
  refine ⟨h.scale,?_⟩
  intro t ht hu
  obtain ⟨i,hi,l,u⟩ := cover h.grid ht hu
  have v : ((i:ℝ)+1)/n≤1 := by
    rw [div_le_iff₀ (show 0<(n:ℝ) by exact_mod_cast h.grid),one_mul]
    exact_mod_cast (show i+1≤n by omega)
  exact (h.gap i hi).trans
    (mul_le_mul_of_nonneg_left (interval z (by positivity) l u v) (by positivity))

theorem necessary (c : Criterion Q D) (hn : 0<n)
    (big : 2*(D:ℤ)*mass Q≤n) : Mesh Q n (2*D) := by
  have d := c.pos
  have nr : 0<(n:ℝ) := by exact_mod_cast hn
  refine ⟨by omega,hn,?_⟩
  intro i hi
  have v : ((i:ℝ)+1)/n≤1 := by
    rw [div_le_iff₀ nr,one_mul]
    exact_mod_cast (show i+1≤n by omega)
  have u : (i:ℝ)/n≤((i:ℝ)+1)/n := div_le_div_of_nonneg_right (by linarith) nr.le
  have a := c.gap _ (by positivity) (u.trans v)
  have b := losses (Q:=Q) (by positivity) v u
  have e : ((i:ℝ)+1)/n-(i:ℝ)/n=1/n := by rw [← sub_div]; congr 1; ring
  rw [e] at b
  have q : 2*(D:ℝ)*mass Q≤n := by exact_mod_cast big
  have gain := mul_le_mul_of_nonneg_right q (show (0:ℝ)≤1/n by positivity)
  rw [mul_div_cancel₀ _ nr.ne'] at gain
  push_cast
  linarith [mul_le_mul_of_nonneg_left b (show 0≤(D:ℝ) by positivity)]

end Greedy.Mixed.Ordered
