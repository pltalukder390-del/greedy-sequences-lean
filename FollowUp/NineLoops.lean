module

public import FollowUp.NineQuotient
public import Conjectures.Traps.Tails

/-!
# Two pairs of indices at the same distance obstruct every eventual period
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

namespace Loops
variable {A : ℕ → Prop} {K : ℕ → ℕ} {t p u v d B a x r : ℕ}

/-- At every index at least u, repeating a period copies the length-p
block starting at u. The second position can be shifted by the same amount. -/
theorem copy (h : ∀ n≥t, A n ↔ A (n+p)) (l : t≤u) (m : u≤v)
    (w : 0<p) (e : ∀ i<p, A (u+i) ↔ A (u+d+i)) : A v ↔ A (v+d) := by
  have iter (n k : ℕ) (b : t≤n) : A n ↔ A (n+p*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact ih.trans (h _ (by omega))
  let i := (v-u)%p
  let k := (v-u)/p
  have z : i+p*k=v-u := Nat.mod_add_div _ _
  have f := iter (u+i) k (by omega)
  have g := iter (u+d+i) k (by omega)
  rw [show u+i+p*k=v by omega] at f
  rw [show u+d+i+p*k=v+d by omega] at g
  exact f.symm.trans ((e i (Nat.mod_lt _ w)).trans g)

/-- Equality of keys propagates from single digits to an arbitrary fixed
number of ternary digits, with all leading zeros permitted. -/
theorem block (next : ∀ i j, K i=K j → ∀ z<3, K (3*i+z)=K (3*j+z)) (b : ℕ)
    (i j : ℕ) (e : K i=K j) (z : ℕ) (l : z<3^b) :
    K (3^b*i+z)=K (3^b*j+z) := by
  induction b generalizing z with
  | zero =>
    rw [pow_zero] at l
    simpa [show z=0 by omega] using e
  | succ b ih =>
    rw [pow_succ'] at l ⊢
    have m := next _ _ (ih (z/3) (by omega)) (z%3) (by omega)
    simp only [mul_add,add_assoc,Nat.div_add_mod,←mul_assoc] at m
    exact m

/-- For each n there is an agreement block of length greater than n starting
after n, and a later copy of the two designated keys at the scaled distance. -/
theorem magnify (b : 1<B) (l : 0<a) (le : a≤x) (s : r<B)
    (child : ∀ i j, K i=K j → ∀ z<B, K (B*i+z)=K (B*j+z))
    (eq : K a=K (a+d)) (f : K (B*x+r)=K x) (g : K (B*(x+d)+r)=K (x+d))
    (n : ℕ) :
    ∃ u v D L : ℕ, n<L ∧ n<u ∧ u≤v ∧ (∀ i<L, K (u+i)=K (u+D+i)) ∧
      K v=K x ∧ K (v+D)=K (x+d) := by
  induction n with
  | zero =>
    exact ⟨a,x,d,1,by decide,l,le,
      fun i w => by simpa [show i=0 by omega] using eq,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u,v,D,L,w,h,e,c,y,z⟩ := ih
    have twice (i : ℕ) : 2*i≤B*i := Nat.mul_le_mul_right _ b
    refine ⟨B*u,B*v+r,B*D,B*L,by have := twice L; omega,by have := twice u; omega,
      le_trans (Nat.mul_le_mul_left B e) (Nat.le_add_right ..),?_,(child _ _ y _ s).trans f,?_⟩
    · intro i m
      have j : i/B<L := (Nat.div_lt_iff_lt_mul (by omega : 0<B)).mpr (by rwa [mul_comm])
      have E := child _ _ (c _ j) (i%B) (Nat.mod_lt i (by omega))
      simp only [mul_add,add_assoc,Nat.div_add_mod] at E
      simpa only [add_assoc] using E
    have E := (child _ _ z _ s).trans g
    rwa [mul_add,add_right_comm] at E

end Loops

namespace Loops

theorem obstruction {A : ℕ → Prop} {K : ℕ → ℕ} {d b a x r : ℕ}
    (next : ∀ i j, K i=K j → ∀ z<3, K (3*i+z)=K (3*j+z))
    (out : ∀ i j, K i=K j → (A i ↔ A j))
    (two : 1<3^b) (l : 0<a) (le : a≤x) (s : r<3^b)
    (eq : K a=K (a+d)) (f : K (3^b*x+r)=K x)
    (g : K (3^b*(x+d)+r)=K (x+d)) (bad : ¬(A x ↔ A (x+d))) :
    ¬ Trap.Eventual A := by
  rintro ⟨t,p,w,h⟩
  obtain ⟨u,v,D,L,m,n,e,c,y,z⟩ := magnify two l le s (block next b) eq f g (t+p)
  have o := copy (d:=D) h (by omega : t≤u) e w (fun i k => out _ _ (c i (by omega)))
  exact bad ((out _ _ y).symm.trans (o.trans (out _ _ z)))

theorem not_gaps {a : ℕ → ℤ} (inc : StrictMono a)
    (h : ¬Trap.Eventual (fun n => Occurs a n)) : ¬ PeriodicGaps a := by
  intro v
  obtain ⟨_,_,_,t,l,e⟩ := Trap.shift_of_gaps inc v
  exact h (Trap.periodic_of_match l (e.tail t l))

end Loops

end Greedy.Ternary
