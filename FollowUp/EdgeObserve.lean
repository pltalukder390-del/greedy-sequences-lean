module

public import FollowUp.EdgeData

/-!
# An arbitrary recognizer preserves all observations after a prefix
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Edge
open Finset

open Below

structure Observes {σ : Type} (s : ℤ) (a : ℕ → ℤ) (F : ℤ → σ) : Prop where
  out : ∀ {x y}, 0≤x → 0≤y → F x=F y → (Hole a x ↔ Hole a y)
  test : ∀ {x y}, 0≤x → 0≤y → F x=F y → ∀ k : ℕ, ∀ j : ℤ, 0≤j → j<s^k →
    (Hole a (s^k*x+j) ↔ Hole a (s^k*y+j))

variable {b : ℕ} {s x y i : ℤ} {a : ℕ → ℤ} {σ : Type} {D : DFA (Fin b) σ} {F : ℤ → σ}

theorem preserve_block (eq : (b:ℤ)=s) (lo : 0<s) (g : Meet D x y) (k : ℕ) :
    Block D (s^k*x) (s^k*y) (s^k) := by
  induction k with
  | zero =>
    intro i l r
    rw [pow_zero] at r
    simpa only [pow_zero,one_mul,show i=0 by omega,add_zero] using g
  | succ k ih =>
    rw [pow_succ',mul_assoc,mul_assoc]
    intro j l r
    have m := Int.emod_nonneg j lo.ne'
    have n := Int.emod_lt_of_pos j lo
    have u := Int.emod_add_mul_ediv j s
    rw [add_comm] at u
    have t : j/s<s^k := by
      by_contra! bad
      have := mul_le_mul_of_nonneg_left bad lo.le
      omega
    have e := (ih (j/s) (Int.ediv_nonneg l lo.le) t).step m (by omega)
    rw [eq,mul_add,mul_add,add_assoc,add_assoc,u] at e
    exact e

theorem observe (base : 2≤s) (eq : (b:ℤ)=s) (h : Reads D a) :
    ∃ F : ℤ → σ, Observes s a F := by
  have cover (x : ℤ) : ∃ ds : List (Fin b), readDigits ds=x.toNat :=
    readDigits_surjective (by omega) _
  choose w hw using cover
  let f := fun x => D.eval (w x)
  have g {x y} (px : 0≤x) (py : 0≤y) (u : f x=f y) : Meet D x y :=
    ⟨_,_,by rw [hw,Int.toNat_of_nonneg px],by rw [hw,Int.toNat_of_nonneg py],u⟩
  exact ⟨f,fun l r e => (g l r e).holes h,
    fun l r e k j z t => (preserve_block eq (by omega) (g l r e) k j z t).holes h⟩

theorem Observes.digit (h : Observes s a F) (px : 0≤x) (py : 0≤y)
    (e : F x=F y) (l : 0≤i) (u : i<s) :
    Hole a (s*x+i) ↔ Hole a (s*y+i) := by
  simpa only [pow_one] using h.test px py e 1 i l (by rwa [pow_one])

theorem five [Fintype σ] {x y z u v : σ}
    (a : x≠y) (b : x≠z) (c : x≠u) (d : x≠v) (e : y≠z) (f : y≠u)
    (g : y≠v) (h : z≠u) (j : z≠v) (k : u≠v) : 5≤Fintype.card σ := by
  classical
  have q := card_le_univ ({x,y,z,u,v} : Finset σ)
  simpa [card_insert_of_notMem,a,b,c,d,e,f,g,h,j,k] using q

theorem six [Fintype σ] {x y z u v w : σ}
    (a : x≠y) (b : x≠z) (c : x≠u) (d : x≠v) (e : x≠w) (f : y≠z)
    (g : y≠u) (h : y≠v) (j : y≠w) (k : z≠u) (l : z≠v) (m : z≠w)
    (n : u≠v) (o : u≠w) (p : v≠w) : 6≤Fintype.card σ := by
  classical
  have q := card_le_univ ({x,y,z,u,v,w} : Finset σ)
  simpa [card_insert_of_notMem,a,b,c,d,e,f,g,h,j,k,l,m,n,o,p] using q

end Greedy.Lag.Edge
