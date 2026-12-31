module

public import FollowUp.PhaseValues

/-!
# Every possible value recurs in every sufficiently long interval
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}
variable {z : ℤ}
variable (r : Run (P L h) Q a)
include r

theorem pattern (p : possible L z) :
    ∃ d : ℕ, d≤2 ∧ ∃ v : ℤ, -3≤v ∧ v≤1 ∧ ∀ j,
      ∃ n : ℕ, (n:ℤ)=mark L a (4*j+d)+v ∧ remainder L a n=z := by
  have even (j : ℕ) := mark_values r (i:=4*j) (by omega)
  have odd (j : ℕ) := mark_values r (i:=4*j+2) (by omega)
  rcases p with e|e|e|e|⟨e,f⟩
  · refine ⟨0,by decide,-3,by decide,by decide,fun j => ?_⟩
    obtain ⟨n,u,v⟩ := (even j).1
    rw [Nat.add_zero]
    exact ⟨n,by omega,by omega⟩
  · refine ⟨2,by decide,-3,by decide,by decide,fun j => ?_⟩
    obtain ⟨n,u,v⟩ := (odd j).1
    exact ⟨n,by omega,by omega⟩
  · refine ⟨2,by decide,1,by decide,by decide,fun j => ?_⟩
    obtain ⟨n,u,v⟩ := (odd j).2.1
    exact ⟨n,u,by omega⟩
  · refine ⟨0,by decide,1,by decide,by decide,fun j => ?_⟩
    obtain ⟨n,u,v⟩ := (even j).2.1
    rw [Nat.add_zero]
    exact ⟨n,u,by omega⟩
  refine ⟨0,by decide,-1,by decide,by decide,fun j => ?_⟩
  obtain ⟨n,u,v⟩ := (even j).2.2 f (by omega)
  rw [Nat.add_zero]
  exact ⟨n,by omega,by omega⟩

theorem mark_step (i : ℕ) : mark L a (i+1)-mark L a i≤50*(L:ℤ) := by
  have u := gaps r i
  have v := gaps r (i+1)
  have m := mul_le_mul_of_nonneg_left (show a (i+1+1)-a i≤10 by omega)
    (Int.natCast_nonneg L)
  unfold mark b
  linarith only [m]

theorem mark_origin (i : ℕ) : (i:ℤ)+15≤mark L a i := by
  have u := r.growth i
  have v := r.pos (i+1)
  have e := mul_le_mul_of_nonneg_right (show 5≤(L:ℤ) by omega)
    (show 0≤a i+a (i+1) by omega)
  unfold mark b
  linarith

theorem returns (p : possible L z) (N : ℕ) :
    ∃ n, N≤n ∧ n<N+200*L ∧ remainder L a n=z := by
  classical
  obtain ⟨d,ld,v,lo,hi,atv⟩ := pattern r p
  have someh : ∃ j : ℕ, (N:ℤ)≤mark L a (4*j+d)+v := by
    have := mark_origin r (4*N+d)
    exact ⟨N,by omega⟩
  let j := Nat.find someh
  have start : (N:ℤ)≤mark L a (4*j+d)+v := Nat.find_spec someh
  obtain ⟨n,t,u⟩ := atv j
  refine ⟨n,by omega,?_,u⟩
  cases eq : j with
  | zero =>
    rw [eq,show 4*0+d=d by omega] at t
    have b0 : mark L a 0=15*(L:ℤ) := by
      obtain ⟨e,f,_⟩ := initial r
      change 5*((L:ℤ)*(a 0+a 1))=_
      rw [e,f]
      ring
    have a1 := mark_step r 0
    have a2 := mark_step r 1
    change mark L a 1-mark L a 0≤_ at a1
    change mark L a 2-mark L a 1≤_ at a2
    rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with l|l|l <;> rw [l] at t <;> omega
  | succ k =>
    have prev : ¬(N:ℤ)≤mark L a (4*k+d)+v := Nat.find_min someh (by change k<j; omega)
    have e := Form.rise (p:=mark L a) (x:=4*k+d) (B:=50*(L:ℤ)) 4
      (fun i _ _ => mark_step r i)
    rw [eq,show 4*(k+1)+d=4*k+d+4 by omega] at t
    omega

theorem exact_support (z : ℤ) :
    (∃ n, remainder L a n=z) ↔ possible L z := by
  constructor
  · rintro ⟨n,rfl⟩
    exact only_values r n
  intro p
  obtain ⟨n,_,_,e⟩ := returns r p 0
  exact ⟨n,e⟩

end Greedy.Switch.Phase
