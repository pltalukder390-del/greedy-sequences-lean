module

public import FollowUp.ManyDistinct

/-!
# One triple, every finite size, and a unique infinite minimal presentation
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Many
open Finset Several Mirror Coincidence Twelve

variable {P : Form} {T : Set ℤ}

def Size (P : Form) (T : Set ℤ) (n : ℕ) : Prop :=
  Minimal P T nonet ∧ (insert P (signedSet T)).Finite ∧
    (insert P (signedSet T)).ncard = n

theorem arity (p : Positive P) (n : ℕ) :
    Size P T (n+3) ↔ Two P 1 2 ∧ ∃ t, T = cut t ∧ t-t/3 = n := by
  constructor
  · rintro ⟨m,f,num⟩
    have fin := (actual_finite m.1).mp f
    rw [actual_size p m.1 fin] at num
    rcases (minimal_nine p).mp m with ⟨_,rfl⟩|⟨w,rfl|⟨t,rfl⟩⟩
    · rw [Set.ncard_singleton] at num; omega
    · exact (points_infinite fin).elim
    rw [cut_size] at num
    exact ⟨w,t,rfl,by omega⟩
  rintro ⟨w,t,rfl,e⟩
  have m := basis_minimal (T := cut t) p w (Or.inr ⟨t,rfl⟩)
  exact ⟨m,(actual_finite m.1).mpr (cut_fin t),by
    rw [actual_size p m.1 (cut_fin t),cut_size]; omega⟩

theorem pair (p : Positive P) :
    Size P T 2 ↔ LagTwo P ∧ T = {1} := by
  constructor
  · rintro ⟨m,f,num⟩
    have fin := (actual_finite m.1).mp f
    rw [actual_size p m.1 fin] at num
    rcases (minimal_nine p).mp m with u|⟨_,rfl|⟨t,rfl⟩⟩
    · exact u
    · exact (points_infinite fin).elim
    rw [cut_size] at num; omega
  rintro ⟨w,rfl⟩
  have m := (minimal_nine (T := {1}) p).mpr (Or.inl ⟨w,rfl⟩)
  have f := Set.finite_singleton (1 : ℤ)
  exact ⟨m,(actual_finite m.1).mpr f,by rw [actual_size p m.1 f,Set.ncard_singleton]⟩

theorem cut_zero : cut 0 = {1,4} := by
  ext h
  simp [cut,ray]

theorem triple (p : Positive P) :
    Size P T 3 ↔ Two P 1 2 ∧ T = {1,4} := by
  rw [arity p 0]
  constructor
  · rintro ⟨w,t,rfl,e⟩
    rw [show t = 0 by omega,cut_zero]
    exact ⟨w,rfl⟩
  rintro ⟨w,rfl⟩
  exact ⟨w,0,cut_zero.symm,by decide⟩

theorem even (p : Positive P) (u : ℕ) :
    Size P T (2*u+4) ↔ Two P 1 2 ∧ T = cut (3*u+1) := by
  rw [show 2*u+4 = 2*u+1+3 by omega,arity p]
  constructor
  · rintro ⟨w,t,rfl,e⟩
    exact ⟨w,congrArg cut (by omega)⟩
  rintro ⟨w,rfl⟩
  exact ⟨w,_,rfl,by omega⟩

theorem odd (p : Positive P) (u : ℕ) :
    Size P T (2*u+5) ↔ Two P 1 2 ∧ (T = cut (3*u+2) ∨ T = cut (3*u+3)) := by
  rw [show 2*u+5 = 2*u+2+3 by omega,arity p]
  constructor
  · rintro ⟨w,t,rfl,e⟩
    rcases (show t = 3*u+2 ∨ t = 3*u+3 by omega) with rfl|rfl
    · exact ⟨w,Or.inl rfl⟩
    exact ⟨w,Or.inr rfl⟩
  rintro ⟨w,rfl|rfl⟩ <;> exact ⟨w,_,rfl,by omega⟩

theorem cut_injective : Function.Injective cut := by
  intro t u eq
  have m : ray t ∈ cut t := ray_mem_cut.mpr rfl
  rw [eq] at m
  exact ray_mem_cut.mp m

theorem infinite_iff (p : Positive P) :
    Minimal P T nonet ∧ (insert P (signedSet T)).Infinite ↔
      Two P 1 2 ∧ T = points := by
  constructor
  · rintro ⟨m,inf⟩
    have bad : ¬T.Finite := fun f => inf ((actual_finite m.1).mpr f)
    rcases (minimal_nine p).mp m with ⟨_,rfl⟩|⟨w,rfl|⟨t,rfl⟩⟩
    · exact (bad (Set.finite_singleton _)).elim
    · exact ⟨w,rfl⟩
    exact (bad (cut_fin t)).elim
  rintro ⟨w,rfl⟩
  have m := basis_minimal (T := points) p w (Or.inl rfl)
  exact ⟨m,fun f => points_infinite ((actual_finite m.1).mp f)⟩

end Greedy.Many
