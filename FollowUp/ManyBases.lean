module

public import FollowUp.ManyInverse

/-!
# Minimal coverings of a punctured progression by points and tails
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Many
open Finset Several Mirror Coincidence Twelve

/-- Retain exactly one tail starting at t, and a separate parameter for every
earlier position not supplied by the nonnegative rule. -/
def cut (t : ℕ) : Set ℤ :=
  {h | h = 1 ∨ h = ray t ∨ ∃ j, j < t ∧ Need j ∧ h = point j}

/-- This presentation has no tail parameter at all. -/
def points : Set ℤ := {h | h = 1 ∨ ∃ j, Need j ∧ h = point j}

def Basis (T : Set ℤ) := T = points ∨ ∃ t, T = cut t

variable {T U : Set ℤ} {j t u : ℕ}

theorem ray_mem_cut : ray u ∈ cut t ↔ u = t := by
  change ray u = 1 ∨ ray u = ray t ∨ (∃ j, j < t ∧ Need j ∧ ray u = point j) ↔ _
  unfold ray point
  constructor
  · rintro (a|a|⟨j,_,_,a⟩) <;> omega
  rintro rfl
  exact Or.inr (Or.inl rfl)

theorem ray_not_points (u : ℕ) : ray u ∉ points := by
  rintro (a|⟨j,_,a⟩)
  · unfold ray at a; omega
  unfold point ray at a; omega

theorem point_mem_cut : point j ∈ cut t ↔ j < t ∧ Need j := by
  constructor
  · rintro (a|a|⟨i,l,e,a⟩)
    · unfold point at a; omega
    · unfold point ray at a; omega
    unfold point at a
    rwa [show j = i by omega,and_iff_right l]
  rintro ⟨l,e⟩
  exact Or.inr (Or.inr ⟨j,l,e,rfl⟩)

theorem points_not_cut (t : ℕ) : ¬ points ⊆ cut t := by
  intro sub
  have mem : point (3*t) ∈ points :=
    Or.inr ⟨3*t,by unfold Need; omega,rfl⟩
  have := (point_mem_cut.mp (sub mem)).1
  omega

theorem basis_incomparable (a : Basis U) (b : Basis T) (sub : U ⊆ T) : T = U := by
  rcases a with rfl|⟨u,rfl⟩ <;> rcases b with rfl|⟨t,rfl⟩
  · rfl
  · exact (points_not_cut t sub).elim
  · exact (ray_not_points u (sub (ray_mem_cut.mpr rfl))).elim
  have eq : u = t := ray_mem_cut.mp (sub (ray_mem_cut.mpr rfl))
  rw [eq]

theorem Basis.full (b : Basis T) : Clean T ∧ 1 ∈ T ∧ Supplied T := by
  rcases b with rfl|⟨t,rfl⟩
  · refine ⟨?_,Or.inl rfl,fun j n => Or.inl (Or.inr ⟨j,n,rfl⟩)⟩
    rintro h (rfl|⟨j,_,rfl⟩)
    · decide
    unfold point; omega
  refine ⟨?_,Or.inl rfl,?_⟩
  · rintro h (rfl|rfl|⟨j,_,_,rfl⟩)
    · decide
    · unfold ray; omega
    unfold point; omega
  intro j n
  rcases lt_or_ge j t with l|l
  · exact Or.inl (point_mem_cut.mpr ⟨l,n⟩)
  exact Or.inr ⟨t,l,ray_mem_cut.mpr rfl⟩

theorem extract_basis (one : 1 ∈ T) (fill : Supplied T) : ∃ U, Basis U ∧ U ⊆ T := by
  classical
  by_cases existsRay : ∃ t, ray t ∈ T
  · let t := Nat.find existsRay
    refine ⟨cut t,Or.inr ⟨t,rfl⟩,?_⟩
    rintro h (rfl|rfl|⟨j,lt,n,rfl⟩)
    · exact one
    · exact Nat.find_spec existsRay
    rcases fill j n with m|⟨u,l,m⟩
    · exact m
    exact (Nat.find_min existsRay (l.trans_lt lt) m).elim
  refine ⟨points,Or.inl rfl,?_⟩
  rintro h (rfl|⟨j,n,rfl⟩)
  · exact one
  rcases fill j n with m|⟨u,_,m⟩
  · exact m
  exact (existsRay ⟨u,m⟩).elim

end Greedy.Many
