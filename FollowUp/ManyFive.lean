module

public import FollowUp.ManyCover

/-!
# The first two holes force a unit rule and one of two positive vectors
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Many
open Finset Several Mirror Coincidence Twelve

variable {P : Form} {T : Set ℤ}

theorem no_five (c : Clean T) : ¬ Hit nonet T 5 := by
  rintro ⟨h,m,i,e⟩
  obtain ⟨l,r⟩ := c h m
  rcases marks9 h i with a|⟨j,k,a⟩ <;> omega

theorem hit_three (c : Clean T) (v : Hit nonet T 3) : 1 ∈ T := by
  obtain ⟨h,m,i,e⟩ := v
  have l := c.up h m
  rcases marks9 h i with a|⟨j,k,a⟩ <;> rwa [← show h = 1 by omega]

theorem five_needs_positive (c : Clean T) : ¬ Generates (signedSet T) nonet := by
  intro g
  have l : nonet 2 < 5 := by decide
  have x := g.least 2 5 l (signed_allowed c.up g.inc l (no_five c))
  exact (show ¬ nonet (2+1) ≤ 5 by decide) x

theorem lower0 (p : Positive P) : nonet P.d < P.value nonet 0 := by
  have s := p.above table9.pos 0 (table9.pos (0+P.d))
  change nonet (0+P.d) < P.value nonet 0 at s
  rwa [zero_add] at s

theorem above_three (p : Positive P) (r : Presents P T nonet) : 3 < P.value nonet 0 := by
  have u := lower0 p
  have w := p.wide
  have f := p.first
  have l := p.last
  have t : nonet 2 = 4 := by decide
  by_contra! small
  have d : P.d = 1 := by
    by_contra! bad
    have := nonet_inc.monotone (show 2 ≤ P.d by omega)
    omega
  rw [two_entries d] at small
  change P.c 0*1 + P.last*2 ≤ 3 at small
  apply r.out p 2
  rw [two_entries d,show P.c 0 = 1 by omega,show P.last = 1 by omega]
  exact ⟨5,by decide⟩

theorem positive_choice (p : Positive P) (r : Presents P T nonet) :
    1 ∈ T ∧ (LagTwo P ∨ Two P 1 2) := by
  have c := clean9 r
  have bigger := above_three p r
  have early (i : ℕ) (l : 0 < i) : 5 < P.value nonet i := by
    have := Mixed.separated p nonet_inc l
    omega
  constructor
  · rcases r.covers p c.up 3 (by decide) (by rw [nonet_spec,s9,r9]; decide)
      with ⟨i,e⟩|hit
    · rcases i with _|i
      · omega
      have := early (i+1) (by omega)
      omega
    exact hit_three c hit
  obtain ⟨i,e⟩ := (r.covers p c.up 5 (by decide)
    (by rw [nonet_spec,s9,r9]; decide)).resolve_right (no_five c)
  have : i = 0 := by by_contra! bad; have := early i (by omega); omega
  subst i
  have w := p.wide
  have f := p.first
  have l := p.last
  have u := lower0 p
  have d : P.d = 1 ∨ P.d = 2 := by
    by_contra! bad
    have := nonet_inc.monotone (show 3 ≤ P.d by omega)
    have : nonet 3 = 7 := by decide
    omega
  rcases d with d|d
  · right
    rw [two_entries d] at e
    change P.c 0*1 + P.last*2 = 5 at e
    by_cases good : P.last = 2
    · exact ⟨d,by omega,good⟩
    exfalso
    apply r.out p 3
    rw [two_entries d,show P.c 0 = 3 by omega,show P.last = 1 by omega]
    exact ⟨13,by decide⟩
  left
  rw [third_terms d] at e
  change P.c 0*1 + P.c 1*2 + P.last*4 = 5 at e
  have := p.nonneg 1 (by omega)
  exact ⟨d,by omega,by omega,by omega⟩

end Greedy.Many
