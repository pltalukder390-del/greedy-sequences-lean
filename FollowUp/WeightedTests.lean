module

public import FollowUp.WeightedScores

/-!
# A finite criterion for backwards uniqueness

All inequalities are on integer coefficients. The column at index zero
of the larger form must be positive, but the two slopes may be equal.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Weighted
open Several Thirds

structure Test (F G : Form) : Prop where
  f : Rule F
  g : Rule G
  active : 0 < G.c 0
  spacing : 2*G.c 0 < F.slope
  early : 2*F.c 0 < moment F
  margin : 2*max (F.c 0) (G.c 0) < origin G-origin F
  major : ∀ k, mass F k ≤ mass G k

variable {F G : Form} {a v : ℕ → ℤ}

theorem mass_iff : (∀ k, mass F k ≤ mass G k) ↔
    ∀ v : ℕ → ℤ, 0 ≤ v 0 → Monotone v → score F v ≤ score G v := by
  refine ⟨fun h _ p t => dominate h p t,?_⟩
  intro h k
  apply h (fun i => if k ≤ i then 1 else 0) (by split <;> omega)
  intro i j ij
  dsimp only
  split_ifs <;> omega

theorem natural (F : Form) (a : ℕ → ℤ) (u : ℕ) :
    F.value a u = score F (fun i => a (u+i)) := rfl

theorem lower_bound (m : ∀ k, mass F k ≤ mass G k) (inc : StrictMono a) (pos : 0 < a 0)
    (u : ℕ) : origin G-origin F ≤ G.value a u - F.value a u := by
  let d := fun i : ℕ => a (u+i) - (i+1:ℤ)
  have nonnegative : 0 ≤ d 0 := by
    have := inc.monotone (Nat.zero_le (u+0))
    unfold d
    omega
  have monotone : Monotone d := by
    apply monotone_nat_of_le_succ
    intro n
    have := inc (show u+n < u+(n+1) by omega)
    unfold d
    omega
  have expand (T : Form) : T.value a u = origin T+score T d := by
    rw [natural,origin,← score_add]
    congr 1
    funext n
    unfold d
    omega
  have := dominate m nonnegative monotone
  rw [expand,expand]
  omega

namespace Test
variable (p : Test F G)
include p

theorem first : 0 ≤ F.c 0 := p.f.nonnegative 0 p.f.wide

theorem slopes : 3 ≤ F.slope ∧ F.slope ≤ G.slope := by
  have v := p.major 0
  rw [mass_zero,mass_zero] at v
  have := p.active
  have := p.spacing
  omega

theorem ahead (inc : StrictMono a) (pos : 0 < a 0) (u : ℕ) :
    F.value a u + 2*max (F.c 0) (G.c 0) < G.value a u := by
  have := lower_bound p.major inc pos u
  have := p.margin
  omega

theorem larger (inc : StrictMono a) (pos : 0 < a 0) (u : ℕ) :
    F.value a u < G.value a u := by
  have := p.active
  have := p.ahead inc pos u
  omega

end Test

theorem start_lt (p : Rule F) (inc : StrictMono a) (pos : ∀ i, 0 < a i) (u : ℕ) :
    a u < F.value a u :=
  (inc.monotone (show u ≤ u+F.d by omega)).trans_lt
    (p.forward.above a pos u _ (pos _))

end Greedy.Weighted
