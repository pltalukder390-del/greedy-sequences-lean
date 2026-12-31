module

public import FollowUp.ShapePulse

/-!
# A list of at most ten witnesses independent of the base
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

namespace Shape

def alt (p : Shape) := if p.A=1 then p.d-1 else 1

noncomputable def roster (p : Shape) : Finset Code :=
  {start p,calm p,if 2≤p.A then blank else calm p,if 1≤p.A then early p else calm p,
   pulse p 0,pulse p 1,pulse p p.A,pulse p p.alt,pulse p p.d,pulse p p.span}

variable (p : Shape) {g : ℤ}

theorem choice : 0≤p.alt ∧ p.alt≤p.span := by
  have := p.width
  have := p.dpos
  unfold alt
  split <;> omega

theorem include_pulse (lo : 0≤g) (hi : g≤p.span) : pulse p g ∈ p.roster := by
  have := p.width
  have := p.first
  have := p.tight
  have := p.dpos
  by_cases g₀ : g=0
  · simp [roster,g₀]
  by_cases g₁ : g=1
  · simp [roster,g₁]
  by_cases gA : g=p.A
  · simp [roster,gA]
  by_cases gD : g=p.d
  · simp [roster,gD]
  by_cases gS : g=p.span
  · simp [roster,gS]
  have base : 2≤g ∧ g<p.d := by omega
  by_cases t : p.gateN
  · have eq : pulse p g=pulse p p.d := by
      have := p.last_left t
      simp only [pulse,Code.mk.injEq,yes_eq,true_and]
      grind
    rw [eq]
    simp [roster]
  have al : 1≤p.alt ∧ p.alt<p.d ∧ p.alt≠p.A := by
    unfold alt
    split <;> omega
  have eq : pulse p g=pulse p p.alt := by
    simp only [pulse,Code.mk.injEq,yes_eq,true_and]
    grind
  rw [eq]
  simp [roster]

end Shape

variable {p : Shape} {a : ℕ → ℤ} {n g : ℤ}

theorem Realizes.inside (h : Realizes p a) (pn : 0≤n) : state p a n ∈ p.roster := by
  by_cases nn : n=0
  · simp [state,nn,Shape.roster]
  rw [state,ite_eq_right nn]
  by_cases e : n≤p.A
  · rw [h.small (by omega) e]
    split
    next eq =>
      have f : 1≤p.A := by omega
      simp [Shape.roster,f]
    next eq =>
      have f : 2≤p.A := by omega
      simp [Shape.roster,f]
  by_cases v : Any a (n-p.A) (n-p.A+p.span)
  · obtain ⟨i,l,u,b⟩ := v
    let g := i-(n-p.A)
    have e : n-p.A+g=i := by unfold g; omega
    rw [h.wet (g:=g) (by omega) (by omega) (by omega) (by rwa [e])]
    exact p.include_pulse (by omega) (by omega)
  rw [dry (by omega) v]
  simp [Shape.roster]

def Seen (p : Shape) (a : ℕ → ℤ) (k : Code) := ∃ n : ℕ, state p a n=k

theorem seen_at {k : Code} (pn : 0<n) (h : raw p a n=k) : Seen p a k := by
  refine ⟨n.toNat,?_⟩
  rw [Int.toNat_of_nonneg pn.le,state,ite_eq_right pn.ne',h]

theorem Realizes.seen_pulse (h : Realizes p a) (l : 0≤g) (r : g≤p.span) :
    Seen p a (pulse p g) := by
  have := p.width
  have := p.first_lower
  have := p.first
  have := p.dpos
  apply seen_at (n:=p.firstHole-g+p.A) (by omega)
  apply h.wet (by omega) l r
  rw [show p.firstHole-g+p.A-p.A+g=p.firstHole by omega]
  exact h.first

theorem Realizes.seen_calm (h : Realizes p a) : Seen p a (calm p) := by
  have := p.first
  have := p.first_lower
  have := p.dpos
  have := p.width
  apply seen_at (n:=1+p.A) (by omega)
  apply dry (by omega)
  rintro ⟨i,l,r,z⟩
  exact h.before (by omega) (by omega) z

theorem Realizes.roster (h : Realizes p a) : Complete p a p.roster := by
  refine ⟨fun n => h.inside (by omega),?_⟩
  intro k hk
  have := p.first
  have := p.tight
  have := p.width
  have := p.dpos
  simp only [Shape.roster,mem_insert,mem_singleton] at hk
  change Seen p a k
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,by simp [state]⟩
  · exact h.seen_calm
  · split
    next e =>
      apply seen_at (n:=1) (by omega)
      rw [h.small (by omega) (by omega),ite_eq_right (show (1:ℤ) ≠ p.A by omega)]
    exact h.seen_calm
  · split
    next e =>
      apply seen_at (n:=p.A) (by omega)
      rw [h.small (by omega) le_rfl,ite_eq_left rfl]
    exact h.seen_calm
  · exact h.seen_pulse le_rfl (by omega)
  · exact h.seen_pulse (by omega) (by omega)
  · exact h.seen_pulse (by omega) (by omega)
  · exact h.seen_pulse p.choice.1 p.choice.2
  · exact h.seen_pulse (by omega) (by omega)
  · exact h.seen_pulse (by omega) le_rfl

end Greedy.Lag.Below
