module

public import FollowUp.StairLocal

/-!
# A finite state space for membership, with tagged small centers
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

abbrev State (R : ℕ) := Fin (R+1) × (Fin (2*R+1) → Bool)

noncomputable def key (a : ℕ → ℕ) (R p : ℕ) : State R := by
  classical
  exact (⟨min p R,by omega⟩,fun t => decide (Hit a (p+t.val-R)))

variable {a b : ℕ → ℕ} {s d c B X R p q r : ℕ}

theorem key_read (e : key a R p = key a R q) (i : ℕ) (hi : i ≤ 2*R) :
    Hit a (p+i-R) ↔ Hit a (q+i-R) := by
  classical
  have h := congrArg (fun u : State R => u.2 ⟨i,by omega⟩) e
  simpa [key] using h

theorem key_cases (e : key a R p = key a R q) :
    p=q ∨ R ≤ p ∧ R ≤ q ∧ Same a R p q := by
  have t := congrArg (fun u : State R => u.1.val) e
  change min p R = min q R at t
  by_cases eq : p = q
  · exact Or.inl eq
  have l : R ≤ p := by omega
  have r : R ≤ q := by omega
  refine Or.inr ⟨l,r,?_⟩
  intro x y u v
  unfold Close at u
  have f := key_read e (x+R-p) (by omega)
  rwa [show p+(x+R-p)-R=x by omega,show q+(x+R-p)-R=y by omega] at f

theorem key_make (l : R ≤ p) (r : R ≤ q) (u : Same a R p q) :
    key a R p = key a R q := by
  classical
  apply Prod.ext
  · exact Fin.ext (show min p R = min q R by omega)
  funext i
  have b := i.isLt
  have f := u (p+i.val-R) (q+i.val-R) (by unfold Close; omega) (by omega)
  simp [key,f]

theorem key_output (e : key a R p = key a R q) : Hit a p ↔ Hit a q := by
  simpa using key_read e R (by omega)

theorem Run.key_step (h : Run s d c b a) (zone : Zone a B X)
    (e : key a (radius d c B) p = key a (radius d c B) q) (v : r < s)
    (left : s*p+r+radius d c B ≤ X) (right : s*q+r+radius d c B ≤ X) :
    key a (radius d c B) (s*p+r) = key a (radius d c B) (s*q+r) := by
  rcases key_cases e with eq|⟨l,r',u⟩
  · rw [eq]
  have t : c < radius d c B := by unfold radius; omega
  have p0 := center_high (r := r) h.size t l
  have q0 := center_high (r := r) h.size t r'
  exact key_make (by omega) (by omega)
    (h.child zone (by unfold radius; omega) t v l r' left right u)

theorem Run.automatic (h : Run s d c b a) (u : Bounded a) : Automatic s (Hit a) := by
  obtain ⟨B,g⟩ := u
  apply automatic_of_key h.size (key a (radius d c B)) (fun _ _ e => key_output e)
  intro p q e r
  let X := max (s*p+r.val+radius d c B) (s*q+r.val+radius d c B)
  exact h.key_step (X := X) (fun i _ => g i) e r.isLt (le_max_left _ _) (le_max_right _ _)

theorem Run.automatic_iff (h : Run s d c b a) :
    Automatic s (Hit a) ↔ Bounded a :=
  ⟨fun u => h.quadratic.automatic_bounded h.inc u,h.automatic⟩

end Greedy.Stair
