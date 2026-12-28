module

public import Conjectures.Orbit.Theorem

/-!
# Executable least-period and span calculation

Only the current composition and two counters are kept. The decreasing
fuel is an a priori bound. Its exhausted case is unreachable for H > 0.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Orbit

def walk (H : ℕ) : ℕ → Parts → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _ => (0,0)
  | fuel+1, w, t, v =>
      if w = [H] then (2*(t+1),v + weight w)
      else walk H fuel (advance w) (t+1) (v + weight w)

/-- Given p ≥ 2, compute the least gap period and span. -/
def periodSpan (p : ℕ) : ℕ × ℕ :=
  let H := p-1
  walk H (2^(H-1)) (ones H) 0 0

theorem walk_spec {H : ℕ} (hH : 0 < H) (fuel t : ℕ)
    (ht : t < firstReturn H hH) (hf : firstReturn H hH ≤ t+fuel) :
    walk H fuel (atTime H t) t (distance H t) =
      (2*firstReturn H hH,distance H (firstReturn H hH)) := by
  induction fuel generalizing t with
  | zero => omega
  | succ fuel ih =>
    simp only [walk,last_singleton hH ht]
    split
    · next he => rw [← he,distance]
    · next he =>
      rw [← distance,← time_succ]
      exact ih _ (by omega) (by omega)

theorem periodSpan_eq (p : ℕ) (hp : 2 ≤ p) :
    let H := p-1
    let E := firstReturn H (by unfold H; omega)
    periodSpan p = (2*E,distance H E) := by
  intro H E
  have hH : 0 < H := by unfold H; omega
  exact walk_spec hH _ 0 (return_spec hH).1 (by rw [zero_add]; exact return_bound hH)

theorem periodSpan_correct (p : ℕ) (hp : 2 ≤ p) :
    (∃! a, (Unit.backward p (by omega)).Run a) ∧
    (periodSpan p).1 ≤ 2^(p-1) ∧
    ∀ a, (Unit.backward p (by omega)).Run a →
      (∀ i, a (i+1)-a i ≤ (p:ℤ)) ∧ ExactPeriod a p (periodSpan p).1 (periodSpan p).2 := by
  rw [periodSpan_eq p hp]
  have he : ((p:ℤ)-1).toNat = p-1 := by omega
  have h := backward_exact p (by omega)
  dsimp only at h ⊢
  simp only [he] at h
  exact h

end Greedy.Orbit
