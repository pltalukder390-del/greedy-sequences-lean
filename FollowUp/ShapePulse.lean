module

public import FollowUp.ShapeWindows

/-!
# One missing value determines the entire record
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

variable {p : Shape} {a : ℕ → ℤ} {n x g i j : ℤ}

theorem Realizes.alone (h : Realizes p a) (px : 0<x) (l : 0≤g) (u : g≤p.span)
    (z : Hole a (x+g)) (lo : x≤i) (hi : i≤x+p.span) : Hole a i ↔ i=x+g := by
  have := p.width
  constructor
  · intro e
    rcases lt_trichotomy i (x+g) with le|eq|gt
    · have := h.far (by omega) le e z
      omega
    · exact eq
    have := h.far (by omega) gt z e
    omega
  · exact fun eq => eq.symm ▸ z

theorem Realizes.only (h : Realizes p a) (px : 0<x) (l : 0≤g) (u : g≤p.span)
    (z : Hole a (x+g)) (lo : x≤i) (hi : j≤x+p.span) : Any a i j ↔ i≤x+g ∧ x+g≤j := by
  constructor
  · rintro ⟨y,L,H,m⟩
    have := (h.alone px l u z (lo.trans L) (H.trans hi)).mp m
    omega
  exact fun v => ⟨_,v.1,v.2,z⟩

theorem Realizes.wet (h : Realizes p a) (pos : 0<n-p.A) (l : 0≤g) (u : g≤p.span)
    (z : Hole a (n-p.A+g)) : raw p a n=pulse p g := by
  have := p.width
  have := p.first
  have := p.tight
  have := p.first_lower
  have := p.dpos
  have high : p.firstHole≤n-p.A+g :=
    le_of_not_gt fun v => h.before (by omega) v z
  have H : Hole a n ↔ g=p.A := by
    rw [h.alone pos l u z (by omega) (by omega)]
    omega
  have prev : Shifted p a (n-p.A-1) ↔ g<p.d := by
    unfold Shifted
    rw [h.only pos l u z (by omega) (by omega)]
    omega
  have clear : Clear p a (n-p.A) ↔ g=p.d+1 := by
    unfold Clear
    rw [h.only pos l u z (by omega) (by omega)]
    omega
  have mid : Shifted p a (n-p.A) ↔ 1≤g ∧ g≤p.d := by
    unfold Shifted
    rw [h.only pos l u z (by omega) (by omega)]
    omega
  have next : (p.gateQ ∧ Clear p a (n-p.A+1)) ↔ p.gateQ ∧ g=0 := by
    by_cases q : p.gateQ
    · have := p.next_width (Or.inl q)
      simp only [q,true_and,Clear]
      rw [h.only pos l u z (by omega) (by omega)]
      omega
    simp [q]
  have last : (p.gateN ∧ Shifted p a (n-p.A+1)) ↔ p.gateN ∧ 2≤g := by
    by_cases q : p.gateN
    · have := p.next_width (Or.inr q)
      simp only [q,true_and,Shifted]
      rw [h.only pos l u z (by omega) (by omega)]
      omega
    simp [q]
  simp only [raw,pulse,H,prev,clear,mid,next,last]

end Greedy.Lag.Below
