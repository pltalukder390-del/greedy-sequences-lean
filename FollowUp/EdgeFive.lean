module

public import FollowUp.EdgeResidue

/-!
# Five different states when the last coefficient is one
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Edge
open Finset

variable {p : Params} {a : ℕ → ℤ} {σ : Type} [Fintype σ] {F : ℤ → σ}

theorem Data.five (h : Data p a) (q : Observes p.s a F) (w : 3≤p.s) (v : p.v=1) :
    5 ≤ Fintype.card σ := by
  obtain ⟨⟨x,X,U⟩,⟨y,Y,V⟩⟩ := h.two w
  obtain ⟨i,j,k⟩ := p.three (Or.inl v) w
  have b := h.void_one
  have third : ∃ n, Spot p a n (p.residue 2) ∧ F 0≠F n := by
    rcases p.long.eq_or_lt with t|t
    · have := p.first_bound
      have := p.long
      have z := h.second_shift w (t:=0) le_rfl (by omega) (by omega)
      have G := spot_of_mark (by omega) (by omega) z
      refine ⟨_,G,G.positive q h ?_⟩
      unfold Params.residue
      rw [v,one_mul,←t,add_comm,Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · obtain ⟨n,G,N⟩ := h.third w t
      exact ⟨_,G,q.not_root h G.pos.le N⟩
  obtain ⟨n,G,N⟩ := third
  exact Edge.five (q.not_root h b.1.le b.2.1) (q.not_root h X.pos.le U)
    (q.not_root h Y.pos.le V) N (b.ne q X) (b.ne q Y) (b.ne q G)
    (h.different q X Y i) (h.different q X G j) (h.different q Y G k)

theorem Data.third_right (h : Data p a) (w : 3≤p.s) (v : p.v=p.s-1) :
    Point p a (p.residue 2) := by
  rcases p.long.eq_or_lt with t|t
  · have := p.first_bound
    have := p.long
    have z := h.second_shift w (t:=0) le_rfl (by omega) (by omega)
    have G := spot_of_mark (by omega) (by omega) z
    have f : p.v*(p.d+2)=p.s-2+p.s*p.s := by rw [v,←t]; ring
    have e : p.parent (p.H-p.d+p.s-1+0) 2=p.H+p.s-1 := by
      unfold Params.parent
      rw [f,Int.add_mul_ediv_left _ _ (by omega),
        Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      omega
    rw [e] at G
    refine ⟨_,G,fun m => ?_⟩
    have := h.far (by omega) (by omega) h.first m
    omega
  exact h.third w t

omit [Fintype σ] in
theorem Data.nonzero (h : Data p a) (w : 3≤p.s) (v : p.v=p.s-1)
    (d : p.d≤p.s+1) (q : Observes p.s a F) : F 0 ≠ F p.H := by
  have := p.long
  have := p.first_bound
  have g := h.first_shift (t:=1) (by omega) (by omega)
  have e : p.mark (p.H-p.d+1) 1=p.s*p.H+(2*p.s-p.d-1) := by
    unfold Params.mark
    rw [v]
    ring
  rw [e] at g
  exact (show Spot p a p.H (2*p.s-p.d-1) from ⟨by omega,by omega,by omega,g⟩).positive q h (by omega)

end Greedy.Lag.Edge
