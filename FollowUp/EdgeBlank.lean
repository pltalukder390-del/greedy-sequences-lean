module

public import FollowUp.EdgeFive

/-!
# Two empty first-digit blocks separated at the next scale
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Edge
open Finset

variable {p : Params} {a : ℕ → ℤ} {σ : Type} {F : ℤ → σ}

theorem Params.past (p : Params) (w : 3≤p.s) (v : p.v=p.s-1) (d : p.s+2≤p.d) :
    p.s<p.H/p.s ∧ p.s+p.d<p.H := by
  have g := mul_le_mul_of_nonneg_left d p.pos.le
  have k := mul_le_mul_of_nonneg_right (show 2≤p.v by omega) (show 0≤p.d by omega)
  unfold H
  constructor
  · change p.s+1≤(p.s+p.v*p.d)/p.s
    apply (Int.le_ediv_iff_mul_le (by omega)).mpr
    rw [v] at g ⊢
    linarith
  · linarith

theorem Params.cross (p : Params) (w : 3≤p.s) (g : p.s<p.H/p.s) :
    ∃ n : ℤ, 2≤n ∧ n+1≤p.H/p.s ∧ p.s*(n-1)<p.H/p.s ∧ p.H/p.s≤p.s*n := by
  let r := p.H/p.s
  let n := (r-1)/p.s+1
  have l : p.s*(n-1) < r ∧ r≤p.s*n := by
    have := Int.emod_add_mul_ediv (r-1) p.s
    have := Int.emod_nonneg (r-1) (show p.s≠0 by omega)
    have := Int.emod_lt_of_pos (r-1) (show 0<p.s by omega)
    unfold n
    rw [add_sub_cancel_right,mul_add,mul_one]
    omega
  have h : 2≤n := by
    by_contra! t
    have f := mul_le_mul_of_nonneg_left (show n≤1 by omega) (show 0≤p.s by omega)
    rw [mul_one] at f
    unfold r at l
    omega
  have m := mul_le_mul_of_nonneg_right w (show 0≤n-1 by omega)
  exact ⟨n,h,by change n+1≤r; omega,l⟩

theorem Data.blanks (h : Data p a) (w : 3≤p.s) (v : p.v=p.s-1) (d : p.s+2≤p.d)
    (q : Observes p.s a F) : ∃ x y, Void p a x ∧ Void p a y ∧ F x≠F y := by
  obtain ⟨l,g⟩ := p.past w v d
  obtain ⟨n,t,m,s₀,s₁⟩ := p.cross w l
  have pos : 0<p.s := by omega
  have u := Int.emod_add_mul_ediv p.H p.s
  have r := Int.emod_nonneg p.H pos.ne'
  have z := Int.emod_lt_of_pos p.H pos
  have b := mul_le_mul_of_nonneg_left m pos.le
  have c := mul_le_mul_of_nonneg_left (show n-1+1≤n+1 by omega) pos.le
  refine ⟨n-1,n,h.empty (by omega) (by omega),h.empty (by omega) (by omega),?_⟩
  intro e
  have sq : p.s≤p.s^2 := by
    have r := mul_le_mul_of_nonneg_left (show 1≤p.s by omega) pos.le
    rwa [mul_one,←pow_two] at r
  have obs := q.test (by omega) (by omega) e 2 (p.H%p.s) r (by omega)
  have hi := mul_lt_mul_of_pos_left s₀ pos
  rw [pow_two,mul_assoc,mul_assoc] at obs
  have g₀ := mul_pos pos (mul_pos pos (show 0<n-1 by omega))
  have good := h.before (x:=p.s*(p.s*(n-1))+p.H%p.s) (by omega) (by omega)
  apply good
  apply obs.mpr
  rw [mul_sub,mul_one] at s₀
  have y := h.line (x:=1+(p.s*n-p.H/p.s)) (by omega) (by omega)
  rw [p.here,mul_sub] at y
  rw [show p.s*(p.s*n)+p.H%p.s=p.H+(p.s*(p.s*n)-p.s*(p.H/p.s)) by omega]
  exact y

end Greedy.Lag.Edge
