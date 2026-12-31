module

public import FollowUp.DriftAutomatic

/-!
# Sharp order of prefix maxima on the geometric scale
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

variable {s r : ℕ} {p q C : ℤ} {D : ℕ → ℤ}
namespace Law
variable (h : Law s p q C D)
include h

/-- The upper estimate for the entire prefix up to K*s^m. -/
theorem upper {n K : ℕ} (m : ℕ) (l : n≤s^m*K) :
    q^m*|D n|≤p^m*((K:ℤ)*C+error s q C) := by
  have e := h.coarse m 0 n K (by simp) (by simpa)
  rwa [h.zero,mul_zero,sub_zero,abs_mul,abs_of_pos (pow_pos h.qpos m)] at e

theorem lower {K : ℕ} (large : error s q C+1≤|D K|) (m : ℕ) :
    p^m≤q^m*|D (s^m*K)| := by
  have e := h.exact_scale m K
  have tri := abs_sub_le (p^m*D K) (q^m*D (s^m*K)) 0
  rw [sub_zero,sub_zero,abs_sub_comm,abs_mul,abs_mul,
    abs_of_pos (pow_pos h.ppos m),abs_of_pos (pow_pos h.qpos m)] at tri
  linarith only [e,tri,mul_le_mul_of_nonneg_left large (pow_nonneg h.ppos.le m),
    mul_pos (pow_pos h.qpos m) h.epos]

theorem peaks (u : Unbounded D) :
    ∃ K : ℕ, 0<K ∧ ∃ B : ℤ, 0<B ∧ ∀ m : ℕ,
      p^m≤q^m*|D (s^m*K)| ∧ ∀ n : ℕ, n≤s^m*K → q^m*|D n|≤p^m*B := by
  obtain ⟨K,large⟩ := u (error s q C)
  have pk : 0<K := by
    by_contra! e
    rw [show K=0 by omega,h.zero,abs_zero] at large
    have := h.epos
    omega
  have := h.pos
  have := h.epos
  exact ⟨K,pk,(K:ℤ)*C+error s q C,by positivity,
    fun m => ⟨h.lower (by omega) m,fun _ l => h.upper m l⟩⟩

end Law

end Greedy.Drift
