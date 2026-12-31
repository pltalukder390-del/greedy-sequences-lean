module

public import FollowUp.MixedFree
public import FollowUp.MixedOut

/-!
# Uniform gaps for a sparse rule paired with an outward rule
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed
open Finset Several

variable {F Q : Form} {a : ℕ → ℤ} {w m : ℕ} {H G p : ℤ}

theorem bounded (room : Room F w) (r : Run F Q a) (q : Outward Q)
    (hp : 0<p) (low : ∀ j<Q.d, -p≤pref Q j)
    (cap : p^m * (p*(Q.d*G)) < (p+1)^m*H)
    (hh : 0<H) (space : H+↑(w*(Q.d*m+1))≤G+1) (n : ℕ) :
    diff a n≤G := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨y,l,h,ok,fresh,_⟩ :=
      free_mark (B:=Q.d*m+1) room r q.unit hp low ih cap hh ∅ (by simp)
    have := r.least n y (by omega) ok ((q.allowed r.inc (by omega)).mpr fresh)
    unfold diff
    omega

theorem outward_pair (fp : Positive F) (q : Outward Q) (hp : 0<p)
    (low : ∀ j<Q.d, -p≤pref Q j)
    (cap : p^m * (p*(Q.d*G)) < (p+1)^m*H) (hh : 0<H)
    (space : H+↑(2*(Q.d*m+1))≤G+1) :
    (∃! a, Run F Q a) ∧ ∀ a, Run F Q a → ∀ n, diff a n≤G := by
  have r := exists_run (F:=F) ⟨fp.wide,fun _ h _ _ b => fp.above h _ b⟩ q
  exact ⟨⟨_,r,fun _ s => s.unique r⟩,
    fun _ s => bounded (positive_room fp) s q hp low cap hh space⟩

def firstRule : Form := weights 1 1 (by decide)

def shift (t : ℕ) : Form where
  d := 1
  c _ := -(t:ℤ)
  last := (t:ℤ)+1
  last_ne := by omega

theorem shift_out {t : ℕ} (ht : 0<t) : Outward (shift t) := by
  refine ⟨Nat.zero_lt_one,by simp [shift,Form.slope],by simp [shift,ht],?_⟩
  intro j hj
  change j<1 at hj
  simp [pref,shift,show j=0 by omega]

theorem shift_lower (t : ℕ) : ∀ j<(shift t).d, -(t:ℤ)≤pref (shift t) j := by
  intro j hj
  change j<1 at hj
  simp [pref,shift,show j=0 by omega]

theorem pos_first : Positive firstRule :=
  ⟨by decide,by decide,by decide,fun _ _ => by change (0:ℤ)≤↑(1:ℕ); decide⟩

/-- First row of Thanh's Observation 7.8. This bound also works if the
positive rule is replaced by any positive form of arbitrary length. -/
theorem three_four (fp : Positive F) :
    (∃! a, Run F (shift 3) a) ∧ ∀ a, Run F (shift 3) a → ∀ n, diff a n≤25 :=
  outward_pair (H:=6) (m:=9) fp (shift_out (by decide)) (by decide : (0:ℤ)<↑(3:ℕ))
    (shift_lower 3) (by decide) (by decide) (by decide)

theorem first_row :
    (∃! a, Run firstRule (shift 3) a) ∧
    ∀ a, Run firstRule (shift 3) a → ∀ n, a (n+1)-a n≤25 :=
  three_four pos_first

end Greedy.Mixed
