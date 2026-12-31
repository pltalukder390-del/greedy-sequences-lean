module

public import FollowUp.ThirdsTail
public import FollowUp.OutputSpan
public import Conjectures.Traps.Tails

/-!
# Centering an eventually periodic run at a large multiple of a period

We need only finitely many terms on either side of the centre. No
negative-index sequence is used in the formal argument.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Centers
open Several Trap

variable {a : ℕ → ℤ} {F G : Form} {m i : ℕ}

/-- The same order argument as Trap.shift_of_period for a pair of rules. -/
theorem term_period (run : Run F G a) (per : Eventual (fun n => Occurs a n)) :
    ∃ j h q, 0 < h ∧ 0 < q ∧ Shift a j h q := by
  obtain ⟨t,p,hp,eq⟩ := per
  have step (z : ℤ) (hz : t ≤ z) : Occurs a z ↔ Occurs a (z+p) := by
    have e := eq z.toNat (by omega)
    dsimp only at e
    rwa [Nat.cast_add,Int.toNat_of_nonneg (by omega)] at e
  have high (i : ℕ) (hi : t ≤ i) : t ≤ a i := by have := run.growth i; omega
  obtain ⟨m,hm⟩ := (step _ (high t le_rfl)).mp ⟨t,rfl⟩
  have lt : t < m := run.inc.lt_iff_lt.mp (by omega)
  let h := m-t
  refine ⟨t,h,p,by unfold h; omega,by omega,?_⟩
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => rwa [show t+h = m by unfold h; omega]
  | succ i hi ih =>
    obtain ⟨l,hl⟩ := (step _ (high (i+1) (by omega))).mp ⟨_,rfl⟩
    have rise := run.inc (show i < i+1 by omega)
    have lgt : i+h < l := run.inc.lt_iff_lt.mp (by omega)
    have le := run.inc.monotone (show i+1+h ≤ l by omega)
    have gt := run.inc (show i+h < i+1+h by omega)
    have hi' := high i hi
    obtain ⟨v,hv⟩ := (step (a (i+1+h)-p) (by omega)).mpr
      ⟨i+1+h,by omega⟩
    have vgt : i < v := run.inc.lt_iff_lt.mp (by omega)
    have back := run.inc.monotone (show i+1 ≤ v by omega)
    omega

structure Frame (a : ℕ → ℤ) (m : ℕ) where
  u : ℕ
  h : ℕ
  c : ℤ
  pos : 0 < c
  shift : Shift a u h c
  left : a (u+(m-1)) < c
  right : c < a (u+m)

theorem center_missing (h : Run F G a) (f : Rule F) (head : 0 < F.c 0)
    (fs : F.slope=2) {u H : ℕ} {c : ℤ} (s : Shift a u H c) (lo : u ≤ i) : a i ≠ c := by
  intro bad
  apply h.avoids f.wide i (i+F.d+H)
  rw [Thirds.end_eval f head fs,s _ (by omega),bad,add_comm]

theorem exists_frame (h : Run F G a) (f : Rule F) (head : 0 < F.c 0)
    (fs : F.slope=2) (ev : Eventual (fun n => Occurs a n)) (pm : 0 < m) :
    Nonempty (Frame a m) := by
  obtain ⟨t,H,P,_,pos,s⟩ := term_period h ev
  let k := (a (t+m)+1).toNat
  let c := P*k
  have big : a (t+m) < c := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ P by omega) (Int.natCast_nonneg k)
    unfold c k at *
    omega
  have pc := (h.pos _).trans big
  have step : Shift a t (H*k) c := fun _ le => s.iterate le k
  obtain ⟨j,lo,hi⟩ := h.bracket pc
  have late : t+m ≤ j := Nat.le_of_lt_succ (h.inc.lt_iff_lt.mp (big.trans hi))
  let u := j-(m-1)
  have l : t ≤ u := by unfold u; omega
  refine ⟨u,H*k,c,pc,fun _ le => step _ (l.trans le),?_,?_⟩
  · rw [show u+(m-1)=j by unfold u; omega]
    exact lt_of_le_of_ne lo (center_missing h f head fs step (by omega))
  rwa [show u+m=j+1 by unfold u; omega]

namespace Frame

def w (b : Frame a m) (j : ℕ) : ℤ := a (b.u+j)-b.c

theorem up (b : Frame a m) (h : Run F G a) : StrictMono b.w := by
  intro i j lt
  unfold w
  have := h.inc (show b.u+i < b.u+j by omega)
  omega

theorem low (b : Frame a m) : b.w (m-1) < 0 := sub_neg.mpr b.left

theorem high (b : Frame a m) : 0 < b.w m := sub_pos.mpr b.right

theorem translated (b : Frame a m) (j k : ℕ) :
    a (b.u+b.h*k+j) = b.w j + b.c*((k:ℤ)+1) := by
  rw [show b.u+b.h*k+j=b.u+j+b.h*k by omega,b.shift.iterate (by omega),w]
  ring

end Frame
end Greedy.Centers
