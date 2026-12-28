module

public import Conjectures.Orbit.Compositions

/-!
# The composition walk follows the greedy construction

Write H=p-1. A selected point whose H-predecessor is absent emits a
unit gap. If its H-predecessor was selected, it emits one more than
the gap there. A list of gaps spanning H hence advances by two indices.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Orbit

def form (H : ℕ) (hH : 0 < H) : Form :=
  Unit.backward ((H:ℤ)+1) (by omega)

def Chain (a : ℕ → ℤ) (i : ℕ) : Parts → Prop
  | [] => True
  | x::w => a (i+1)-a i = x ∧ Chain a (i+1) w

variable {H : ℕ} {hH : 0 < H} {a : ℕ → ℤ} {i j : ℕ} {u v : Parts}

theorem Chain.append (hu : Chain a i u) (hv : Chain a (i+u.length) v) :
    Chain a i (u ++ v) := by
  induction u generalizing i with
  | nil => simpa using hv
  | cons x u ih =>
    rw [List.cons_append,Chain]
    rw [Chain] at hu
    exact ⟨hu.1,ih hu.2 (by rw [show i+1+u.length = i+(x::u).length by simp; omega]; exact hv)⟩

theorem Chain.shift (hu : Chain a i u) : a (i+u.length) = a i + u.sum := by
  induction u generalizing i with
  | nil => simp
  | cons x u ih =>
    rw [Chain] at hu
    rw [List.length_cons,List.sum_cons,show i+(u.length+1) = i+1+u.length by omega,ih hu.2]
    omega

theorem missing (h : (form H hH).Run a) (hm : ¬ Occurs a (a i-H)) :
    a (i+1)-a i = 1 := by
  have hi := h.inc (show i < i+1 by omega)
  by_contra ne
  apply hm
  simpa using Unit.backward_skipped h i (show (0:ℤ) < 1 by decide) (by omega)

theorem occupied (h : (form H hH).Run a) (he : a i-H = a j) :
    a (i+1)-a i = a (j+1)-a j+1 := by
  have hi := h.inc (show i < i+1 by omega)
  have hj := h.inc (show j < j+1 by omega)
  rcases lt_trichotomy (a (i+1)-a i) (a (j+1)-a j+1) with hl|heq|hg
  · by_cases ht : a (i+1)-a i = 1
    · apply False.elim (h.avoids i j _)
      rw [form,Unit.backward_value,ht,mul_one,add_sub_cancel_right,he]
    obtain ⟨l,hl⟩ := Unit.backward_skipped h j (g := a (i+1)-a i-1) (by omega) (by omega)
    apply False.elim (h.avoids i l _)
    rw [form,Unit.backward_value,hl,add_sub_cancel_right,mul_sub _ _ 1,mul_one]
    omega
  · exact heq
  · obtain ⟨l,hl⟩ := Unit.backward_skipped h i (by omega) hg
    apply False.elim (h.avoids j l _)
    rw [form,Unit.backward_value,hl,add_sub_cancel_right,mul_add,mul_one]
    omega

theorem ones_of_missing (h : (form H hH).Run a) {m : ℕ}
    (hm : ∀ t : ℕ, t < m → ¬ Occurs a (a i+t-H)) :
    Chain a i (ones m) := by
  induction m generalizing i with
  | zero => trivial
  | succ m ih =>
    have he := missing (i := i) h (by simpa using hm 0 (by omega))
    rw [ones,List.replicate_succ,Chain]
    refine ⟨he,ih ?_⟩
    intro t ht
    rw [show a (i+1)+t-(H:ℤ) = a i+↑(t+1)-(H:ℤ) by omega]
    exact hm (t+1) (by omega)

theorem initial (h : (form H hH).Run a) : Chain a 0 (ones H) := by
  have he : a 0 = 1 := h.init 0 (by change 0 < 1; decide)
  apply ones_of_missing h
  rintro t ht ⟨j,hj⟩
  have := h.pos j
  omega

private theorem between (h : StrictMono a) {z : ℤ} (hl : a i < z) (hr : z < a (i+1)) :
    ¬ Occurs a z := by
  rintro ⟨j,rfl⟩
  have := h.lt_iff_lt.mp hl
  have := h.lt_iff_lt.mp hr
  omega

theorem advance_chain (h : (form H hH).Run a) (hv : Valid H u) (hc : Chain a i u) :
    Chain a (i+2) (advance u) := by
  match u with
  | [] => have := hv.1; simp at this; omega
  | [x] =>
    have hx : x = H := by simpa using hv.1
    subst x
    rw [Chain] at hc
    have he := occupied (i := i+1) (j := i) h (by omega)
    rw [advance,show i+2 = i+1+1 by omega]
    apply ones_of_missing h
    intro t ht
    exact between h.inc (i := i+1) (by omega) (by omega)
  | x::y::w =>
    have hs := hc.shift
    rw [hv.1,List.length_cons,List.length_cons] at hs
    rw [Chain,Chain] at hc
    let n := i+2+w.length
    have hn : a n - H = a i := by
      rw [show n = i+(w.length+1+1) by unfold n; omega]
      omega
    have he := occupied h hn
    rw [advance]
    apply Chain.append (i := i+2) hc.2.2
    rw [Chain]
    change a (n+1)-a n = ↑(x+1) ∧ Chain a (n+1) _
    refine ⟨by omega,ones_of_missing h ?_⟩
    intro t ht
    exact between h.inc (i := i+1) (by omega) (by omega)

theorem chain_time (h : (form H hH).Run a) (t : ℕ) :
    Chain a (2*t) (atTime H t) := by
  induction t with
  | zero => simpa using initial h
  | succ t ih =>
    rw [Nat.mul_succ,time_succ]
    exact advance_chain h (time_valid _ _) ih

end Greedy.Orbit
