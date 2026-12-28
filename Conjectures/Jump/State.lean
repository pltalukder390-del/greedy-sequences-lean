module

public import Conjectures.Unit.Theorem

/-!
# A surviving slope-one vector with expanding gaps

We work directly with the three tests of the greedy definition. A View
records the last six terms and an upper approximation P of all previously
forbidden values. Every transition is justified by the least-candidate
rule. The chosen output and every skipped integer are absent forever.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Jump

def form : Form where
  d := 6
  c
    | 0 => 6
    | 1 => -6
    | 2 => 6
    | 3 => -8
    | 4 => -10
    | _ => 16
  last := -3
  last_ne := by decide

theorem slope : form.slope = 1 := by decide

theorem run : form.Run form.compute := form.survives_of_last (by decide)

theorem trial (a : ℕ → ℤ) (i : ℕ) (z : ℤ) :
    form.trial a i z = 6*a i - 6*a (i+1) + 6*a (i+2) - 8*a (i+3) -
      10*a (i+4) + 16*a (i+5) - 3*z := by
  simp [Form.trial,form,Finset.sum_range_succ]
  ring

structure View (a : ℕ → ℤ) (i : ℕ) (b c d e f x : ℤ) (P : ℤ → Prop) : Prop where
  first : a i = b
  second : a (i+1) = c
  third : a (i+2) = d
  fourth : a (i+3) = e
  prev : a (i+4) = f
  now : a (i+5) = x
  old : ∀ j < i, P (form.value a j)

variable {a : ℕ → ℤ} {i : ℕ} {b c d e f x : ℤ} {P Q : ℤ → Prop}

theorem between (h : form.Run a) {z : ℤ} (hl : a i < z) (hr : z < a (i+1)) :
    ¬ Occurs a z := by
  rintro ⟨j,rfl⟩
  have := h.inc.lt_iff_lt.mp hl
  have := h.inc.lt_iff_lt.mp hr
  omega

theorem nonpositive (h : form.Run a) {z : ℤ} (hz : z ≤ 0) : ¬ Occurs a z := by
  rintro ⟨j,rfl⟩
  have := h.pos j
  omega

theorem View.present (s : View a i b c d e f x P) : Occurs a x :=
  ⟨_,s.now⟩

theorem View.hole (s : View a i b c d e f x P) (h : form.Run a) {z : ℤ}
    (hz : f < z ∧ z < x) : ¬ Occurs a z :=
  between (i := i+4) h (by rw [s.prev]; exact hz.1) (by rw [s.now]; exact hz.2)

theorem View.weaken (s : View a i b c d e f x P) (hq : ∀ r, P r → Q r) :
    View a i b c d e f x Q :=
  { s with old := fun _ hj => hq _ (s.old _ hj) }

theorem View.transfer (s : View a i b c d e f x P) {j : ℕ} {b' c' d' e' f' x' : ℤ}
    (hi : i = j) (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e')
    (hf : f = f') (hx : x = x') (hq : ∀ r, P r → Q r) :
    View a j b' c' d' e' f' x' Q := by
  subst j b' c' d' e' f' x'
  exact s.weaken hq

theorem View.step (s : View a i b c d e f x P) (h : form.Run a) (t v : ℤ)
    (calc_out : 6*b-6*c+6*d-8*e-10*f+16*x-3*t = v)
    (lt : x < t) (free : ¬ P t) (diff : v ≠ t)
    (safe : x < v ∨ ¬ Occurs a v)
    (skip : ∀ z, x < z → z < t →
      ¬ Occurs a z ∨ v+3*(t-z) = z ∨ Occurs a (v+3*(t-z))) :
    View a (i+1) c d e f x t (fun r => P r ∨ r = v) ∧ ¬ Occurs a v := by
  have hv (z : ℤ) : form.trial a i z = v+3*(t-z) := by
    rw [trial,s.first,s.second,s.third,s.fourth,s.prev,s.now]
    omega
  have ht : form.trial a i t = v := by rw [hv]; ring
  have ok : form.Legal a i t := by
    refine ⟨fun j hj he => free (he ▸ s.old j hj),ht ▸ ?_,?_⟩
    · exact diff
    · intro j hj he
      rw [ht] at he
      rcases safe with high|miss
      · have hj' : j ≤ i+5 := by change j < i+6 at hj; omega
        have hu := h.inc.monotone hj'
        rw [s.now] at hu
        omega
      · exact miss ⟨j,he.symm⟩
  have le : a (i+6) ≤ t := h.least i t (by simp [form,s.now]; exact lt) ok
  have eq : a (i+6) = t := by
    by_contra ne
    have lo : x < a (i+6) := s.now ▸ h.inc (show i+5 < i+6 by omega)
    have he : form.value a i = v+3*(t-a (i+6)) := hv _
    rcases skip _ lo (by omega) with bad|fixed|⟨j,hj⟩
    · exact bad ⟨_,rfl⟩
    · exact h.avoids i (i+6) (he.trans fixed)
    · exact h.avoids i j (he.trans hj.symm)
  have he : form.value a i = v := by
    change form.trial a i (a (i+6)) = v
    rwa [eq]
  refine ⟨⟨s.second,s.third,s.fourth,s.prev,s.now,eq,?_⟩,?_⟩
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl|rfl
    · exact Or.inl (s.old _ hl)
    · exact Or.inr he
  · rintro ⟨j,hj⟩
    exact h.avoids i j (he.trans hj.symm)

end Greedy.Jump
