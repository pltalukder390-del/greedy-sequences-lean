module

public import Conjectures.Pascal.Step

/-!
# Repetition of the tile gives the actual greedy sequence

The empty tail in each tile is H positions long. This makes the same
backward test valid on the initial tile and on every later translate.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Pascal.Grid

def form (P : Grid) : Form := Unit.backward (P.H+1) (by have := P.H_pos; omega)

/-- Positions measured from the first selected integer, i.e. from 1. -/
def On (P : Grid) (z : ℤ) : Prop :=
  ∃ m : ℤ, 0 ≤ m ∧ ∃ x ∈ P.points, z = m*P.span+x

variable {P : Grid} {a : ℕ → ℤ} {g x : ℤ}

theorem span_gt_zero (P : Grid) : 0 < P.span := P.H_pos.trans P.span_pos

theorem on_nonneg (h : P.On x) : 0 ≤ x := by
  obtain ⟨m,hm,y,hy,rfl⟩ := h
  exact add_nonneg (mul_nonneg hm P.span_gt_zero.le) (points_bounds hy).1

theorem on_zero (P : Grid) : P.On 0 := ⟨0,le_rfl,0,P.zero_mem,by ring⟩

theorem on_add (hx : 0 ≤ x) : P.On (x+P.span) ↔ P.On x := by
  constructor
  · rintro ⟨m,hm,y,hy,he⟩
    have h1 : 1 ≤ m := by
      by_contra! hn
      rw [show m = 0 by omega,zero_mul] at he
      have := points_bounds hy
      have := P.H_pos
      omega
    exact ⟨m-1,by omega,y,hy,by linarith⟩
  · rintro ⟨m,hm,y,hy,he⟩
    exact ⟨m+1,by omega,y,hy,by linarith⟩

theorem on_local {m : ℤ} (hm : 0 ≤ m) (hl : -P.H ≤ x) (hu : x < P.span) :
    P.On (m*P.span+x) ↔ x ∈ P.points := by
  constructor
  · rintro ⟨n,_,y,hy,he⟩
    have hb := points_bounds hy
    rcases lt_trichotomy m n with h|h|h
    · have := mul_le_mul_of_nonneg_right (show m+1 ≤ n by omega) P.span_gt_zero.le
      linarith
    · subst n
      rwa [show x = y by omega]
    · have := mul_le_mul_of_nonneg_right (show n+1 ≤ m by omega) P.span_gt_zero.le
      linarith
  · exact fun hx => ⟨m,hm,x,hx,rfl⟩

theorem on_initial (hl : -P.H ≤ x) (hu : x < P.span) :
    P.On x ↔ x ∈ P.points := by
  simpa using on_local (m := 0) le_rfl hl hu

theorem on_right {m : ℤ} (hm : 0 ≤ m) (hx : x ∈ P.points) (h : P.Step x g)
    {t : ℤ} (ht : 0 < t) (ht' : t ≤ g) :
    P.On (m*P.span+x+t) ↔ t = g := by
  have hl := (points_bounds hx).1
  have hu := h.hi
  rw [add_assoc]
  by_cases he : x+t = P.span
  · have hx' : P.On (m*P.span+(x+t)) := ⟨m+1,by omega,0,P.zero_mem,by linarith⟩
    exact iff_of_true hx' ((h.right t ht ht').mp (Or.inr he))
  · rw [on_local hm (by have := P.H_pos; omega) (by omega)]
    simpa only [or_iff_left he] using h.right t ht ht'

theorem on_back {m : ℤ} (hm : 0 ≤ m) (hx : x ∈ P.points) (h : P.Step x g)
    {t : ℤ} (ht : 0 < t) (ht' : t ≤ g) :
    P.On (m*P.span+x-P.H*t) ↔ t < g := by
  have hl := h.lo
  have hu := (points_bounds hx).2
  have := mul_le_mul_of_nonneg_left ht' P.H_pos.le
  have := mul_pos P.H_pos ht
  have := P.H_pos
  rw [add_sub_assoc,on_local hm (by omega) (by omega)]
  exact h.back t ht ht'

/-- The two directions of the inductive assertion are both needed.
One rules out skipping an occupied point; the other rules out picking
an earlier candidate whose trial would be an occupied point. -/
structure Past (P : Grid) (a : ℕ → ℤ) (i : ℕ) : Prop where
  selected : ∀ j ≤ i, P.On (a j-1)
  complete : ∀ z ≤ a i-1, P.On z → Occurs a (z+1)

theorem actual_gap (h : P.form.Run a) {i : ℕ} (past : P.Past a i)
    {m : ℤ} (hm : 0 ≤ m) (hx : x ∈ P.points) (he : a i-1 = m*P.span+x)
    (step' : P.Step x g) : a (i+1)-a i = g := by
  have hp : 2 ≤ P.H+1 := by have := P.H_pos; omega
  change (Unit.backward (P.H+1) hp).Run a at h
  have hg := step'.pos
  have hu : 0 < a (i+1)-a i := by have := h.inc (show i < i+1 by omega); omega
  rcases lt_trichotomy (a (i+1)-a i) g with hlt|heq|hgt
  · have hm' := (on_back hm hx step' hu hlt.le).mpr hlt
    obtain ⟨l,hl⟩ := past.complete _ (by have := mul_pos P.H_pos hu; omega) hm'
    exfalso
    apply h.avoids i l
    rw [Unit.backward_value,add_sub_cancel_right]
    omega
  · exact heq
  · obtain ⟨l,hl⟩ := Unit.backward_skipped h i hg hgt
    rw [add_sub_cancel_right] at hl
    have hlo : l ≤ i := h.inc.le_iff_le.mp (by have := mul_pos P.H_pos hg; omega)
    have hv := past.selected l hlo
    rw [show a l-1 = m*P.span+x-P.H*g by omega] at hv
    exact (lt_irrefl g ((on_back hm hx step' hg le_rfl).mp hv)).elim

theorem past_all (h : P.form.Run a) (i : ℕ) : P.Past a i := by
  induction i with
  | zero =>
    have he : a 0 = 1 := h.init 0 (by change 0 < 1; decide)
    constructor
    · intro j hj
      rw [show j = 0 by omega,he,sub_self]
      exact P.on_zero
    · intro z hz hon
      have := on_nonneg hon
      exact ⟨0,by omega⟩
  | succ i ih =>
    obtain ⟨m,hm,x,hx,he⟩ := ih.selected i le_rfl
    obtain ⟨g,hg⟩ := step hx
    have heq := actual_gap h ih hm hx he hg
    constructor
    · intro j hj
      by_cases hl : j ≤ i
      · exact ih.selected j hl
      rw [show a j-1 = m*P.span+x+g by rw [show j = i+1 by omega]; omega]
      exact (on_right hm hx hg hg.pos le_rfl).mpr rfl
    · intro z hz hon
      by_cases hlo : z ≤ a i-1
      · exact ih.complete z hlo hon
      let t := z-(a i-1)
      have ht : 0 < t := by unfold t; omega
      have ht' : t ≤ g := by unfold t; omega
      have hstep := (on_right hm hx hg ht ht').mp
        (by rwa [show m*P.span+x+t = z by unfold t; omega])
      exact ⟨i+1,by unfold t at hstep; omega⟩

theorem occurs_iff (h : P.form.Run a) (z : ℤ) :
    Occurs a (z+1) ↔ P.On z := by
  constructor
  · rintro ⟨i,hi⟩
    have := (past_all h i).selected i le_rfl
    simpa only [hi,add_sub_cancel_right] using this
  · intro hz
    exact (past_all h z.toNat).complete z (by have := h.growth z.toNat; omega) hz

end Greedy.Pascal.Grid
