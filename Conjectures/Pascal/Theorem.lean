module

public import Conjectures.Pascal.Period

/-!
# Two exact families for the backward pair

For p = 2^e and p = 2^e+1 the minimal gap periods are 3^e-1 and 3^e+1.
The formulas hold from the first gap. These are two subfamilies of
Thanh, Section 6.9, Question 4, not a classification of periods for all p.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Pascal

theorem exact_grid (P : Grid) :
    (∃! a, P.form.Run a) ∧
    (P.points.card : ℤ) = 3^P.e+2*P.b-1 ∧
    ∀ a, P.form.Run a →
      (∀ z : ℤ, Occurs a (z+1) ↔ P.On z) ∧
      ExactPeriod a (P.H+1) P.points.card P.span := by
  have h : P.form.Run P.form.compute := Unit.backward_infinite _
  exact ⟨⟨_,h,fun _ h' => h'.unique h⟩,P.length,fun _ ha =>
    ⟨Grid.occurs_iff ha,P.length_pos,Grid.shift ha,Grid.repeats ha,
      fun _ hi => Grid.max_gap_iff ha hi,Grid.period_dvd ha⟩⟩

theorem two_pow_ge {e : ℕ} (he : 1 ≤ e) : 2 ≤ (2:ℤ)^e := by
  simpa using (pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) he)

theorem backward_power {e : ℕ} (he : 1 ≤ e) :
    let p := (2:ℤ)^e
    let F := Unit.backward p (two_pow_ge he)
    (∃! a, F.Run a) ∧ ∀ a, F.Run a →
      ExactPeriod a p (3^e-1) (p^2-1) := by
  intro p F
  let P : Grid := ⟨e,0,he,by decide⟩
  have hc : P.H+1 = p := by simp [Grid.H,Grid.Q,P,p]
  have hf : F = P.form := by unfold Grid.form; simp only [hc]; rfl
  have hl : P.points.card = 3^e-1 := by
    have ht := P.length
    change (P.points.card : ℤ) = 3^e+2*0-1 at ht
    have hn : (↑((3:ℕ)^e) : ℤ) = 3^e := by norm_cast
    omega
  have hv : P.span = p^2-1 := by
    change (p+1)*(p+0-1)+0 = _
    ring
  rw [hf]
  refine ⟨(exact_grid P).1,fun a ha => ?_⟩
  rw [← hv,← hl,← hc]
  exact ((exact_grid P).2.2 a ha).2

theorem backward_successor {e : ℕ} (he : 1 ≤ e) :
    let q := (2:ℤ)^e
    let F := Unit.backward (q+1) (by have := two_pow_ge he; unfold q; omega)
    (∃! a, F.Run a) ∧ ∀ a, F.Run a →
      ExactPeriod a (q+1) (3^e+1) (q^2+q+1) := by
  intro q F
  let P : Grid := ⟨e,1,he,by decide⟩
  have hc : P.H+1 = q+1 := by simp [Grid.H,Grid.Q,P,q]
  have hf : F = P.form := by unfold Grid.form; simp only [hc]; rfl
  have hl : P.points.card = 3^e+1 := by
    have ht := P.length
    change (P.points.card : ℤ) = 3^e+2*1-1 at ht
    have hn : (↑((3:ℕ)^e) : ℤ) = 3^e := by norm_cast
    omega
  have hv : P.span = q^2+q+1 := by
    change (q+1)*(q+1-1)+1 = _
    ring
  rw [hf]
  refine ⟨(exact_grid P).1,fun a ha => ?_⟩
  rw [← hv,← hl,← hc]
  exact ((exact_grid P).2.2 a ha).2

end Greedy.Pascal
