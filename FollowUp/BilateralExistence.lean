module

public import FollowUp.BilateralLimit

/-!
# Exact realizability of finite central solutions

The resulting two-sided solution need not be periodic. Existence and
uniqueness require only the finite interval, its two signs, and exact
coverage by internal windows.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral

variable {d e j m : ℕ} {b c : ℤ → ℤ}

namespace AllSlices

variable (p : AllSlices d e j m c)
include p

theorem bracket (x : ℤ) : ∃ i, c i ≤ x ∧ x < c (i+1) := by
  induction x using Int.induction_on with
  | zero => exact ⟨-1,(p.valid 0).left.le,(p.valid 0).right⟩
  | succ i ih =>
    obtain ⟨k,lo,hi⟩ := ih
    by_cases u : (i:ℤ)+1 < c (k+1)
    · exact ⟨k,by omega,u⟩
    have := p.inc (show k+1 < k+1+1 by omega)
    exact ⟨k+1,by omega,by omega⟩
  | pred i ih =>
    obtain ⟨k,lo,hi⟩ := ih
    by_cases u : c k ≤ -(i:ℤ)-1
    · exact ⟨k,u,by omega⟩
    have := p.inc (show k-1 < k by omega)
    exact ⟨k-1,by omega,by rw [sub_add_cancel]; omega⟩

theorem covers (x : ℤ) (miss : ¬ Appears c x) :
    (∃ k, leftSum d c k=x) ∨ (∃ k, rightSum e j c k=x) := by
  obtain ⟨i,lo,hi⟩ := p.bracket x
  exact p.interior i x (lt_of_le_of_ne lo (fun u => miss ⟨i,u⟩)) hi

theorem spacingF {x y : ℤ} (u : ∃ k, leftSum d c k=x) (v : ∃ k, leftSum d c k=y)
    (lt : x < y) : x+2 ≤ y := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨k,rfl⟩ := v
  unfold leftSum at *
  rcases lt_or_ge i k with l|l
  · have := p.inc l
    have := p.inc (show i+d < k+d by omega)
    omega
  have := p.inc.monotone l
  have := p.inc.monotone (show k+d ≤ i+d by omega)
  omega

theorem spacingG {x y : ℤ} (u : ∃ k, rightSum e j c k=x) (v : ∃ k, rightSum e j c k=y)
    (lt : x < y) : x+3 ≤ y := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨k,rfl⟩ := v
  unfold rightSum at *
  rcases lt_or_ge i k with l|l
  · have := p.inc l
    have := p.inc (show i+j < k+j by omega)
    have := p.inc (show i+e < k+e by omega)
    omega
  have := p.inc.monotone l
  have := p.inc.monotone (show k+j ≤ i+j by omega)
  have := p.inc.monotone (show k+e ≤ i+e by omega)
  omega

theorem gap (i : ℤ) : c (i+1)-c i ≤ 4 := by
  by_contra! large
  have middle (y : ℤ) (lo : c i < y-1) (hi : y+1 < c (i+1)) :
      ∃ k, rightSum e j c k=y := by
    rcases p.interior i y (by omega) (by omega) with h|h
    · have a := (p.interior i (y-1) lo (by omega)).resolve_left
        (fun u => by have := p.spacingF u h (by omega); omega)
      have z := (p.interior i (y+1) (by omega) hi).resolve_left
        (fun u => by have := p.spacingF h u (by omega); omega)
      have := p.spacingG a z (by omega)
      omega
    exact h
  have a := middle (c i+2) (by omega) (by omega)
  have z := middle (c i+3) (by omega) (by omega)
  have := p.spacingG a z (by omega)
  omega

theorem pattern : Pattern d e j c :=
  ⟨p.inc,(p.valid 0).left,(p.valid 0).right,p.gap,p.avoidF,p.avoidG,p.covers⟩

end AllSlices

theorem Slice.realize (s : Slice d e j m m b) (le : j ≤ e) (pos : 0 < m) (fd : d ≤ m)
    (ge : e ≤ m) : ∃! c, Pattern d e j c ∧ ∀ i : ℤ, -↑m ≤ i → i < m → c i=b i := by
  obtain ⟨c,hc,v⟩ := s.limit le pos fd ge
  have p : AllSlices d e j m c := ⟨pos,hc⟩
  exact ⟨c,⟨p.pattern,v⟩,fun u h => h.1.unique p.pattern fd ge le pos
    (fun i l r => (h.2 i l r).trans (v i l r).symm)⟩

end Greedy.Bilateral
