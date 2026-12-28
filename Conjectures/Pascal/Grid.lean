module

public import Conjectures.Pascal.Count

/-!
# Two placements of the same binary triangle on the line

For b=0, omit the top-left corner and give each row 2^e-1 columns.
For b=1, keep the triangle and insert a single extra point at zero.
The gap parameter is 2^e+b and its backward step is H = 2^e+b-1.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Pascal

structure Grid where
  e : ℕ
  b : ℤ
  he : 1 ≤ e
  hb : 0 ≤ b ∧ b ≤ 1

namespace Grid

def Q (P : Grid) : ℤ := 2^P.e

def H (P : Grid) : ℤ := P.Q + P.b - 1

def span (P : Grid) : ℤ := (P.Q+1)*P.H + P.b

def pos (P : Grid) (r k : ℤ) : ℤ := P.b + r*P.H + (k+P.b-1)

def kept (P : Grid) : Finset Cell :=
  if P.b = 0 then (triangle P.e).erase (0,0) else triangle P.e

def image (P : Grid) : Finset ℤ := P.kept.image (fun u => P.pos u.1 u.2)

def points (P : Grid) : Finset ℤ := if P.b = 0 then P.image else insert 0 P.image

variable {P : Grid} {r k x : ℤ}

theorem Q_ge (P : Grid) : 2 ≤ P.Q := by
  simpa [Q] using (pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) P.he)

theorem H_pos (P : Grid) : 0 < P.H := by
  have := P.Q_ge
  have := P.hb
  unfold H
  omega

theorem span_pos (P : Grid) : P.H < P.span := by
  have := mul_pos (show 0 < P.Q by have := P.Q_ge; omega) P.H_pos
  have := P.hb
  unfold span
  linarith

theorem mem_kept :
    (r,k) ∈ P.kept ↔ Tri P.e r k ∧ 1 ≤ k+P.b := by
  have hb := P.hb
  unfold kept
  split
  · rw [mem_erase,mem_triangle,ne_eq,Prod.mk.injEq]
    constructor
    · rintro ⟨hn,ht⟩
      have := bounds ht
      exact ⟨ht,by omega⟩
    · exact fun h => ⟨by omega,h.1⟩
  · rw [mem_triangle]
    exact ⟨fun h => ⟨h,by have := bounds h; omega⟩,fun h => h.1⟩

theorem position_unique {r' k' : ℤ}
    (hk : 1 ≤ k+P.b) (hu : k < P.Q)
    (hk' : 1 ≤ k'+P.b) (hu' : k' < P.Q)
    (he : P.pos r k = P.pos r' k') : r = r' ∧ k = k' := by
  have hp := P.H_pos
  have heq : P.H = P.Q + P.b - 1 := rfl
  unfold pos at he
  have hr : r = r' := by
    rcases lt_trichotomy r r' with h|h|h
    · have hl := mul_le_mul_of_nonneg_right (show r+1 ≤ r' by omega) hp.le
      linarith
    · exact h
    · have hl := mul_le_mul_of_nonneg_right (show r'+1 ≤ r by omega) hp.le
      linarith
  subst r'
  exact ⟨rfl,by omega⟩

theorem image_iff :
    x ∈ P.image ↔ ∃ r k, Tri P.e r k ∧ 1 ≤ k+P.b ∧ P.pos r k = x := by
  rw [image,mem_image]
  constructor
  · rintro ⟨⟨r,k⟩,h,he⟩
    exact ⟨r,k,(mem_kept.mp h).1,(mem_kept.mp h).2,he⟩
  · rintro ⟨r,k,h,hk,he⟩
    exact ⟨(r,k),mem_kept.mpr ⟨h,hk⟩,he⟩

theorem points_iff :
    x ∈ P.points ↔ (P.b = 1 ∧ x = 0) ∨
      ∃ r k, Tri P.e r k ∧ 1 ≤ k+P.b ∧ P.pos r k = x := by
  rw [← image_iff]
  have hb := P.hb
  unfold points
  split
  · simp [show P.b ≠ 1 by omega]
  · rw [mem_insert]; simp [show P.b = 1 by omega]

theorem pos_edge (P : Grid) (r : ℤ) :
    P.pos r (P.Q-1) = (r+1)*P.H + P.b - 1 := by
  unfold pos H
  ring

/-- In backward lookups, the only extra cell has r=-1 and is on the
last column of the b=1 layout. -/
theorem cell_iff (hk : 1 ≤ k+P.b) (hu : k < P.Q) :
    P.pos r k ∈ P.points ↔
      Tri P.e r k ∨ (P.b = 1 ∧ r = -1 ∧ k = P.Q-1) := by
  rw [points_iff]
  constructor
  · rintro (⟨hb,he⟩|⟨s,t,h,ht,he⟩)
    · have he' : P.pos r k = P.pos (-1) (P.Q-1) := by rw [he,pos_edge]; simp [hb]
      exact Or.inr ⟨hb,position_unique hk hu (by have := P.Q_ge; omega) (by omega) he'⟩
    · have hv : t < P.Q := (bounds h).2.2
      obtain ⟨rfl,rfl⟩ := position_unique hk hu ht hv he.symm
      exact Or.inl h
  · rintro (ht|⟨hb,rfl,rfl⟩)
    · exact Or.inr ⟨r,k,ht,hk,rfl⟩
    · left
      exact ⟨hb, by rw [pos_edge]; simp [hb]⟩

theorem image_bounds (hx : x ∈ P.image) :
    P.b ≤ x ∧ x ≤ P.span-P.H-1 := by
  obtain ⟨r,k,h,hk,rfl⟩ := image_iff.mp hx
  obtain ⟨hl,hr,hk'⟩ := bounds h
  change k < P.Q at hk'
  have h1 := mul_nonneg hl P.H_pos.le
  have h2 := mul_le_mul_of_nonneg_right (show r+1 ≤ P.Q by omega) P.H_pos.le
  have h3 : k+P.b-1 < P.H := by unfold H; omega
  unfold pos span
  constructor <;> linarith

theorem points_bounds (hx : x ∈ P.points) :
    0 ≤ x ∧ x ≤ P.span-P.H-1 := by
  rw [points_iff,← image_iff] at hx
  rcases hx with ⟨_,rfl⟩|hi
  · have := P.span_pos
    omega
  · exact ⟨P.hb.1.trans (image_bounds hi).1,(image_bounds hi).2⟩

theorem zero_mem (P : Grid) : 0 ∈ P.points := by
  rw [points_iff]
  have hb := P.hb
  by_cases h : P.b = 1
  · exact Or.inl ⟨h,rfl⟩
  right
  have hq := P.Q_ge
  refine ⟨0,1,top (by decide) (show 1 < P.Q by omega),by omega,?_⟩
  simp [pos,show P.b = 0 by omega]

theorem last_mem (P : Grid) : P.span-P.H-1 ∈ P.points := by
  have hq : 2 ≤ (2:ℤ)^P.e := P.Q_ge
  have hb := P.hb
  have h : Tri P.e (P.Q-1) (P.Q-1) := diagonal (by unfold Q; omega) (by unfold Q; omega)
  rw [points_iff]
  refine Or.inr ⟨P.Q-1,P.Q-1,h,by unfold Q; omega,?_⟩
  rw [pos_edge,span]
  ring

theorem image_card (P : Grid) : P.image.card = P.kept.card := by
  rw [image, card_image_of_injOn]
  rintro ⟨r,k⟩ hx ⟨s,t⟩ hy he
  obtain ⟨h,hk⟩ := mem_kept.mp hx
  obtain ⟨h',ht⟩ := mem_kept.mp hy
  exact Prod.ext_iff.mpr (position_unique hk (bounds h).2.2 ht (bounds h').2.2 he)

theorem length (P : Grid) : (P.points.card : ℤ) = 3^P.e+2*P.b-1 := by
  have hb := P.hb
  have h0 : (0,0) ∈ triangle P.e := mem_triangle.mpr (top le_rfl (by positivity))
  have hl : 0 < (3:ℕ)^P.e := by positivity
  unfold points
  split
  next he =>
    rw [image_card,kept,ite_eq_left he,card_erase_of_mem h0,triangle_card,
      Nat.cast_sub (by omega : 1 ≤ (3:ℕ)^P.e),Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    omega
  next he =>
    have hn : 0 ∉ P.image := fun hm => by have := image_bounds hm; omega
    rw [card_insert_of_notMem hn,image_card,kept,ite_eq_right he,triangle_card,
      Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    omega

end Grid
end Greedy.Pascal
