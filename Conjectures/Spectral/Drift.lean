module

public import Conjectures.Spectral.Pair

/-!
# Rank, discrepancy, and two families of witnesses

D(i) = (b+1)(i+1) - b a(i). Dilation of a selected integer by b sends
D to b+1-D. Appending 01 or 10 in base b therefore changes D by +1
or -1 respectively. Both operations stay inside the same prefix.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Spectral

variable {t : ℕ} {ht : 2 ≤ t} {a : ℕ → ℤ}

def err (b : ℕ) (a : ℕ → ℤ) (i : ℕ) : ℤ :=
  ((b:ℤ)+1)*((i:ℤ)+1) - b*a i

theorem rank (h : (pair t ht).Run a) {i j : ℕ} (he : a j = (radix t:ℤ)*a i) :
    (j:ℤ)+1+i = a j := by
  let f := (pair t ht).value a
  have below (k : ℕ) : f k ≤ a j ↔ k < i := by
    dsimp only [f]
    rw [value,he,show (radix t:ℤ)*a i = t*(2*a i) by simp [radix]; ring,
      mul_le_mul_iff_right₀ (by omega : (0:ℤ) < t)]
    have := h.inc (show k < k+1 by omega)
    rcases lt_or_ge k i with hk|hk
    · have := h.inc.monotone (show k+1 ≤ i from hk); omega
    · have := h.inc.monotone hk; omega
  have disj : Disjoint ((range (j+1)).image a) ((range i).image f) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    obtain ⟨l,_,hl⟩ := mem_image.mp hy
    exact h.avoids l k hl
  have cover : (range (j+1)).image a ∪ (range i).image f = Icc 1 (a j) := by
    ext z
    simp only [mem_union,mem_image,mem_range,mem_Icc]
    constructor
    · rintro (⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩)
      · exact ⟨h.growth k |>.trans' (by omega),h.inc.monotone (by omega)⟩
      · refine ⟨?_,(below k).mpr hk⟩
        have hp := h.pos k
        have hq := h.pos (k+1)
        have := mul_pos (show (0:ℤ) < t by omega) (add_pos hp hq)
        unfold f
        rw [value]
        omega
    rintro ⟨lo,hi⟩
    by_cases hx : Occurs a z
    · obtain ⟨k,rfl⟩ := hx
      exact Or.inl ⟨k,Nat.lt_succ_of_le (h.inc.le_iff_le.mp hi),rfl⟩
    obtain ⟨k,hk⟩ := (hole h (by omega : 0 < z)).mp hx
    have hf : f k = z := (value _ _ _).trans hk
    exact Or.inr ⟨k,(below k).mp (hf.trans_le hi),hf⟩
  have eq := congrArg Finset.card cover
  rw [card_union_of_disjoint disj,card_image_of_injective _ h.inc.injective,
    card_image_of_injective _ (ordered h).injective,card_range,card_range,Int.card_Icc] at eq
  have := h.pos j
  omega

theorem lift_term (h : (pair t ht).Run a) (i : ℕ) :
    ∃ j, a j = (radix t:ℤ)*a i ∧ err (radix t) a j = (radix t:ℤ)+1-err (radix t) a i := by
  obtain ⟨j,hj⟩ := (scale h (h.pos i).le).mpr ⟨i,rfl⟩
  have he := rank h hj
  refine ⟨j,hj,?_⟩
  unfold err
  rw [show (j:ℤ)+1 = a j - i by omega,hj]
  ring

theorem lift_next (h : (pair t ht).Run a) (i : ℕ) :
    ∃ j, a j = (radix t:ℤ)*a i+1 ∧ err (radix t) a j = (radix t:ℤ)+2-err (radix t) a i := by
  obtain ⟨j,hj,he⟩ := lift_term h i
  have hb := base_lb ht
  obtain ⟨k,hk⟩ := other h (h.pos i).le (r := 1) (by decide) (by omega) (by omega)
  have hjk := h.inc.lt_iff_lt.mp (show a j < a k by omega)
  have h1 := h.inc.monotone (show j+1 ≤ k from hjk)
  have h2 := h.inc (show j < j+1 by omega)
  refine ⟨j+1,by omega,?_⟩
  have eq : a (j+1) = a j+1 := by omega
  unfold err at *
  rw [eq,Nat.cast_succ]
  linarith

/-- Both signs can be produced starting at any term. -/
theorem two_digits (h : (pair t ht).Run a) (i : ℕ) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    ∃ j, ((radix t:ℤ)^2)*a i ≤ a j ∧ a j < ((radix t:ℤ)^2)*(a i+1) ∧
      err (radix t) a j = err (radix t) a i+z := by
  have hb := base_lb ht
  have hb' : 4 ≤ (radix t:ℤ) := by omega
  have hsq := mul_le_mul_of_nonneg_right hb' (show 0 ≤ (radix t:ℤ) by omega)
  rcases hz with rfl|rfl
  · obtain ⟨j,hj,ej⟩ := lift_term h i
    obtain ⟨k,hk,ek⟩ := lift_next h j
    rw [hj] at hk
    exact ⟨k,by linarith,by linarith,by omega⟩
  · obtain ⟨j,hj,ej⟩ := lift_next h i
    obtain ⟨k,hk,ek⟩ := lift_term h j
    rw [hj] at hk
    exact ⟨k,by linarith,by linarith,by omega⟩

theorem excursions (h : (pair t ht).Run a) (i l : ℕ) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    ∃ j, ((radix t:ℤ)^(2*l))*a i ≤ a j ∧ a j < ((radix t:ℤ)^(2*l))*(a i+1) ∧
      err (radix t) a j = err (radix t) a i+l*z := by
  induction l with
  | zero => exact ⟨i,by simp⟩
  | succ l ih =>
    obtain ⟨j,hj,hu,ej⟩ := ih
    obtain ⟨k,hk,hk',ek⟩ := two_digits h j hz
    refine ⟨k,?_,?_,?_⟩
    · rw [show 2*(l+1) = 2+2*l by omega,pow_add,mul_assoc]
      exact (mul_le_mul_of_nonneg_left hj (sq_nonneg _)).trans hk
    · rw [show 2*(l+1) = 2+2*l by omega,pow_add,mul_assoc]
      exact hk'.trans_le (mul_le_mul_of_nonneg_left (by omega) (sq_nonneg _))
    · rw [ek,ej,Nat.cast_succ]
      ring

theorem both_signs (h : (pair t ht).Run a) (l : ℕ) :
    ∃ i j, a i < 2*(radix t:ℤ)^(2*l) ∧ a j < 2*(radix t:ℤ)^(2*l) ∧
      err (radix t) a i = 1+(l:ℤ) ∧ err (radix t) a j = 1-(l:ℤ) := by
  obtain ⟨i,_,hi,ei⟩ := excursions h 0 l (z := 1) (Or.inl rfl)
  obtain ⟨j,_,hj,ej⟩ := excursions h 0 l (z := -1) (Or.inr rfl)
  have zero : err (radix t) a 0 = 1 := by simp [err,first h]
  rw [first h] at hi hj
  exact ⟨i,j,by linarith,by linarith,by omega,by omega⟩

/-- No affine function of the index can approximate the sequence to
bounded error. Cross-products also exclude irrational slopes. -/
theorem no_line (h : (pair t ht).Run a) (M : ℤ) :
    ∃ i j : ℕ, M*((i:ℤ)+1 + ((j:ℤ)+1)) <
      ((i:ℤ)+1)*a j - ((j:ℤ)+1)*a i := by
  let b := (radix t:ℤ)
  have hb : 0 < b := by have := base_lb ht; unfold b; omega
  obtain ⟨i,j,_,_,ei,ej⟩ := both_signs h ((b*M).toNat+2)
  have hi : b*M < err (radix t) a i := by omega
  have hj : b*M < -err (radix t) a j := by omega
  have h1 := mul_lt_mul_of_pos_left hi (show (0:ℤ) < (j:ℤ)+1 by omega)
  have h2 := mul_lt_mul_of_pos_left hj (show (0:ℤ) < (i:ℤ)+1 by omega)
  refine ⟨i,j,lt_of_mul_lt_mul_left ?_ hb.le⟩
  unfold err at h1 h2
  unfold b at *
  linarith only [h1,h2]

end Greedy.Spectral
