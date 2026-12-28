module

public import Conjectures.Pascal.Triangle

/-!
# Counting the binary patterns

At each binary place the pair of digits is 00, 01 or 11.
Appending a digit pair is injective, so the triangle contains 3^e cells.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Pascal

abbrev Cell := ℤ × ℤ

def digits : Finset Cell := {(0,0),(0,1),(1,1)}

theorem digits_mem {u v : ℤ} : (u,v) ∈ digits ↔ 0 ≤ u ∧ u ≤ v ∧ v ≤ 1 := by
  simp only [digits, mem_insert, mem_singleton, Prod.mk.injEq]
  omega

def extend : Cell × Cell → Cell := fun ((r,k),(u,v)) => (2*r+u,2*k+v)

def triangle : ℕ → Finset Cell
  | 0 => {(0,0)}
  | e+1 => (triangle e ×ˢ digits).image extend

theorem mem_triangle {e : ℕ} {r k : ℤ} : (r,k) ∈ triangle e ↔ Tri e r k := by
  induction e generalizing r k with
  | zero => simp [triangle,Tri]
  | succ e ih =>
    rw [triangle,Tri,mem_image]
    constructor
    · rintro ⟨⟨⟨x,y⟩,⟨u,v⟩⟩, hm, h⟩
      rw [mem_product, digits_mem, ih] at hm
      change (2*x+u,2*y+v) = (r,k) at h
      rw [Prod.mk.injEq] at h
      rw [show r/2 = x by omega,show k/2 = y by omega]
      exact ⟨by omega,hm.1⟩
    · rintro ⟨hv,hm⟩
      refine ⟨((r/2,k/2),(r%2,k%2)),mem_product.mpr ⟨ih.mpr hm,digits_mem.mpr (by omega)⟩,?_⟩
      simp only [extend,Prod.mk.injEq]
      omega

theorem triangle_card (e : ℕ) : (triangle e).card = 3^e := by
  induction e with
  | zero => simp [triangle]
  | succ e ih =>
    rw [triangle, card_image_of_injOn,card_product,ih,show digits.card = 3 by decide,pow_succ]
    rintro ⟨⟨r,k⟩,⟨u,v⟩⟩ hx ⟨⟨r',k'⟩,⟨u',v'⟩⟩ hy h
    simp only [mem_coe,mem_product,digits_mem] at hx hy
    simp only [extend,Prod.mk.injEq] at h ⊢
    omega

end Greedy.Pascal
