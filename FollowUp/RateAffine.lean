module

public import FollowUp.RateRaw

/-!
# Transporting consecutive blocks by a translation

Writing a translation as f(x)+a=x+b avoids an integer-valued offset.
Both membership and nonmembership are needed. Transporting only the
selected sites could leave unaccounted sites between the images.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

theorem image_interval {C A B : Finset ℕ} {x y a b : ℕ} {f : ℕ → ℕ}
    (hb : Block C B) (hx : x ∈ B) (hy : y ∈ B)
    (bounds : ∀ t ∈ B, x ≤ t ∧ t ≤ y)
    (shift : ∀ t, x ≤ t → t ≤ y → f t + a = t + b)
    (mem : ∀ t, x ≤ t → t ≤ y → (t ∈ C ↔ f t ∈ A)) :
    B.image f = Icc (f x) (f y) ∩ A := by
  have fx := shift x le_rfl (bounds x hx).2
  have fy := shift y (bounds y hy).1 le_rfl
  ext z
  rw [mem_image,mem_inter,mem_Icc]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨l,r⟩ := bounds t ht
    have := shift t l r
    exact ⟨⟨by omega,by omega⟩,(mem t l r).mp (hb.sub ht)⟩
  rintro ⟨⟨l,r⟩,hz⟩
  let t := z+a-b
  have lt : x ≤ t := by unfold t; omega
  have rt : t ≤ y := by unfold t; omega
  have e : f t = z := by
    have := shift t lt rt
    unfold t at *
    omega
  exact ⟨t,hb.convex x hx y hy t ((mem t lt rt).mpr (e.symm ▸ hz)) lt rt,e⟩

theorem translated_exclusion {C A B : Finset ℕ} {x y a b z : ℕ} {f : ℕ → ℕ}
    (free : ConsecutiveSumFree A) (hb : Block C B) (hk : 2 ≤ B.card)
    (hx : x ∈ B) (hy : y ∈ B) (bounds : ∀ t ∈ B, x ≤ t ∧ t ≤ y)
    (shift : ∀ t, x ≤ t → t ≤ y → f t + a = t + b)
    (mem : ∀ t, x ≤ t → t ≤ y → (t ∈ C ↔ f t ∈ A))
    (hit : z + B.card*a = total B + B.card*b) : z ∉ A := by
  have eq := image_interval hb hx hy bounds shift mem
  have h (t : ℕ) (ht : t ∈ B) : f t+a = t+b := shift t (bounds t ht).1 (bounds t ht).2
  have inj : Set.InjOn f ↑B := by
    intro u hu v hv e
    have := h u hu
    have := h v hv
    omega
  have count : 2 ≤ (Icc (f x) (f y) ∩ A).card := by rw [← eq,card_image_of_injOn inj];exact hk
  have sumEq : (∑ t ∈ B, (f t+a)) = ∑ t ∈ B, (t+b) := sum_congr rfl h
  rw [sum_add_distrib,sum_add_distrib] at sumEq
  have hs : (∑ t ∈ B, f t) = z := by
    have h' : (∑ t ∈ B, f t)+B.card*a = total B+B.card*b := by simpa [total] using sumEq
    omega
  have no := free (f x) (f y) count
  rw [← eq,sum_image inj,hs] at no
  exact no

theorem translate_eq {W N M u g x j : ℕ} (eq : index W x g = j) :
    translate W N M u g x + g*W*j = x + g*W*origin W N M u j := by
  rw [translate,eq]
  have e : g*W*j+x%(g*W) = x := by rw [← eq,index,Nat.div_add_mod]
  omega

theorem index_mono {W x y g : ℕ} (h : x ≤ y) : index W x g ≤ index W y g :=
  Nat.div_le_div_right h

theorem index_sandwich {W x y t g : ℕ} (h : index W x g = index W y g)
    (l : x ≤ t) (r : t ≤ y) : index W t g = index W x g := by
  exact le_antisymm (le_trans (index_mono r) h.ge) (index_mono l)

end Greedy.Rates
