module

public import FollowUp.RateChoice

/-!
# Weighted choices at several integer dilations

A label is a pair consisting of an index and a ticket number. With
an injective index map, a multiplier g contributes exactly w(g) labels.
Bounds for the ambient union and preferred intersection can be used
without dividing by the cardinality of either set.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

abbrev Label := ℕ × ℕ

def layer (F : Finset ℕ) (idx w : ℕ → ℕ) : Finset Label :=
  F.biUnion fun g => {idx g} ×ˢ range (w g)

theorem mem_layer {F : Finset ℕ} {idx w : ℕ → ℕ} {q : Label} :
    q ∈ layer F idx w ↔ ∃ g ∈ F, q.1 = idx g ∧ q.2 < w g := by
  simp only [layer,mem_biUnion,mem_product,mem_singleton,mem_range]

theorem layer_le (F : Finset ℕ) (idx w : ℕ → ℕ) :
    (layer F idx w).card ≤ ∑ g ∈ F, w g := by
  unfold layer
  apply le_trans card_biUnion_le
  simp

theorem layer_card {F : Finset ℕ} {idx : ℕ → ℕ} (w : ℕ → ℕ) (inj : Set.InjOn idx ↑F) :
    (layer F idx w).card = ∑ g ∈ F, w g := by
  unfold layer
  rw [card_biUnion]
  · simp
  intro a ha b hb ne
  apply disjoint_left.mpr
  intro q h₁ h₂
  have e₁ := mem_singleton.mp (mem_product.mp h₁).1
  have e₂ := mem_singleton.mp (mem_product.mp h₂).1
  exact ne (inj ha hb (e₁.symm.trans e₂))

structure Box where
  F : Finset ℕ
  I : Finset ℕ
  w : ℕ → ℕ
  G : ℕ

def Box.mass (b : Box) : ℕ := ∑ g ∈ b.F, b.w g
def Box.bad (b : Box) : ℕ := ∑ g ∈ b.F \ b.I, b.w g
def Box.raw (b : Box) (U : Finset ℕ) : ℕ := ∑ g ∈ b.F ∩ U, b.w g

structure Smooth (b : Box) (K L : ℕ) : Prop where
  pos : 0 < b.mass
  top : 0 < b.G
  bounds : ∀ g ∈ b.F, 0 < g ∧ g ≤ b.G
  inner : b.I ⊆ b.F
  small : L*b.bad ≤ b.mass
  up : ∀ g ∈ b.I, ∀ k, 1 ≤ k → k ≤ K → k*g ∈ b.F
  down : ∀ a ∈ b.I, ∀ k, 1 ≤ k → k ≤ K → ∃ g ∈ b.F, a = k*g
  close : ∀ g ∈ b.F, ∀ k, 1 ≤ k → k ≤ K → k*g ∈ b.F →
    L*b.w g ≤ L*b.w (k*g) + k*b.w g ∧ L*b.w (k*g) ≤ L*b.w g + 2*k*b.w g

theorem Box.raw_le (b : Box) (U : Finset ℕ) : b.raw U ≤ b.mass :=
  sum_le_sum_of_subset inter_subset_left

theorem Box.raw_inside (b : Box) (U : Finset ℕ) :
    b.raw U ≤ (∑ g ∈ b.I ∩ U, b.w g) + b.bad := by
  have sub : b.F ∩ U ⊆ (b.I ∩ U) ∪ (b.F \ b.I) := by
    intro x hx
    rw [mem_inter] at hx
    by_cases h : x ∈ b.I
    · exact mem_union_left _ (mem_inter.mpr ⟨h,hx.2⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx.1,h⟩)
  have dis : Disjoint (b.I ∩ U) (b.F \ b.I) := by
    exact disjoint_left.mpr (fun _ h k => (mem_sdiff.mp k).2 (mem_inter.mp h).1)
  unfold Box.raw Box.bad
  rw [← sum_union dis]
  exact sum_le_sum_of_subset sub

theorem score_bound {T L h f d a : ℕ} (ht : T ≤ d) (hf : f ≤ T)
    (hd : L*d ≤ L*T+3*h*T) (ha : L*f ≤ L*a+2*h*T) :
    (L*f-5*h*T)*d ≤ L*T*a := by
  rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
  calc
    _ = f*(L*d) := by ring
    _ ≤ f*(L*T+3*h*T) := Nat.mul_le_mul_left f hd
    _ = T*(L*f)+3*h*T*f := by ring
    _ ≤ T*(L*a+2*h*T) + 3*h*T*T :=
      Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hf)
    _ = L*T*a + 5*h*T*T := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _

end Greedy.Rates
