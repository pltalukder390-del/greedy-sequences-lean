module

public import FollowUp.HarmonicExtension

/-!
# Finite sets, including the empty set, with only three short exclusions
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

namespace Tail

variable {A : Finset ℕ} {i j N : ℕ}

theorem block_eq (N : ℕ) (pos : ∀ x ∈ A, 0 < x) (hj : j < A.card) :
    Icc (stream N pos i) (stream N pos j) ∩ A =
      (Icc i j).image (stream N pos).val := by
  let a := stream N pos
  ext x
  rw [mem_inter,mem_image]
  constructor
  · rintro ⟨h,hx⟩
    obtain ⟨t,_,e⟩ := enumerate N hx
    change a t = x at e
    subst x
    exact ⟨t,mem_Icc.mpr ⟨a.inc.le_iff_le.mp (mem_Icc.mp h).1,
      a.inc.le_iff_le.mp (mem_Icc.mp h).2⟩,rfl⟩
  · rintro ⟨t,h,rfl⟩
    obtain ⟨l,r⟩ := mem_Icc.mp h
    exact ⟨mem_Icc.mpr ⟨a.inc.monotone l,a.inc.monotone r⟩,initial N (r.trans_lt hj)⟩

theorem forbidden (N : ℕ) (pos : ∀ x ∈ A, 0 < x) (free : ShortFree A)
    (lt : i < j) (width : j ≤ i+3) :
    ¬(stream N pos).has (∑ r ∈ Icc i j, stream N pos r) := by
  let a := stream N pos
  rintro ⟨t,e⟩
  have lo : a j < ∑ r ∈ Icc i j, a r := by
    have sub : ({i,j} : Finset ℕ) ⊆ Icc i j := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> simp [lt.le]
    have p := sum_le_sum_of_subset (f := a.val) sub
    rw [sum_pair lt.ne] at p
    have := a.pos i
    omega
  have up : ∑ r ∈ Icc i j, a r ≤ 4*a j := by
    calc
      _ ≤ ∑ _r ∈ Icc i j, a j := sum_le_sum fun _ h => a.inc.monotone (mem_Icc.mp h).2
      _ = (j+1-i)*a j := by simp [Nat.card_Icc]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  change a t = ∑ r ∈ Icc i j, a r at e
  have jt := a.inc.lt_iff_lt.mp (lo.trans_eq e.symm)
  by_cases ht : t < A.card
  · have h := free (a i) (a j)
    unfold a at h
    rw [block_eq N pos (jt.trans ht),card_image_of_injective _ (stream N pos).inc.injective,
      Nat.card_Icc,sum_image (stream N pos).inc.injective.injOn] at h
    have s : a t ∈ A := initial N ht
    rw [e] at s
    exact h (by omega) (by omega) s
  · exact (large N pos jt (by omega)).not_ge (e.trans_le up)

theorem free_stream (N : ℕ) (pos : ∀ x ∈ A, 0 < x) (free : ShortFree A) :
    (stream N pos).Free := by
  constructor
  · intro k hk i
    have z := forbidden (i := i) (j := i+(k-1)) N pos free (by omega) (by omega)
    rcases hk with rfl|rfl
    · rw [show (2:ℕ)-1=1 by rfl,sum_Icc_succ_top (by omega)] at z
      simpa only [Stream.pair,sum_singleton,Icc_self] using z
    · rw [show (3:ℕ)-1=2 by rfl,show i+2=i+1+1 by rfl,
        sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega)] at z
      simpa only [Stream.triple,sum_singleton,Icc_self] using z
  · intro i
    have z := forbidden (i := i) (j := i+1+1+1) N pos free (by omega) (by omega)
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega),Icc_self,sum_singleton] at z
    exact z

end Tail

theorem finite_bound (cert : Table.Valid) {A : Finset ℕ} (pos : ∀ x ∈ A, 0 < x)
    (free : ShortFree A) {X N : ℕ} (px : 0 < X) (le : X ≤ N) :
    10000000000 * (∑ i ∈ Icc X N ∩ A, (i:ℝ)⁻¹) ≤
      6146501964 * Real.log ((N:ℝ)/X) + 566885612206 := by
  classical
  have e : (Icc X N).filter (Tail.stream N pos).has = Icc X N ∩ A := by
    ext x
    rw [mem_filter,mem_inter]
    by_cases hx : x ∈ Icc X N
    · rw [Tail.same N pos (mem_Icc.mp hx).2]
    · simp [hx]
  have h := uniform_bound cert (Tail.free_stream N pos free) px le
  rwa [mass,e] at h

end Greedy.Harmonic
