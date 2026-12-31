module

public import FollowUp.HarmonicStream
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Reading exact consecutive sums from a finite window
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

/-- A window is represented by the set of its marked offsets. -/
noncomputable def clip (a : Stream) (n w : ℕ) : Finset ℕ := by
  classical
  exact (range w).filter fun x => a.has (n+x)

theorem mem_clip {a : Stream} {n w x : ℕ} :
    x ∈ clip a n w ↔ x < w ∧ a.has (n+x) := by
  simp [clip]

theorem zero_clip {a : Stream} {n w : ℕ} (pw : 0 < w) :
    0 ∈ clip a n w ↔ a.has n := by simp [mem_clip,pw]

theorem clip_sub (a : Stream) (n w : ℕ) : clip a n w ⊆ range w :=
  fun _ h => mem_range.mpr (mem_clip.mp h).1

def part (U : Finset ℕ) (x y : ℕ) := U.filter (fun z => x ≤ z ∧ z ≤ y)

def spans (k : ℕ) (U : Finset ℕ) : Finset (ℕ × ℕ) :=
  (U ×ˢ U).filter (fun p => p.1 ≤ p.2 ∧ (part U p.1 p.2).card = k)

def inside (p : ℕ × ℕ) (U : Finset ℕ) : ℕ := ∑ x ∈ part U p.1 p.2, x

def localSums (k : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (spans k U).image (fun p => inside p U)

theorem mem_spans {x y k : ℕ} {U : Finset ℕ} :
    (x,y) ∈ spans k U ↔ x ∈ U ∧ y ∈ U ∧ x ≤ y ∧ (part U x y).card = k := by
  simp only [spans,mem_filter,mem_product,and_assoc]

variable {a : Stream} {n w x y i j : ℕ}

theorem clip_part (hx : a i = n+x) (hy : a j = n+y) (lt : y < w) :
    part (clip a n w) x y = (Icc i j).image (fun r => a r - n) := by
  ext z
  simp only [part,mem_filter,mem_clip,Stream.has,mem_image,mem_Icc]
  constructor
  · rintro ⟨⟨_,r,hr⟩,l,u⟩
    exact ⟨r,⟨a.inc.le_iff_le.mp (by omega),a.inc.le_iff_le.mp (by omega)⟩,by omega⟩
  · rintro ⟨r,⟨l,u⟩,rfl⟩
    have := a.inc.monotone l
    have := a.inc.monotone u
    exact ⟨⟨by omega,r,by omega⟩,by omega,by omega⟩

theorem clip_card (hx : a i = n+x) (hy : a j = n+y) (lt : y < w) :
    (part (clip a n w) x y).card = j+1-i := by
  rw [clip_part hx hy lt,card_image_of_injOn,Nat.card_Icc]
  intro r hr s hs eq
  have l := a.inc.monotone (mem_Icc.mp hr).1
  have m := a.inc.monotone (mem_Icc.mp hs).1
  change a r - n = a s - n at eq
  exact a.inc.injective (by omega)

theorem read_span {k : ℕ} (h : (x,y) ∈ spans k (clip a n w)) :
    ∃ i, a i = n+x ∧ a (i+(k-1)) = n+y ∧ y < w := by
  rw [mem_spans,mem_clip,mem_clip] at h
  obtain ⟨⟨_,i,hi⟩,⟨lt,j,hj⟩,ord,card⟩ := h
  rw [clip_card hi hj lt] at card
  have ij := a.inc.le_iff_le.mp (show a i ≤ a j by omega)
  exact ⟨i,hi,by rwa [show i+(k-1)=j by omega],lt⟩

theorem write_span {k : ℕ} (pk : 0 < k) (hx : a i = n+x)
    (hy : a (i+(k-1)) = n+y) (lt : y < w) : (x,y) ∈ spans k (clip a n w) := by
  have l := a.inc.monotone (show i ≤ i+(k-1) by omega)
  rw [mem_spans,mem_clip,mem_clip,clip_card hx hy lt]
  exact ⟨⟨by omega,i,hx⟩,⟨lt,_,hy⟩,by omega,by omega⟩

theorem clip_amount (hx : a i = n+x) (hy : a j = n+y) (lt : y < w) :
    (j+1-i)*n + inside (x,y) (clip a n w) = ∑ r ∈ Icc i j, a r := by
  rw [inside,clip_part hx hy lt,sum_image]
  · have e : ∑ _ ∈ Icc i j, n = (j+1-i)*n := by simp [Nat.card_Icc]
    rw [← e,← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    have := a.inc.monotone (mem_Icc.mp hr).1
    omega
  · intro r hr s hs eq
    have h := a.inc.monotone (mem_Icc.mp hr).1
    have m := a.inc.monotone (mem_Icc.mp hs).1
    change a r - n = a s - n at eq
    exact a.inc.injective (by omega)

theorem amount {k : ℕ} (hk : k = 2 ∨ k = 3) (hx : a i = n+x)
    (hy : a (i+(k-1)) = n+y) (lt : y < w) :
    k*n + inside (x,y) (clip a n w) = a.series k i := by
  have z := clip_amount hx hy lt
  rw [show i+(k-1)+1-i=k by omega] at z
  rw [z]
  rcases hk with rfl|rfl
  · rw [show (2:ℕ)-1=1 by rfl,sum_Icc_succ_top (by omega)]
    simp
  · rw [show (3:ℕ)-1=2 by rfl,show i+2=i+1+1 by rfl,
      sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega)]
    simp

end Greedy.Harmonic
