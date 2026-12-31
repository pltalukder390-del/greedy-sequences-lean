module

public import FollowUp.PairReduction

/-!
# Independent choices in the middle interval

The middle choices may change adjacency. We compare the sums before
and after the change, retaining only those through the upper cut.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Pairs
open Finset Extremal
open Thirds (seq)

noncomputable def room (k : ℕ) (B : Finset ℤ) :=
  Ioo (seq (half k)) (seq k) \ sums B

def place (k : ℕ) (B C : Finset ℤ) :=
  insert (seq (k+1)) (insert (seq k) (B ∪ C))

def chosen (k : ℕ) (T : Finset ℤ) := T ∩ Ioo (seq (half k)) (seq k)

structure Frame (k : ℕ) (T : Finset ℤ) : Prop where
  within : Below T (seq (k+1))
  valid : PairFree T
  origin : Heart (half k) (cut T (seq (half k)))
  last : Adj T (seq k) (seq (k+1))

variable {k : ℕ} {B C S T : Finset ℤ} {z : ℤ}

theorem chain (pk : 2 ≤ k) : seq (half k) < seq k ∧ seq k < seq (k+1) :=
  ⟨standard.inc (by unfold half;omega),standard.inc (by omega)⟩

theorem mem_place : z ∈ place k B C ↔ z=seq (k+1) ∨ z=seq k ∨ z ∈ B ∨ z ∈ C := by
  simp only [place,mem_insert,mem_union]

theorem mem_room : z ∈ room k B ↔
    (seq (half k) < z ∧ z < seq k) ∧ z ∉ sums B := by
  simp only [room,mem_sdiff,mem_Ioo]

theorem first_part (pk : 2 ≤ k) (h : Heart (half k) B) (l : C ⊆ room k B) :
    cut (place k B C) (seq (half k))=B := by
  obtain ⟨a,b⟩ := chain pk
  ext z
  rw [mem_cut,mem_place]
  constructor
  · rintro ⟨rfl|rfl|g|g,t⟩
    · omega
    · omega
    · exact g
    have := (mem_room.mp (l g)).1
    omega
  exact fun g => ⟨Or.inr (Or.inr (Or.inl g)),(mem_Ioc.mp (h.within g)).2⟩

theorem selections (pk : 2 ≤ k) (h : Heart (half k) B) (l : C ⊆ room k B) :
    chosen k (place k B C)=C := by
  have p := chain pk
  ext z
  rw [chosen,mem_inter,mem_Ioo,mem_place]
  constructor
  · rintro ⟨rfl|rfl|g|g,t⟩
    · omega
    · omega
    · have := mem_Ioc.mp (h.within g)
      omega
    exact g
  exact fun g => ⟨Or.inr (Or.inr (Or.inr g)),(mem_room.mp (l g)).1⟩

theorem Heart.low_sums (h : Heart (half k) B) (base : cut T (seq (half k))=B)
    (avoids : ∀ z ∈ T, z ∉ sums B) : cut (sums T) (seq (k+1))=sums B := by
  ext z
  rw [mem_cut]
  constructor
  · rintro ⟨hit,le⟩
    obtain ⟨a,b,g,e⟩ := mem_sums.mp hit
    have small : b ≤ seq (half k) := by
      by_contra! gt
      have q : seq (half k) ≤ a := by
        by_contra! bad
        have mem := h.last.2.1
        rw [← base] at mem
        exact gt.not_ge (g.2.2.2 _ (cut_in _ _ mem) bad)
      have st : 2*seq (half k)+2 > seq (k+1) := by unfold seq half;omega
      have f := h.next_forbidden (by omega)
      have y : b=seq (half k)+1 := by omega
      exact avoids b g.2.1 (y.symm ▸ f)
    rw [← base]
    exact sum_cut_mem.mpr ⟨a,b,g,small,e⟩
  intro hit
  have v := h.bound hit
  rw [← base] at hit
  exact ⟨sums_sub _ _ hit,by unfold half at v;unfold seq;omega⟩

theorem frame (pk : 2 ≤ k) (h : Heart (half k) B) (l : C ⊆ room k B) :
    Frame k (place k B C) := by
  obtain ⟨u,v⟩ := chain pk
  have done := first_part pk h l
  have bound : Below (place k B C) (seq (k+1)) := by
    intro z mem
    rw [mem_Ioc]
    have := peak_pos (half k)
    rcases mem_place.mp mem with rfl|rfl|a|a
    · omega
    · omega
    · have := mem_Ioc.mp (h.within a)
      omega
    have := (mem_room.mp (l a)).1
    omega
  have good : ∀ z ∈ place k B C, z ∉ sums B := by
    intro z mem hit
    have b := h.bound hit
    rcases mem_place.mp mem with rfl|rfl|a|a
    · unfold half at b
      unfold seq at b
      omega
    · have e : seq k+1=3*(half k:ℤ) := by unfold seq half at *;omega
      exact separated hit (by rw [e];exact h.last_sum)
    · exact free_iff.mp h.valid _ a hit
    exact (mem_room.mp (l a)).2 hit
  refine ⟨bound,?_,by rwa [done],?_⟩
  · apply free_iff.mpr
    intro z mem hit
    have t := mem_cut.mpr ⟨hit,(mem_Ioc.mp (bound mem)).2⟩
    rw [h.low_sums done good] at t
    exact good _ mem t
  refine ⟨mem_place.mpr (Or.inr (Or.inl rfl)),mem_place.mpr (Or.inl rfl),v,?_⟩
  intro c mem lt
  rcases mem_place.mp mem with rfl|rfl|a|a
  · exact le_rfl
  · omega
  · have := mem_Ioc.mp (h.within a)
    omega
  have := (mem_room.mp (l a)).1
  omega

end Greedy.Pairs
