module

public import FollowUp.PairCompletion

/-!
# Recovering a set and its two parameters
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Pairs
open Finset Extremal
open Thirds (seq)

noncomputable def build (k : ℕ) (R C : Finset ℤ) := finish k (place k (stem k R) C)

variable {k : ℕ} {R C S : Finset ℤ}

theorem build_spec (pk : 2 ≤ k) (r : Good (smaller k) R)
    (c : C ⊆ room k (stem k R)) :
    Good k (build k R C) ∧ root k (build k R C)=R ∧ chosen k (build k R C)=C := by
  have t := r.stem_heart (show 1 ≤ k by omega)
  have p := frame pk t c
  have h := finish_cut p.within
  unfold build
  refine ⟨p.good,?_,?_⟩
  · have u := chain pk
    have l := root_bound (show 1 ≤ k by omega)
    unfold root
    rw [← twice _ (show (stop (smaller k):ℤ) ≤ seq (k+1) by omega),h,
        ← twice _ l,first_part pk t c]
    exact r.root_stem (by omega)
  have q : chosen k (finish k (place k (stem k R) C)) = chosen k (place k (stem k R) C) := by
    have v := chain pk
    ext z
    simp only [chosen,mem_inter,mem_Ioo,mem_finish]
    exact ⟨fun a => ⟨a.1.resolve_right (fun b => by omega),a.2⟩,fun a => ⟨Or.inl a.1,a.2⟩⟩
  exact q.trans (selections pk t c)

namespace Good
variable (p : Good k S)
include p

theorem choices (pk : 2 ≤ k) : chosen k S ⊆ room k (stem k (root k S)) := by
  rw [p.stem_root (by omega)]
  intro z mem
  obtain ⟨m,t⟩ := mem_inter.mp mem
  exact mem_room.mpr ⟨mem_Ioo.mp t,fun hit => free_iff.mp p.valid _ m (sums_sub _ _ hit)⟩

theorem place_root (pk : 2 ≤ k) :
    place k (stem k (root k S)) (chosen k S) = cut S (seq (k+1)) := by
  rw [p.stem_root (by omega)]
  have b := chain pk
  ext z
  rw [mem_place,chosen,mem_inter,mem_Ioo,mem_cut,mem_cut]
  constructor
  · rintro (rfl|rfl|h|h)
    · exact ⟨p.together.2.1,le_rfl⟩
    · exact ⟨p.together.1,b.2.le⟩
    · exact ⟨h.1,by omega⟩
    exact ⟨h.1,by omega⟩
  rintro ⟨m,l⟩
  by_cases gt : seq k < z
  · exact Or.inl (le_antisymm l (p.together.2.2.2 _ m gt))
  by_cases low : z ≤ seq (half k)
  · exact Or.inr (Or.inr (Or.inl ⟨m,low⟩))
  exact Or.inr (or_iff_not_imp_left.mpr fun ne => Or.inr ⟨m,by omega⟩)

theorem rebuild (pk : 2 ≤ k) : build k (root k S) (chosen k S)=S := by
  rw [build,p.place_root pk]
  ext z
  rw [mem_finish,mem_cut]
  by_cases low : z ≤ seq (k+1)
  · exact ⟨fun h => (h.resolve_right (fun a => a.1.1.not_ge low)).1,
      fun m => Or.inl ⟨m,low⟩⟩
  have hi : (lastInput (stop k):ℤ) < z := by
    unfold lastInput stop
    unfold seq at low
    split <;> omega
  constructor
  · rintro (h|h)
    · exact False.elim (low h.2)
    have s := sum_local p.together.2.1
      (show z ≤ 2*seq (k+1) by have := h.1.2;unfold stop at this;unfold seq;omega)
    exact (p.filled hi h.1.2).mpr (fun y => h.2 (s.mpr y))
  intro m
  exact Or.inr ⟨⟨lt_of_not_ge low,(mem_Ioc.mp (p.within m)).2⟩,
    fun hit => free_iff.mp p.valid _ m (sums_sub _ _ hit)⟩

end Good
end Greedy.Pairs
