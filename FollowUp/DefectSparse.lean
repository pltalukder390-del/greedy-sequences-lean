module

public import FollowUp.DefectNarrow

/-!
# Counting positions on the two sides of the exceptional mark
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

variable {n : ℕ} {a : ℕ → ℤ} {x y u v : ℤ}

theorem extra_count (p : 0 < n) (inc : StrictMono a) (x : ℤ) :
    (allSites (rest n) a x (x+n+7)).card ≤ n+1 := by
  have s := period_le n
  have t : Common (rest n) (period n) := by
    intro F h
    refine ⟨family_pos n _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ h))),?_⟩
    rw [rest_slope h]
  have e : (load (period n) (rest n):ℤ) = (rest n).length*(1:ℤ) := by
    apply constant_load
    intro F h
    rw [portion,rest_slope h,Int.ediv_self (by omega)]
    decide
  have b := total_bound (show 0 < period n by omega) t inc x
  have sub : allSites (rest n) a x (x+n+7) ⊆ allSites (rest n) a x (x+period n) := by
    intro z h
    obtain ⟨l,g,f⟩ := all_iff.mp h
    exact all_iff.mpr ⟨l,by unfold period; omega,f⟩
  have h := card_le_card sub
  have f : (rest n).length = n+1 := by simp [rest]
  omega

theorem free_segment (p : 0 < n) (inc : StrictMono a)
    (w : Covered (family n) a x (x+n+7))
    (lo : x ≤ u) (hi : v ≤ x+n+7)
    (absent : ∀ t, u ≤ t → t < v → ¬Output (special n) a t) :
    (Ico u v \ allSites (rest n) a x (x+n+7)).card ≤ 2 := by
  have out {z : ℤ} (l : u ≤ z) (r : z < v)
      (h : z ∉ Ico u v \ allSites (rest n) a x (x+n+7)) : Marked (rest n) a z := by
    by_contra g
    exact h (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨l,r⟩,fun e => g (all_iff.mp e).2.2⟩)
  apply sparse_two inc
  · intro t f
    obtain ⟨m,b⟩ := mem_sdiff.mp f
    obtain ⟨l,r⟩ := mem_Ico.mp m
    rcases family_mark.mp (w t (by omega) (by omega)) with g|g|g
    · exact g
    · exact (absent t l r g).elim
    exact (b (all_iff.mpr ⟨by omega,by omega,g⟩)).elim
  intro i m j k l
  obtain ⟨s,_⟩ := mem_Ico.mp (mem_sdiff.mp m).1
  obtain ⟨_,r⟩ := mem_Ico.mp (mem_sdiff.mp k).1
  by_contra! bad
  exact no_adjacent p inc w (by omega : x ≤ i+1) (by omega)
    (out (by omega) (by omega) bad.1) (by rw [show i+1+1=i+2 by omega]; exact out (by omega) (by omega) bad.2)

theorem special_place (p : 0 < n) (inc : StrictMono a) (x : ℤ) :
    ∃ t, x ≤ t ∧ t ≤ x+n+7 ∧ ∀ z, x ≤ z → z < x+n+7 → Output (special n) a z → z=t := by
  by_cases h : ∃ t, x ≤ t ∧ t < x+n+7 ∧ Output (special n) a t
  · obtain ⟨t,l,r,u⟩ := h
    exact ⟨t,l,r.le,fun z b c v => unique_special p inc v u (by omega) (by omega)⟩
  exact ⟨_,by omega,le_refl (x+n+7),fun z b c u => (h ⟨z,b,c,u⟩).elim⟩

theorem exact_width_upper (n : ℕ) : Uniform (family n) ((n:ℤ)+7) := by
  by_cases p : n = 0
  · subst n
    exact small_seven
  have pos : 0 < n := by omega
  intro a inc x y w
  by_contra! h
  have cov := w.sub (le_refl x) (show x+n+7 ≤ y by omega)
  obtain ⟨t,l,r,e⟩ := special_place pos inc x
  let A := allSites (rest n) a x (x+n+7)
  let B := Ico x t \ A
  let C := Ico (t+1) (x+n+7) \ A
  have b : B.card ≤ 2 := free_segment pos inc cov le_rfl r
    (fun z u v m => (ne_of_lt v) (e z u (by omega) m))
  have c : C.card ≤ 2 := free_segment pos inc cov (by omega) le_rfl
    (fun z u v m => (show z ≠ t by omega) (e z (by omega) v m))
  have extra : A.card ≤ n+1 := extra_count pos inc x
  have sub : Ico x (x+n+7) ⊆ A ∪ (insert t (B ∪ C)) := by
    intro z m
    obtain ⟨s,g⟩ := mem_Ico.mp m
    simp only [B,C,mem_union,mem_insert,mem_sdiff,mem_Ico]
    by_cases zz : z ∈ A
    · exact Or.inl zz
    right
    rcases lt_trichotomy z t with al|al|al
    · exact Or.inr (Or.inl ⟨⟨s,al⟩,zz⟩)
    · exact Or.inl al
    exact Or.inr (Or.inr ⟨⟨by omega,g⟩,zz⟩)
  have d := card_le_card sub
  rw [Int.card_Ico] at d
  have h0 := card_union_le A (insert t (B ∪ C))
  have h1 := card_insert_le t (B ∪ C)
  have h2 := card_union_le B C
  omega

end Greedy.Defect
