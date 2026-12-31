module

public import FollowUp.SpliceMass

/-!
# Extending an arbitrary prefix with controlled cumulative sums
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Splice
open Finset Bands

structure Valid (A : Finset ℕ) : Prop where
  pos : Positive A
  free : ConsecutiveSumFree A

structure Stage (P B C : Finset ℕ) : Prop extends Trace P B C where
  valid : Valid C
  size : C.card = P.card + B.card
  cap : ∀ t : ℕ, total P+1 < t → Below B t → Below C (3*t-1)
  align : B.Nonempty → 3*total B ≤ total C ∧ total C ≤ 3*total B+1
  saved : Saved P B C

variable {P B C : Finset ℕ} {b y : ℕ}

theorem Valid.grow (v : Valid C) (hy : Below C y)
    (py : 0 < y) (miss : ¬Hit C y) : Valid (insert y C) := by
  refine ⟨?_,free_insert hy py v.pos v.free miss⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact py
  · exact v.pos _ h

theorem stage_zero (p : Valid P) : Stage P ∅ P := by
  constructor
  · exact ⟨Subset.rfl,fun _ h nh => False.elim (nh h), fun _ hv => Or.inl hv.le⟩
  · exact p
  · simp
  · intro t ht _ x hx
    have := member_le_total hx
    omega
  · simp
  · intro t _ _
    simp [recSum,reserve,total]

theorem Stage.reserve_nonneg (st : Stage P B C) (p : 0 < total P) :
    0 ≤ reserve P B C := by
  unfold reserve
  apply sub_nonneg.mpr
  suffices h : total C ≤ total P + 3*total B by exact_mod_cast h
  rcases B.eq_empty_or_nonempty with rfl|ne
  · have h : C = P := eq_of_subset_of_card_le st.old (by simpa using st.size.le)
      |>.symm
    rw [h]
    omega
  have := st.align ne
  omega

theorem Stage.extend (st : Stage P B C) (p : 0 < total P) (ht : Below B b)
    (big : total P+1 < b) (hy : Below C y) (sm : total P+1 < y)
    (lim : y ≤ 3*b+1) (miss : ¬Hit C y)
    (eq : 3*(b+total B) ≤ y+total C ∧ y+total C ≤ 3*(b+total B)+1) :
    Stage P (insert b B) (insert y C) := by
  have al : 3*total (insert b B) ≤ total (insert y C) ∧
      total (insert y C) ≤ 3*total (insert b B)+1 := by
    rw [total_insert ht,total_insert hy]
    exact eq
  constructor
  · constructor
    · exact fun _ h => mem_insert_of_mem (st.old h)
    · intro x hx nx
      rcases mem_insert.mp hx with rfl|hx
      · exact sm
      · exact st.jump x hx nx
    · intro u hu
      rcases hu.split hy with old|rfl
      · exact (st.cuts u old).imp_right (Shadow.keep ht)
      · exact Or.inr ⟨_,Cut.total_mem _,al⟩
  · exact st.valid.grow hy (by omega) miss
  · rw [card_insert_of_notMem ht.new,card_insert_of_notMem hy.new,st.size]
    omega
  · intro t _ lt x hx
    have bt := lt b (mem_insert_self _ _)
    have xy : x ≤ y := (mem_insert.mp hx).elim (fun e => e.le) (fun h => (hy _ h).le)
    omega
  · exact fun _ => al
  · apply st.saved.add ht hy (by omega) (by omega)
    unfold reserve
    apply sub_nonneg.mpr
    have h : total (insert y C) ≤ total P + 3*total (insert b B) := by omega
    exact_mod_cast h

theorem stage_first (v : Valid P) (p : 0 < total P) (big : total P+1 < b) :
    Stage P (insert b ∅) (insert (3*b-total P) P) := by
  have hy : Below P (3*b-total P) := by
    intro x hx
    have := member_le_total hx
    omega
  apply (stage_zero v).extend p (by simp [Below]) big hy (by omega) (by omega)
  · rintro ⟨u,w,_,hw,e⟩
    have := hw.le
    omega
  · simp only [total, sum_empty] at *
    omega

theorem Stage.pick (st : Stage P B C) (p : 0 < total P) (ne : B.Nonempty)
    (ht : Below B b) (big : total P+1 < b) (free : ConsecutiveSumFree (insert b B)) :
    ∃ y, 3*b ≤ y+1 ∧ Below C y ∧ Stage P (insert b B) (insert y C) := by
  have high := st.cap b big ht
  have al := st.align ne
  let y := 3*(b+total B)-total C
  have l : 3*b ≤ y+1 := by dsimp [y];omega
  have r : y ≤ 3*b := by dsimp [y];omega
  have close : y+total C = 3*(b+total B) := by dsimp [y];omega
  have bound : Below C y := by
    intro x hx
    have := high x hx
    omega
  rcases st.toTrace.choose st.valid.pos ht big free l r with h|h
  · exact ⟨y,l,bound,st.extend p ht big bound (by omega) (by omega) h (by omega)⟩
  · have hi : Below C (y+1) := fun x hx => Nat.lt_succ_of_lt (bound x hx)
    exact ⟨y+1,by omega,hi,st.extend p ht big hi (by omega) (by omega) h (by omega)⟩

theorem Stage.next (st : Stage P B C) (p : 0 < total P) (ne : B.Nonempty)
    (ht : Below B b) (big : total P+1 < b) (free : ConsecutiveSumFree (insert b B)) :
    ∃ C', Stage P (insert b B) C' := by
  obtain ⟨y,_,_,v⟩ := st.pick p ne ht big free
  exact ⟨insert y C,v⟩

theorem splice (v : Valid P) (p : 0 < total P) (free : ConsecutiveSumFree B)
    (large : ∀ b ∈ B, total P+1 < b) : ∃ C, Stage P B C := by
  induction B using Finset.induction_on_max with
  | empty => exact ⟨P,stage_zero v⟩
  | insert b B ht ih =>
    have big := large b (mem_insert_self _ _)
    rcases B.eq_empty_or_nonempty with rfl|ne
    · exact ⟨_,stage_first v p big⟩
    obtain ⟨C,st⟩ := ih (free_drop ht free) (fun x hx => large x (mem_insert_of_mem hx))
    exact st.next p ne ht big free

end Greedy.Splice
