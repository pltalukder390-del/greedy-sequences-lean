module

public import FollowUp.UpperMarks

/-!
# Pair-sum accounting in a single dyadic band
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

open scoped Classical
noncomputable section

def mass (A : Finset ℕ) (n : ℕ) := ((range n).filter (· ∈ A)).card

theorem holes_eq (A : Finset ℕ) (x : ℕ) :
    holes A x = ((range x).filter (Hole A)).card := by
  simp only [holes,mark,sum_boole,Nat.cast_id]

theorem split_slice (p : ℕ → Prop) [DecidablePred p] {x y : ℕ} (le : x ≤ y) :
    ((range y).filter p).card =
      ((range x).filter p).card + ((Ico x y).filter p).card := by
  have d : Disjoint ((range x).filter p) ((Ico x y).filter p) := by
    rw [disjoint_left]
    intro z a b
    have := mem_range.mp (mem_filter.mp a).1
    have := (mem_Ico.mp (mem_filter.mp b).1).1
    omega
  rw [← card_union_of_disjoint d]
  congr 1
  ext z
  simp only [mem_union,mem_filter,mem_range,mem_Ico]
  by_cases h : p z <;> simp [h]
  omega

variable {A : Finset ℕ}

theorem classify_slice (f : Free A) (s : Finset ℕ) :
    (s.filter (· ∈ A)).card + (s.filter (Forced A)).card + (s.filter (Hole A)).card =
      s.card := by
  have dis : Disjoint (s.filter (· ∈ A)) (s.filter (Forced A)) := by
    rw [disjoint_left]
    exact fun _ h q => (mem_filter.mp q).2.absent f (mem_filter.mp h).2
  have e : s.filter (· ∈ A) ∪ s.filter (Forced A) = s.filter (fun z => ¬Hole A z) := by
    ext z
    simp only [mem_union,mem_filter,Hole,not_and,not_not]
    tauto
  rw [← card_union_of_disjoint dis,e,Nat.add_comm,card_filter_add_card_filter_not]

theorem forced_supply (A : Finset ℕ) (n : ℕ) :
    ((Ico (n/4) (n/2)).filter (· ∈ A)).card ≤
      ((Ico (n/2) n).filter (Forced A)).card + 1 := by
  let B := (Ico (n/4) (n/2)).filter (· ∈ A)
  let T := (Ico (n/2) n).filter (Forced A)
  change B.card ≤ T.card + 1
  by_cases ne : B.Nonempty
  · let C := B.erase (B.min' ne)
    have before : ∀ x ∈ C, ∃ a ∈ B, Next A a x := by
      intro x hx
      have lo := B.min'_lt_of_mem_erase_min' ne hx
      let D := B.filter (· < x)
      have d : D.Nonempty := ⟨_,mem_filter.mpr ⟨B.min'_mem ne,lo⟩⟩
      let a := D.max' d
      have m : a ∈ D := D.max'_mem d
      obtain ⟨ha,lt⟩ := mem_filter.mp m
      have hx' : x ∈ B := (mem_erase.mp hx).2
      have ka := mem_filter.mp ha
      have kx := mem_filter.mp hx'
      refine ⟨a,ha,lt,ka.2,kx.2,?_⟩
      intro y hy
      by_cases h : x ≤ y
      · exact Or.inr h
      by_cases b : y ≤ a
      · exact Or.inl b
      have left := (mem_Ico.mp ka.1).1
      have right := (mem_Ico.mp kx.1).2
      have hy' : y ∈ B := mem_filter.mpr ⟨mem_Ico.mpr (by omega),hy⟩
      exact Or.inl (le_max' D y (mem_filter.mpr ⟨hy',by omega⟩))
    choose! a ma ga using before
    have card : C.card ≤ T.card := by
      apply card_le_card_of_injOn (fun x => a x + x)
      · intro x hx
        have q := ga x hx
        have lo := (mem_Ico.mp (mem_filter.mp (ma x hx)).1).1
        have hi := (mem_Ico.mp (mem_filter.mp (mem_erase.mp hx).2).1).2
        have := q.lt
        exact mem_filter.mpr ⟨mem_Ico.mpr (by dsimp; omega),a x,x,q,rfl⟩
      · intro x hx y hy eq
        have q := ga x hx
        have p := ga y hy
        have := q.clear _ p.right
        have := p.clear _ q.right
        have := q.lt
        have := p.lt
        dsimp at eq
        omega
    dsimp [C] at card
    rw [card_erase_of_mem (B.min'_mem ne)] at card
    omega
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    omega

/-- Count below an integer endpoint. The loss from the generating row is at most one. -/
theorem layer (f : Free A) (n : ℕ) :
    2*mass A n + 2*holes A n ≤
      2*mass A (n/4) + 2*holes A (n/2) + n + 3 := by
  have eq := classify_slice f (Ico (n/2) n)
  rw [Nat.card_Ico] at eq
  have s := forced_supply A n
  unfold mass
  rw [holes_eq,holes_eq,split_slice (· ∈ A) (show n/2 ≤ n by omega),
    split_slice (· ∈ A) (show n/4 ≤ n/2 by omega),
    split_slice (Hole A) (show n/2 ≤ n by omega)]
  omega

end

end Greedy.Upper
