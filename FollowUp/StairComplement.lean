module

public import FollowUp.StairGenerate

/-!
# From the greedy rule to the partition above the seed
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d N i k r u x : ℕ} {a b f : ℕ → ℕ}

theorem Shape.above (h : Shape s d b) (pos : ∀ i, 0 < a i)
    (k r : ℕ) (l : u < s) : a (k+shift b r u) < row s b a k r := by
  have t := h.size
  let v := if u=0 then 1 else 0
  have w : v ∈ (range s).erase u := by
    simp only [mem_erase,mem_range]
    unfold v
    split <;> omega
  rw [row_sum,← sum_erase_add _ _ (mem_range.mpr l)]
  have p := pos (k+shift b r v)
  have e := single_le_sum (f := fun j => a (k+shift b r j)) (fun _ _ => Nat.zero_le _) w
  omega

theorem Shape.past (h : Shape s d b) (inc : StrictMono a) (pos : ∀ i, 0 < a i)
    (e : row s b a k r = a (i+1)) : k < i+1 ∧ Ready s b i k r := by
  have t (u : ℕ) (l : u < s) : k+shift b r u < i+1 :=
    inc.lt_iff_lt.mp ((h.above pos k r l).trans_eq e)
  have := t 0 h.pos
  exact ⟨by omega,fun u l => by have := t u l; omega⟩

theorem GreedyList.avoids (h : GreedyList s N b f a) (sh : Shape s d b)
    (g : Seed N f) (l : N < i) : ¬Hit (holes s b a) (a i) := by
  rintro ⟨m,e⟩
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  change row s b a (m/s) (m%s) = a (j+1) at e
  obtain ⟨u,t⟩ := sh.past (h.strict g) (h.positive g) e
  exact (h.least j (by omega)).1.2 _ u _ (Nat.mod_lt _ sh.pos) t e

theorem GreedyList.skipped (h : GreedyList s N b f a) (sh : Shape s d b)
    (g : Seed N f) (l : f N < x) (no : ¬Hit a x) : Hit (holes s b a) x := by
  have inc := h.strict g
  have e := h.agree N le_rfl
  obtain ⟨i,t,r⟩ := before inc ((inc.monotone (Nat.zero_le N)).trans_lt (by omega : a N < x))
  have v := inc.lt_iff_lt.mp (show a N < a (i+1) by omega)
  by_contra bad
  have clear : Clear s b a i x := by
    intro k _ u bnd _ eq
    exact bad ⟨s*k+u,(sh.at_row a k bnd.le).trans eq⟩
  have le := (h.least i (by omega)).2 x ⟨t,clear⟩
  exact no ⟨i+1,by omega⟩

theorem GreedyList.run (h : GreedyList s N b f a) (sh : Shape s d b)
    (g : Seed N f) : Run s d (f N) b a := by
  refine ⟨sh,h.strict g,?_⟩
  intro x l
  constructor
  · rintro ⟨i,rfl⟩
    rw [← h.agree N le_rfl] at l
    exact h.avoids sh g ((h.strict g).lt_iff_lt.mp l)
  intro bad
  by_contra no
  exact bad (h.skipped sh g l no)

theorem generated_run (sh : Shape s d b) (g : Seed N f) :
    Run s d (f N) b (sequence s N b f) := (generate s N b f).run sh g

end Greedy.Stair
