module

public import FollowUp.DefectDelete

/-!
# Long gaps forced by the first two terms
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

variable {n : ℕ} {L : List Form} {a : ℕ → ℤ} {x y : ℤ}

theorem find_cross (inc : StrictMono a) (l : a 0 < x) :
    ∃ i, a i < x ∧ x ≤ a (i+1) := by
  have cr (k : ℕ) (h : x ≤ a k) : ∃ i, a i < x ∧ x ≤ a (i+1) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases lt_or_ge (a k) x with g|g
      · exact ⟨k,g,h⟩
      exact ih g
  have big (k : ℕ) : a 0+k ≤ a k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := inc (show k<k+1 by omega)
      omega
  exact cr (x-a 0).toNat (by have := big (x-a 0).toNat; omega)

theorem across (p : ∀ F ∈ L, Positive F) (r : Generates {F | F ∈ L} a)
    (u : Covered L a x y) (l : a 0 < x) :
    ∃ i, a i < x ∧ y ≤ a (i+1) := by
  obtain ⟨i,b,t⟩ := find_cross r.inc l
  refine ⟨i,b,?_⟩
  by_contra! bad
  obtain ⟨F,f,k,e⟩ := u _ t bad
  exact r.omit f (Coincidence.positive_forward (p F f)).wide k ⟨i+1,e.symm⟩

theorem start_two (p : ∀ F ∈ L, Positive F) (r : Generates {F | F ∈ L} a) :
    a 1 = 2 := by
  have h := r.inc (show 0<1 by decide)
  have s := r.first
  have u : Clear L a (0+1) 2 := by
    intro F f j _ b
    have := (Coincidence.positive_forward (p F f)).wide
    omega
  have := r.least 0 2 (by omega) (u.allowed p r.inc r.pos (by omega))
  change a 1 ≤ 2 at this
  omega

theorem family_pos (n : ℕ) : ∀ F ∈ family n, Positive F :=
  fun F f => (family_common n F f).1

theorem unit_block (n : ℕ) {i : ℕ} (one : a (i+1) = a i + 1) :
    Covered (family n) a (period n*a (i+1)-((n:ℤ)+1)) (period n*a (i+1)) := by
  intro z lo hi
  let j := (period n*a (i+1)-z-1).toNat
  have h : j < n+1 := by unfold j; omega
  refine ⟨extra n j,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (extra_mem h))),i,?_⟩
  rw [extra,two_value]
  have e : (j:ℤ) = period n*a (i+1)-z-1 := by unfold j; omega
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega : j ≤ 3*n+4)]
  push_cast
  rw [show a i = a (i+1)-1 by omega]
  unfold period at e
  linarith only [e]

theorem order_lower (r : Generates {F | F ∈ family n} a) :
    ∃ i, (n:ℤ)+2 ≤ a (i+1)-a i := by
  have s := r.first
  have u := start_two (family_pos n) r
  have v := unit_block n (i := 0) (a := a) (by rw [show 0+1=1 by rfl,u,s]; decide)
  obtain ⟨i,l,h⟩ := across (family_pos n) r v (by unfold period; rw [u]; omega)
  exact ⟨i,by omega⟩

end Greedy.Defect
