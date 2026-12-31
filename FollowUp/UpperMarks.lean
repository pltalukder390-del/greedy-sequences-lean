module

public import FollowUp.UpperGaps

/-!
# Weighted counts in four rows and their unary thresholds
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

structure Test where
  common : ℕ
  triple : ℕ
  four : ℕ
  numerator : ℕ
  denominator : ℕ
  width : ℕ
deriving Repr

def central : Test := ⟨1,1,1,2,3,44⟩
def lower : Test := ⟨2,2,1,14,15,46⟩
def higher : Test := ⟨2,1,2,7,6,40⟩

noncomputable section
open scoped Classical

def mark (A : Finset ℕ) (x : ℕ) : ℕ := if Hole A x then 1 else 0

def holes (A : Finset ℕ) (x : ℕ) : ℕ := ∑ z ∈ range x, mark A z

theorem holes_mono (A : Finset ℕ) : Monotone (holes A) := by
  intro x y h
  exact sum_le_sum_of_subset (range_mono h)

def level (A : Finset ℕ) (c : Test) (t : ℕ) : ℕ :=
  c.common * holes A t + c.triple * holes A (3*t) + c.four * holes A (4*t) +
  c.common * holes A (12*t)

theorem level_mono (A : Finset ℕ) (c : Test) : Monotone (level A c) := by
  intro x y h
  unfold level
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (holes_mono A h))
    (Nat.mul_le_mul_left _ (holes_mono A (by omega))))
    (Nat.mul_le_mul_left _ (holes_mono A (by omega))))
    (Nat.mul_le_mul_left _ (holes_mono A (by omega)))

end

def row (i : ℕ) : ℕ :=
  if i%20 < 1 then 1 else if i%20 < 4 then 3 else if i%20 < 8 then 4 else 12

def slot (i : ℕ) : ℕ :=
  if i%20 < 1 then 0 else if i%20 < 4 then i%20-1 else if i%20 < 8 then i%20-4 else i%20-8

def price (c : Test) (i : ℕ) : ℕ :=
  if row i = 3 then c.triple else if row i = 4 then c.four else c.common

def offset (i : ℕ) : ℕ := row i * (16+i/20) + slot i

def site (u i : ℕ) : ℕ := 2 * row i * u + offset i

noncomputable section

def bill (A : Finset ℕ) (c : Test) (u n : ℕ) : ℕ :=
  ∑ i ∈ range n, price c i * mark A (site u i)

theorem bill_mono (A : Finset ℕ) (c : Test) (u : ℕ) : Monotone (bill A c u) := by
  intro x y h
  exact sum_le_sum_of_subset (range_mono h)

theorem bill_step {A : Finset ℕ} {i u : ℕ} (c : Test) (h : Hole A (site u i)) :
    bill A c u (i+1) = bill A c u i + price c i := by
  simp [bill,sum_range_succ,mark,h]

theorem bill_column (A : Finset ℕ) (c : Test) (u w : ℕ) :
    bill A c u (20*w) + level A c (2*u+16+(w+1)) =
    bill A c u (20*(w+1)) + level A c (2*u+16+w) := by
  let x := 2*u+16+w
  have unit : ∀ r s n a : ℕ, (∀ j < n,
        row (20*w+s+j) = r ∧ slot (20*w+s+j) = j ∧
        (20*w+s+j)/20 = w ∧ price c (20*w+s+j) = a) →
      bill A c u (20*w+s) + a * holes A (r*x+n) =
      bill A c u (20*w+s+n) + a * holes A (r*x) := by
    intro r s n a h
    unfold bill holes
    rw [sum_range_add _ (20*w+s) n,sum_range_add _ (r*x) n,Nat.mul_add,Finset.mul_sum (range n)]
    have eq : (∑ j ∈ range n, price c (20*w+s+j)*mark A (site u (20*w+s+j))) =
        ∑ j ∈ range n, a * mark A (r*x+j) := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨e,f,g,b⟩ := h j (mem_range.mp hj)
      rw [b,site,offset,e,g,f]
      congr 2
      unfold x
      ring
    rw [eq]
    omega
  have e1 := unit 1 0 1 c.common (by
    intro j b
    unfold price row slot
    split_ifs <;> omega)
  have e3 := unit 3 1 3 c.triple (by
    intro j b
    unfold price row slot
    split_ifs <;> omega)
  have e4 := unit 4 4 4 c.four (by
    intro j b
    unfold price row slot
    split_ifs <;> omega)
  have e12 := unit 12 8 12 c.common (by
    intro j b
    unfold price row slot
    split_ifs <;> omega)
  change bill A c u (20*w) + level A c (x+1) = bill A c u (20*(w+1)) + level A c x
  unfold level
  simp only [Nat.add_zero,Nat.one_mul,Nat.add_assoc,Nat.reduceAdd,Nat.mul_add,Nat.mul_one] at e1 e3 e4 e12 ⊢
  omega

theorem bill_eq (A : Finset ℕ) (c : Test) (u w : ℕ) :
    bill A c u (20*w) + level A c (2*u+16) = level A c (2*u+16+w) := by
  induction w with
  | zero => simp [bill]
  | succ w ih =>
    have e := bill_column A c u w
    omega

end

end Greedy.Upper
