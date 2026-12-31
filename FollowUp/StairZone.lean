module

public import FollowUp.StairPeaks

/-!
# Local bounds that only require gaps ending in the tested prefix
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def Zone (a : ℕ → ℕ) (B X : ℕ) := ∀ i, a (i+1) ≤ X → gap a i ≤ B

def Close (R p x : ℕ) : Prop := p ≤ x+R ∧ x ≤ p+R

def radius (d c B : ℕ) := 2*((d+1)*B)+c+1

def shift (b : ℕ → ℕ) (r u : ℕ) := b u + if u < r then 1 else 0

variable {a b : ℕ → ℕ} {s d c r u k t p x B X R L : ℕ}

theorem Zone.distance (g : Zone a B X) (inc : StrictMono a) (l : a (k+t) ≤ X) :
    a (k+t) ≤ a k+t*B := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc] at l ⊢
    have up := inc (show k+t < k+t+1 by omega)
    have e := ih (by omega)
    have u := g (k+t) l
    have w := gap_add inc (k+t)
    rw [Nat.succ_mul]
    omega

theorem row_sum (s : ℕ) (b a : ℕ → ℕ) (k r : ℕ) :
    row s b a k r = ∑ u ∈ range s, a (k+shift b r u) := by
  simp only [row,shift,Nat.add_assoc]

theorem row_part (a b : ℕ → ℕ) (k r : ℕ) (l : u < s) :
    a (k+shift b r u) ≤ row s b a k r := by
  rw [row_sum]
  exact single_le_sum (f := fun v => a (k+shift b r v)) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr l)

theorem Shape.close_row (h : Shape s d b) (inc : StrictMono a)
    (g : Zone a B X) (e : row s b a k r ≤ X) (l : u < s) :
    a (k+shift b r u) ≤ a k+(d+1)*B := by
  have bnd : shift b r u ≤ d+1 := by
    have := h.bound u l
    unfold shift
    split <;> omega
  exact (g.distance inc ((row_part _ _ _ _ l).trans e)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right B bnd) _)

theorem Shape.between (h : Shape s d b) (inc : StrictMono a)
    (g : Zone a B X) (e : row s b a k r ≤ X) :
    s*a k ≤ row s b a k r ∧ row s b a k r ≤ s*(a k+(d+1)*B) := by
  rw [row_sum]
  have l : ∑ _ ∈ range s, a k ≤ ∑ u ∈ range s, a (k+shift b r u) :=
    sum_le_sum fun _ _ => inc.monotone (by omega)
  have u : ∑ u ∈ range s, a (k+shift b r u) ≤ ∑ _ ∈ range s, (a k+(d+1)*B) :=
    sum_le_sum fun _ m => h.close_row inc g e (mem_range.mp m)
  simpa using And.intro l u

theorem has_room (sz : 2 ≤ s) (l : 2*L ≤ R) : R+s*L ≤ s*R := by
  have := Nat.mul_le_mul_right (R-L) sz
  rw [Nat.mul_sub s R L] at this
  have m := Nat.mul_le_mul_left s (show L ≤ R by omega)
  omega

theorem fit (sz : 2 ≤ s) (l : 2*L ≤ R) (u : t < s) (cl : Close R (s*p+t) x)
    (lo : s*k ≤ x) (hi : x ≤ s*(k+L)) : p ≤ k+R ∧ k+L ≤ p+R := by
  have h := has_room sz l
  unfold Close at cl
  rw [Nat.mul_add] at hi
  constructor
  · by_contra! bad
    have := Nat.mul_le_mul_left s (show k+R+1 ≤ p by omega)
    simp only [Nat.mul_add,Nat.mul_one] at this
    omega
  by_contra! bad
  have := Nat.mul_le_mul_left s (show p+R+1 ≤ k+L by omega)
  simp only [Nat.mul_add,Nat.mul_one] at this
  omega

end Greedy.Stair
