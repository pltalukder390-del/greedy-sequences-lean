module

public import Conjectures.Index.State

/-!
# Finite check for the representation of a missing position

For z = 2x+15+r, r in {0,1}, try the six possible initial positions
x+y, 0 <= y <= 5. Three steps of size at most three stay within x+14.
We check this rule on a complete set of factors, including the fact that
every interval of length three contains a selected position.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Index

def anywhere (v : ℕ → Bool) : Bool := v 0 || v 1 || v 2

def advance (v : ℕ → Bool) (u : ℕ) : ℕ :=
  if v (u+1) then u+1 else if v (u+2) then u+2 else u+3

def walk (v : ℕ → Bool) (y : ℕ) : ℕ → ℕ
  | 0 => y
  | i+1 => advance v (walk v y i)

def imageAt (v : ℕ → Bool) (y : ℕ) : ℕ :=
  let a := advance v y
  let b := advance v a
  y + 2*(b-a) + advance v b

def hit (v : ℕ → Bool) (z : ℕ) : Bool :=
  (List.range 6).any fun y => v y && (imageAt v y == z)

def valid (w : Triple) (d : ℕ) : Bool :=
  let v := fun j => lit (view w (d+j))
  anywhere v &&
  ((!lit (go (view w (d+7)) 1)) == hit v 15) &&
  ((!lit (go (view w (d+8)) 0)) == hit v 16)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
theorem checked : ∀ w ∈ words, ∀ d : Fin 8, valid w d.val = true := by
  have ht : words.all (fun w => (List.range 8).all (valid w)) = true := by
    decide +kernel
  intro w hw d
  exact List.all_eq_true.mp (List.all_eq_true.mp ht w hw) d.val (List.mem_range.mpr d.isLt)

theorem walk_bounds (v : ℕ → Bool) (y i : ℕ) :
    y+i ≤ walk v y i ∧ walk v y i ≤ y+3*i := by
  induction i with
  | zero => simp [walk]
  | succ i ih =>
    rw [walk]
    unfold advance
    split_ifs <;> omega

theorem image_walk (v : ℕ → Bool) (y : ℕ) :
    imageAt v y = y + 2*(walk v y 2 - walk v y 1) + walk v y 3 := rfl

theorem hit_iff (v : ℕ → Bool) (z : ℕ) :
    hit v z = true ↔ ∃ y < 6, v y = true ∧ imageAt v y = z := by
  simp [hit,List.any_eq_true]

theorem hit_eq {v w : ℕ → Bool} (agree : ∀ j ≤ 14, v j = w j) (z : ℕ) :
    hit v z = hit w z := by
  have hw (y i : ℕ) (hy : y < 6) (hi : i ≤ 3) : walk v y i = walk w y i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have := walk_bounds w y i
      rw [walk,walk,ih (by omega)]
      unfold advance
      rw [agree _ (by omega),agree _ (by omega)]
  apply Bool.eq_iff_iff.mpr
  rw [hit_iff,hit_iff]
  apply exists_congr
  intro y
  by_cases hy : y < 6
  · rw [agree y (by omega),image_walk,image_walk,hw y 2 hy (by decide),
      hw y 1 hy (by decide),hw y 3 hy (by decide)]
  · simp [hy]

def bit (n : ℕ) : Bool := lit (Q n)

theorem rule (x : ℕ) :
    (bit x ∨ bit (x+1) ∨ bit (x+2)) ∧
    ∀ r : ℕ, r < 2 → (!bit (2*x+15+r)) = hit (fun j => bit (x+j)) (15+r) := by
  let d : Fin 8 := ⟨x%8,by omega⟩
  let w := atPos (x/8)
  have h (j : ℕ) (hj : j ≤ 14) : view w (d.val+j) = Q (x+j) := by
    unfold w
    rw [view_eq _ _ (by have := d.isLt; omega)]
    congr 1
    dsimp [d]; omega
  have hb (j : ℕ) (hj : j ≤ 14) : lit (view w (d.val+j)) = bit (x+j) :=
    congrArg lit (h j hj)
  have he := checked w (cover _) d
  simp only [valid,Bool.and_eq_true,beq_iff_eq,anywhere,Bool.or_eq_true] at he
  obtain ⟨⟨triple,left⟩,right⟩ := he
  constructor
  · rw [hb 0 (by decide),hb 1 (by decide),hb 2 (by decide)] at triple
    exact or_assoc.mp triple
  intro r hr
  rw [h 7 (by decide),← digit _ 1 (by decide),hit_eq hb] at left
  rw [h 8 (by decide),← digit _ 0 (by decide),hit_eq hb] at right
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · rw [show 2*x+15+0=2*(x+7)+1 by omega]
    exact left
  · rw [show 2*x+15+1=2*(x+8)+0 by omega]
    exact right

end Greedy.Index
