module

public import FollowUp.StairShift

/-!
# Extracting a consecutive block from the interior of a large gap
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d c i l G : ℕ} {a b : ℕ → ℕ}

theorem alignment (h : 0 < s) (l : ℕ) :
    ∃ k u, u < s ∧ s*k = l+u := by
  let k := (l+s-1)/s
  have m : s*k + (l+s-1)%s = l+s-1 := Nat.div_add_mod _ _
  have := Nat.mod_lt (l+s-1) h
  exact ⟨k,s*k-l,by omega⟩

theorem crop (h : 0 < s) (l : ℕ) (big : s+1 ≤ G) :
    ∃ k u r, s*k = l+u ∧ u+s*r ≤ G-2 ∧ G ≤ s*(r+2) := by
  obtain ⟨k,u,v,e⟩ := alignment h l
  let r := (G-2-u)/s
  have m : s*r+(G-2-u)%s = G-2-u := Nat.div_add_mod _ _
  have := Nat.mod_lt (G-2-u) h
  refine ⟨k,u,r,e,by omega,?_⟩
  rw [Nat.mul_add,Nat.mul_two]
  omega

theorem Run.extract (h : Run s d c b a) (late : c ≤ a i) (big : s+1 ≤ gap a i) :
    ∃ k r, Block a k r ∧ gap a i ≤ s*(r+2) ∧
      a i < holes s b a (s*k) ∧ holes s b a (s*k) < a (i+1) := by
  have hs := h.size
  obtain ⟨l,e,v⟩ := h.partition.between late (by omega)
  obtain ⟨k,u,r,eq,t,g⟩ := crop h.toShape.pos l big
  have w := v.part t
  rw [← eq] at w
  have start := v u (by omega)
  rw [← eq] at start
  have right := gap_add h.inc i
  exact ⟨k,r,h.contract w,g,by omega⟩

def charge (s d c : ℕ) := s*(c+1)+c+2+s*s*d

theorem parent_rank {k m v : ℕ} (offset : v ≤ d)
    (low : k+m ≤ l+c+1) (high : s*l ≤ i+1+s*k+c+1) :
    s*s*(m/s+v) ≤ i+charge s d c := by
  have q : s*(m/s) ≤ m := by have := Nat.div_add_mod m s; omega
  have b := Nat.mul_le_mul_left s low
  have u := Nat.mul_le_mul_left s q
  have h := Nat.mul_le_mul_left (s*s) offset
  unfold charge
  linarith only [b,u,h,high]

theorem Run.back_rank (h : Run s d c b a) {k m : ℕ}
    (last : holes s b a (s*k) < a (i+1)) (before : holes s b a m < a k) :
    s*s*(m/s+b (m%s)) ≤ i+charge s d c := by
  apply parent_rank (h.bound _ (Nat.mod_lt _ h.toShape.pos))
    (h.partition.low le_rfl before.le)
  exact (h.head_bounds k).1.trans (h.partition.high last.le le_rfl)

end Greedy.Stair
