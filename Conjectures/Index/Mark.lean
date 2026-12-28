module

public import Conjectures.Index.Rank
public import Conjectures.Index.Boundary

/-!
# A parity defect followed by a long defect-free interval

For k odd write B = 2^k. At index b = 44B - 5 - total(k,60)/4
the term and its third successor have different parity. From b+1
to just before the nominal endpoint 44B the difference is exactly four.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Index

variable {x u : ℕ} {a : ℕ → ℤ}

theorem Tile.count4 (t : Tile x u) (n : ℕ) (hx : x < n) (hu : n+4 ≤ u) :
    rank (n+4) = rank n + 3 := by
  have b0 := t.bits.2 n hx (by omega)
  have b1 := t.bits.2 (n+1) (by omega) (by omega)
  have b2 := t.bits.2 (n+2) (by omega) (by omega)
  have b3 := t.bits.2 (n+3) (by omega) (by omega)
  rw [rank_step (n+3),rank_step (n+2),rank_step (n+1),rank_step n]
  simp only [b0,b1,b2,b3]
  split_ifs <;> omega

theorem Tile.front (t : Tile x u) (i : ℕ) (hi : i ≤ 4) :
    rank (x+i) = rank x + i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have yes : bit (x+i) = true := by
      by_cases e : i=0
      · rw [e,add_zero]; exact t.bits.1
      have := t.room
      have := t.mult
      exact (t.bits.2 _ (by omega) (by omega)).mpr (by omega)
    rw [← Nat.add_assoc,rank_step,ite_eq_left yes,ih (by omega),Nat.add_assoc]

theorem Tile.rank_end (t : Tile x u) (hu : u%4 = 0) :
    4 * rank u = 4 * rank x + 4 + 3*(u-x) := by
  have aux (j : ℕ) (hj : x+4*(j+1) ≤ u) :
      rank (x+4*(j+1)) = rank x+1+3*(j+1) := by
    induction j with
    | zero => exact (t.front 4 (by decide)).trans (by omega)
    | succ j ih =>
      rw [show x+4*(j+1+1)=x+4*(j+1)+4 by omega,t.count4 _ (by omega) (by omega),
        ih (by omega)]
      omega
  have := t.mult
  have := t.room
  obtain ⟨j,he⟩ : ∃ j : ℕ, x+4*(j+1)=u := ⟨(u-x)/4-1,by omega⟩
  have hz := aux j he.le
  rw [he] at hz
  omega

theorem Tile.defect (t : Tile x u) (h : form.Run a) :
    a (rank x+3) = a (rank x)+3 := by
  have := t.mult
  have := t.room
  have yes := (t.bits.2 (x+3) (by omega) (by omega)).mpr (by omega)
  rw [← t.front 3 (by decide),at_rank h yes,at_rank h t.bits.1]
  omega

theorem Tile.stable (t : Tile x u) (h : form.Run a) (hu : u%4 = 0)
    (i : ℕ) (lo : rank x < i) (hi : i+3 < rank u) :
    a (i+3) = a i+4 := by
  have start := at_rank h t.bits.1
  have later := h.inc lo
  have endpt := (rank_lt h _ _).mp hi
  have := h.inc (show i < i+1 by omega)
  have := h.inc (show i+1 < i+2 by omega)
  have := h.inc (show i+2 < i+3 by omega)
  let n := (a i).toNat
  have eq : a i = n := by unfold n; omega
  have hx : x < n := by omega
  have hu' : n+4 ≤ u := by omega
  have good := (correct h n).mpr ⟨i,eq⟩
  have ne := (t.bits.2 n hx (by omega)).mp good
  have next := (t.bits.2 (n+4) (by omega) (by omega)).mpr (by omega)
  have id := t.count4 n hx hu'
  rw [rank_eq h eq] at id
  rw [← id,at_rank h next]
  omega

/-- A constant lower cutoff used only for a uniform comparison. -/
theorem short_loss {k : ℕ} (hk : 2297 ≤ k) :
    total k 60 ≤ (2:ℤ)^k := by
  obtain ⟨j,hj,rfl⟩ : ∃ j : ℕ, 38*60 ≤ j ∧ k = 17+j := ⟨k-17,by omega,by omega⟩
  have small := small_total hj 60
  norm_num at small
  have := (total_growth (17+j) (by omega) 60).1
  omega

structure Mark (a : ℕ → ℤ) (k b : ℕ) : Prop where
  location : 4*(b:ℤ) + total k 60 + 20 = 176*(2:ℤ)^k
  special : a (b+3) = a b+3
  stable : ∀ i, b < i → i+3 < 44*2^k → a (i+3) = a i+4

theorem marked (h : form.Run a) {k : ℕ} (hk : 2297 ≤ k) (odd : k%2=1) :
    ∃ b, Mark a k b := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, 5+2*j=k := ⟨(k-5)/2,by omega⟩
  have tiles' := tiles j
  rw [hj] at tiles'
  obtain ⟨x,hx,t⟩ := tiles'
  have hu : (60*2^k)%4=0 := by omega
  have count := t.rank_end hu
  have span := t.room
  have relation : total k 60 = 3*(↑(60*2^k:ℕ):ℤ) - 4*rank (60*2^k) := by
    rw [← aligned,total_eq,mul_comm (2^k:ℕ)]
  have low := short_loss hk
  have cast : (2:ℤ)^k = ↑(2^k:ℕ) := by simp
  rw [cast] at low
  have last : 44*2^k ≤ rank (60*2^k) := by omega
  refine ⟨rank x,?_,t.defect h,fun i h1 h2 => t.stable h hu i h1 (h2.trans_le last)⟩
  rw [cast]
  omega

end Greedy.Index
