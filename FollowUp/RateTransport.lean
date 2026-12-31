module

public import FollowUp.RateFlat

/-!
# A block inside one cell cannot give a new sum

The sum z of k sites between x and y lies between kx and ky.
This interval has the same indices as kx. A retained target and the
first source therefore recognize one another's chosen labels.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

variable {b : Box} {A B : Finset ℕ} {K L W N M u x y z g k : ℕ} {win : ℕ → Label}

theorem Flat.target {k : ℕ} (h : Flat b W K x y) (hk : k ∈ Icc 1 K)
    (l : k*x ≤ z) (r : z ≤ k*y) (d : ℕ) (hd : d ∈ b.F) :
    index W z d = index W (k*x) d := index_sandwich (h d hd k hk) l r

theorem Allocation.hit (a : Allocation b K L W M win) (h : Flat b W K x y)
    (hx : x ∈ arena K M) (tk : Ticket b L W M x g (win x))
    (kp : 1 ≤ k) (l : k*x ≤ z) (r : z ≤ k*y)
    (hz : z ∈ transplant b A K L W N M u win) :
    index W z (k*g) = index W x g ∧ translate W N M u (k*g) z ∈ A := by
  obtain ⟨az,d,td,hd,_⟩ := transplant_iff.mp hz
  have lm : k ≤ M/x := (Nat.le_div_iff_mul_le (mem_arena.mp hx).1.1).mpr
    (l.trans (mem_arena.mp az).1.2)
  have hk : k ∈ Icc 1 K := mem_Icc.mpr ⟨kp,lm.trans (height_range hx).2⟩
  have kg := a.smooth.up g tk.1 k kp (mem_Icc.mp hk).2
  have jt := h.target hk l r (k*g) kg
  rw [index_scale kp] at jt
  have fits := a.smooth.tickets a.pl (height_range hx).2 (a.smooth.inner tk.1)
    (mem_Icc.mpr ⟨kp,lm⟩) kg
  have first : win x ∈ menu b W z := mem_layer.mpr
    ⟨k*g,kg,tk.2.1.trans jt.symm,lt_of_lt_of_le tk.2.2 fits.1⟩
  have last : win z ∈ menu b W (k*x) := mem_layer.mpr
    ⟨d,hd,td.2.1.trans (h.target hk l r d hd),lt_of_lt_of_le td.2.2 (Nat.sub_le _ _)⟩
  have e := a.co.agree z az x hx
    (mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨kp,lm⟩,last⟩) (menu_joint b W z (height_range az).1 first)
  exact ⟨jt,a.identify hz kg (by rw [e,tk.2.1,jt])⟩

theorem total_between (h : ∀ t ∈ B, x ≤ t ∧ t ≤ y) :
    B.card*x ≤ total B ∧ total B ≤ B.card*y := by
  have l : (∑ _t ∈ B, x) ≤ ∑ t ∈ B, t := sum_le_sum (fun t ht => (h t ht).1)
  have r : (∑ t ∈ B, t) ≤ ∑ _t ∈ B, y := sum_le_sum (fun t ht => (h t ht).2)
  constructor
  · simpa [total] using l
  simpa [total] using r

theorem Allocation.excludes (a : Allocation b K L W M win) (free : ConsecutiveSumFree A)
    (hb : Block (transplant b A K L W N M u win) B) (hk : 2 ≤ B.card)
    (hx : x ∈ B) (hy : y ∈ B) (bd : ∀ t ∈ B, x ≤ t ∧ t ≤ y)
    (h : Flat b W K x y) : total B ∉ transplant b A K L W N M u win := by
  intro hz
  obtain ⟨ax,g,tk,hg,_⟩ := transplant_iff.mp (hb.sub hx)
  have ay := (transplant_iff.mp (hb.sub hy)).1
  have pk := (height_range ax).1.trans (height_range ax).2
  obtain ⟨l,r⟩ := total_between bd
  obtain ⟨jt,hit⟩ := a.hit h ax tk (by omega : 1 ≤ B.card) l r hz
  let j := index W x g
  let off := origin W N M u j
  have sh (t : ℕ) (lt : x ≤ t) (rt : t ≤ y) :
      translate W N M u g t + g*W*j = t + g*W*off :=
    translate_eq ((h.subcell lt rt).indices pk hg).symm
  have pos (t : ℕ) (lt : x ≤ t) (rt : t ≤ y) :
      t ∈ transplant b A K L W N M u win ↔ translate W N M u g t ∈ A :=
    a.cell (h.subcell lt rt) ax (between_arena ax ay lt rt) lt tk
  have sumhit : translate W N M u (B.card*g) (total B) + B.card*(g*W*j) =
      total B + B.card*(g*W*off) := by
    rw [show B.card*(g*W*j) = B.card*g*W*j by ring,
      show B.card*(g*W*off) = B.card*g*W*off by ring]
    exact translate_eq jt
  exact translated_exclusion free hb hk hx hy bd sh pos sumhit hit

end Greedy.Rates
