module

public import FollowUp.ThirdsCoverage
public import FollowUp.ThirdsChanged

/-!
# Residues of a tail with period three

A pair of consecutive holes would leave at most one class available in
the tail. Every sufficiently late output of the second rule would then
be at distance at least six from the next. Two successive pairs of
holes need two such outputs within distance four.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open Several Finset

def Repeats (a : ℕ → ℤ) (b : ℤ) :=
  ∀ x : ℤ, b ≤ x → (Occurs a x ↔ Occurs a (x+3))

def PeriodThree (a : ℕ → ℤ) := ∃ b : ℤ, Repeats a b

def Tail (a : ℕ → ℤ) (b r : ℤ) :=
  ∀ x : ℤ, b ≤ x → (Occurs a x ↔ ¬ 3 ∣ x-r)

variable {a : ℕ → ℤ} {F G : Form} {x y b r : ℤ} {i j : ℕ}

theorem Repeats.congr (t : Repeats a b) (hx : b ≤ x) (hy : b ≤ y)
    (same : 3 ∣ x-y) : Occurs a x ↔ Occurs a y := by
  have step (z : ℤ) (hz : b ≤ z) (k : ℕ) : Occurs a z ↔ Occurs a (z+3*(k:ℤ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih,show z+3*(↑(k+1:ℕ):ℤ)=z+3*(k:ℤ)+3 by omega]
      exact t _ (by omega)
  rcases le_total x y with h|h
  · have u := step x hx ((y-x)/3).toNat
    rwa [show x+3*↑((y-x)/3).toNat=y by omega] at u
  have u := step y hy ((x-y)/3).toNat
  rw [show y+3*↑((x-y)/3).toNat=x by omega] at u
  exact u.symm

theorem sparse_outputs (g : Rule G) (rise : ∀ k ≥ i, a k+2 ≤ a (k+1)) (lt : i < j) :
    G.value a i + G.slope*2 ≤ G.value a j := by
  have more (k : ℕ) (hk : i ≤ k) (l : ℕ) (hl : k < l) : a k+2 ≤ a l := by
    induction l, hl using Nat.le_induction with
    | base => exact rise k hk
    | succ n hn ih => have := rise n (by omega); omega
  have s := sum_le_sum (s := range G.d) fun u hu =>
    mul_le_mul_of_nonneg_left (more (i+u) (by omega) (j+u) (by omega))
      (g.nonnegative u (mem_range.mp hu))
  have last := mul_le_mul_of_nonneg_left (more (i+G.d) (by omega) (j+G.d) (by omega))
    g.last.le
  simp only [mul_add,sum_add_distrib,← sum_mul] at s last
  unfold Form.value Form.trial Form.slope
  linarith

theorem no_adjacent (h : Run F G a) (f : Rule F) (g : Rule G) (big : 3 ≤ G.slope)
    (t : Repeats a b) (hx : b ≤ x) (u : ¬ Occurs a x) (v : ¬ Occurs a (x+1)) :
    False := by
  have one (z : ℤ) (hz : b ≤ z) (p : Occurs a z) : 3 ∣ z-(x+2) := by
    have e : ¬ 3 ∣ z-x := fun e => u ((t.congr hz hx e).mp p)
    have l : ¬ 3 ∣ z-(x+1) := fun l => v ((t.congr hz (by omega) l).mp p)
    omega
  have rise (k : ℕ) (hk : b.toNat ≤ k) : a k+2 ≤ a (k+1) := by
    have := h.growth k
    have := h.inc (show k < k+1 by omega)
    have := one (a k) (by omega) ⟨k,rfl⟩
    have := one (a (k+1)) (by omega) ⟨_,rfl⟩
    omega
  have pair (z : ℤ) (hz : b ≤ z) (pz : 0 < z) (m : 3 ∣ z-x) :
      ∃ i, z ≤ G.value a i ∧ G.value a i ≤ z+1 := by
    have a0 : ¬ Occurs a z := fun p => u ((t.congr hz hx m).mp p)
    have a1 : ¬ Occurs a (z+1) := fun p => v
      ((t.congr (by omega : b ≤ z+1) (by omega) (by omega)).mp p)
    rcases h.two_colors f g pz a0 a1 with ⟨_,i,e⟩|⟨⟨i,e⟩,_⟩ <;> exact ⟨i,by omega,by omega⟩
  let z := x+3*(1+|G.value a b.toNat|+|x|)
  have := le_abs_self (G.value a b.toNat)
  have := abs_nonneg (G.value a b.toNat)
  have := neg_le_abs x
  have := abs_nonneg x
  have zbig : G.value a b.toNat < z := by unfold z; omega
  have pos : 0 < z := by unfold z; omega
  have fromb : b ≤ z := by unfold z; omega
  have mod : 3 ∣ z-x := by unfold z; omega
  obtain ⟨i,lo,hi⟩ := pair z fromb pos mod
  obtain ⟨j,lo',hi'⟩ := pair (z+3) (by omega) (by omega) (by omega)
  have late := (g.ordered h.inc).lt_iff_lt.mp (zbig.trans_le lo)
  have lt : i < j := (g.ordered h.inc).lt_iff_lt.mp (by omega)
  have := sparse_outputs g (fun k hk => rise k (by omega)) lt
  omega

theorem two_classes (h : Run F G a) (f : Rule F) (g : Rule G) (big : 3 ≤ G.slope)
    (t : Repeats a b) : ∃ r : ℤ, Tail a b r := by
  let r := F.value a b.toNat
  have hr : b ≤ r := by
    have up : a (b.toNat+F.d) < r :=
      f.forward.above a h.pos b.toNat _ (h.pos _)
    have := h.growth (b.toNat+F.d)
    omega
  have miss : ¬ Occurs a r := h.omit f.forward ⟨_,rfl⟩
  have n1 : Occurs a (r+1) := Classical.byContradiction (no_adjacent h f g big t hr miss)
  have n3 : ¬ Occurs a (r+3) := fun p => miss ((t r hr).mpr p)
  have n2 : Occurs a (r+2) := by
    by_contra bad
    exact no_adjacent h f g big t (by omega) bad (by rwa [show r+2+1=r+3 by omega])
  use r
  intro x hx
  refine ⟨fun p e => miss ((t.congr hx hr e).mp p),?_⟩
  intro nd
  rcases (show 3 ∣ x-(r+1) ∨ 3 ∣ x-(r+2) by omega) with a1|a2
  · exact (t.congr hx (by omega) a1).mpr n1
  exact (t.congr hx (by omega) a2).mpr n2

end Greedy.Thirds
