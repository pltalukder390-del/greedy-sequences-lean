module

public import FollowUp.Spacing
public import Mathlib.Data.Nat.ModEq

/-!
# An obstruction to short periods for coprime coefficient sums

If a tail shifts by P in value after H selected terms, each output
progression shifts by sP or tP after H terms. For each hole x in the
tail consider the entire progression x+nP. One of the two rules must
hit all the residue classes of n for its own modulus.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Periods
open Several Finset

def Shift (a : ℕ → ℤ) (u H P : ℕ) :=
  ∀ j ≥ u, a (j+H) = a j + P

def slot (x : ℤ) (P s : ℕ) (y : ℤ) : ℕ :=
  (((y-x)/(P:ℤ))%(s:ℤ)).toNat

variable {a : ℕ → ℤ} {F G : Form} {u H P s t i j n : ℕ} {x : ℤ}

theorem slot_at (pp : 0 < P) (x : ℤ) (n s : ℕ) :
    slot x P s (x+(n:ℤ)*P) = n%s := by
  rw [slot,add_sub_cancel_left,Int.mul_ediv_cancel _ (by omega),← Int.natCast_emod]
  exact Int.toNat_natCast _

theorem Shift.output (period : Shift a u H P) (slope : F.slope=s) (lo : u ≤ j) :
    F.value a (j+H) = F.value a j + s*(P:ℤ) := by
  rw [← slope]
  apply Form.translate_value
  intro k _
  rw [show j+H+k=j+k+H by omega,period _ (by omega)]

theorem Shift.step (period : Shift a u H P) (pp : 0 < P) (slope : F.slope=s)
    (x : ℤ) (lo : u ≤ j) :
    slot x P s (F.value a (j+H)) = slot x P s (F.value a j) := by
  rw [period.output slope lo,slot,slot,add_sub_right_comm,Int.add_mul_ediv_right _ _ (by omega)]
  simp

theorem Shift.occupied (period : Shift a u H P) (ph : 0 < H) (pp : 0 < P)
    (slope : F.slope=s) (x : ℤ) (lo : u ≤ j) :
    slot x P s (F.value a j) ∈ (range H).image
      (fun k => slot x P s (F.value a (u+k))) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases lt : j < u+H
    · exact mem_image.mpr ⟨j-u,mem_range.mpr (by omega),by rw [Nat.add_sub_of_le lo]⟩
    have e := period.step pp slope x (show u ≤ j-H by omega)
    rw [Nat.sub_add_cancel (by omega : H ≤ j)] at e
    rw [e]
    exact ih _ (by omega) (by omega)

theorem Shift.absent (period : Shift a u H P) (ph : 0 < H) (pp : 0 < P)
    (slope : F.slope=s) (x : ℤ) (few : H < s) :
    ∃ r < s, ∀ j ≥ u, slot x P s (F.value a j) ≠ r := by
  let used := (range H).image (fun k => slot x P s (F.value a (u+k)))
  have card : used.card ≤ H := card_image_le.trans (card_range _).le
  have no : ¬ range s ⊆ used := fun sub => by
    have := (card_le_card sub).trans card
    rw [card_range] at this
    omega
  obtain ⟨r,hr,miss⟩ := not_subset.mp no
  refine ⟨r,mem_range.mp hr,fun k hk e => miss ?_⟩
  rw [← e]
  exact period.occupied ph pp slope x hk

theorem Shift.omitted (period : Shift a u H P) (h : Run F G a)
    (high : a (u+H) < x) (miss : ¬ Occurs a x) (n : ℕ) :
    ¬ Occurs a (x+(n:ℤ)*P) := by
  induction n with
  | zero => simpa using miss
  | succ n ih =>
    push_cast
    rw [add_mul,one_mul,← add_assoc]
    rintro ⟨i,eq⟩
    have pos : 0 ≤ (n:ℤ)*P := by positivity
    have late : u+H < i := h.inc.lt_iff_lt.mp (by omega)
    apply ih
    refine ⟨i-H,?_⟩
    have e := period (i-H) (by omega)
    rw [Nat.sub_add_cancel (by omega : H ≤ i)] at e
    omega

end Greedy.Periods
