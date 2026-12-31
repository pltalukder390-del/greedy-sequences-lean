module

public import Conjectures.Traps.Tails
public import Conjectures.Greedy.Automatic
public import Mathlib.Data.Nat.ModEq

/-!
# Recognizing an ultimately periodic predicate

Remember the residue and the value capped at the start of the periodic
tail. These data are stable under appending a single digit.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Trap.Eventual

theorem automatic {P : ℕ → Prop} (h : Eventual P) {b : ℕ} (hb : 1 < b) :
    Automatic b P := by
  obtain ⟨t,p,pos,per⟩ := h
  have iter (x : ℕ) (hx : t ≤ x) (k : ℕ) : P x ↔ P (x+p*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact ih.trans (per _ (by omega))
  have tail {x y : ℕ} (hx : t ≤ x) (xy : x ≤ y) (e : x ≡ y [MOD p]) : P x ↔ P y := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' xy).mp e
    exact (iter x hx k).trans (by rw [show x+p*k = y by omega])
  let key (x : ℕ) : Fin (t+1) × Fin p :=
    (⟨min x t,by omega⟩,⟨x%p,Nat.mod_lt _ pos⟩)
  apply automatic_of_key hb key
  · intro x y e
    have eq : min x t = min y t := congrArg (fun z => z.1.val) e
    have co : x ≡ y [MOD p] := show x%p=y%p from congrArg (fun z => z.2.val) e
    rcases lt_trichotomy x y with lt|rfl|lt
    · exact tail (by omega) lt.le co
    · rfl
    exact (tail (by omega) lt.le co.symm).symm
  intro x y e i
  have eq : min x t = min y t := congrArg (fun z => z.1.val) e
  have co : x ≡ y [MOD p] := show x%p=y%p from congrArg (fun z => z.2.val) e
  refine Prod.ext (Fin.ext ?_) (Fin.ext ((co.mul_left b).add_right i.val))
  change min (b*x+i.val) t = min (b*y+i.val) t
  have := Nat.le_mul_of_pos_left x (show 0 < b by omega)
  have := Nat.le_mul_of_pos_left y (show 0 < b by omega)
  by_cases h : x = y
  · rw [h]
  omega

end Greedy.Trap.Eventual
