module

public import FollowUp.ScaleRigidity

/-!
# A lower bound on the number of distinct length-n factors

Factors start at the positive positions x+1. A finite type of factors is
used for the actual number of distinct words, without truncating the run.
The lower bound holds even for factors beginning in an arbitrary tail.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Factors

def word (P : ℕ → Prop) (n x : ℕ) : Set (Fin n) :=
  {i | P (x+1+i.val)}

abbrev Words (P : ℕ → Prop) (n : ℕ) := ↥(Set.range (word P n))

noncomputable def count (P : ℕ → Prop) (n : ℕ) : ℕ :=
  @Fintype.card (Words P n) (Fintype.ofFinite _)

theorem lower {P : ℕ → Prop} {n m t : ℕ}
    (dist : Function.Injective (fun i : Fin m => word P n (t+i.val))) :
    m ≤ count P n := by
  let : Fintype (Words P n) := Fintype.ofFinite _
  let f (i : Fin m) : Words P n := ⟨word P n (t+i.val),_,rfl⟩
  have inj : Function.Injective f := fun _ _ e => dist (congrArg Subtype.val e)
  have c := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at c
  exact c

end Greedy.Factors

namespace Greedy.TwoScales
open Factors

variable {p q x y s n k l : ℕ} {a : ℕ → ℤ}

def points (a : ℕ → ℤ) (x : ℕ) := Occurs a x

theorem translate_factors (ord : x ≤ y) (e : word (points a) n x = word (points a) n y) :
    Preserves a x (y-x) n := by
  intro z lo hi miss
  have v := Set.ext_iff.mp e ⟨z-(x+1),by omega⟩
  change Occurs a ↑(x+1+(z-(x+1))) ↔ Occurs a ↑(y+1+(z-(x+1))) at v
  rw [show x+1+(z-(x+1))=z by omega,show y+1+(z-(x+1))=z+(y-x) by omega] at v
  exact ⟨by omega,fun p => miss.2 (v.mpr p)⟩

theorem Pair.period_divisor (h : Pair p q a) (hp : ¬ p ∣ q) (hq : ¬ q ∣ p)
    (lenp : 18*scale p k ≤ n) (lenq : 18*scale q l ≤ n) (ord : x ≤ y)
    (e : word (points a) n x = word (points a) n y) :
    (scale p k).lcm (scale q l) ∣ y-x := by
  have same := translate_factors ord e
  exact Nat.lcm_dvd (h.rigid hq same lenp) (h.swap.rigid hp same lenq)

theorem Pair.distinct_factors (h : Pair p q a) (hp : ¬ p ∣ q) (hq : ¬ q ∣ p)
    (lenp : 18*scale p k ≤ n) (lenq : 18*scale q l ≤ n) (t : ℕ) :
    Function.Injective (fun i : Fin ((scale p k).lcm (scale q l)) =>
      word (points a) n (t+i.val)) := by
  let m := (scale p k).lcm (scale q l)
  have step (i j : Fin m) (lt : i.val < j.val)
      (e : word (points a) n (t+i.val) = word (points a) n (t+j.val)) : False := by
    have d := h.period_divisor hp hq lenp lenq (by omega) e
    have small : j.val < (scale p k).lcm (scale q l) := j.isLt
    have := Nat.le_of_dvd (by omega) d
    omega
  intro i j same
  rcases lt_trichotomy i.val j.val with lt|eq|lt
  · exact (step i j lt same).elim
  · exact Fin.ext eq
  exact (step j i lt same.symm).elim

theorem Pair.factor_bound (h : Pair p q a) (hp : ¬ p ∣ q) (hq : ¬ q ∣ p)
    (lenp : 18*scale p k ≤ n) (lenq : 18*scale q l ≤ n) :
    (scale p k).lcm (scale q l) ≤ count (fun x => Occurs a x) n :=
  Factors.lower (t := 0) (h.distinct_factors hp hq lenp lenq 0)

end Greedy.TwoScales
