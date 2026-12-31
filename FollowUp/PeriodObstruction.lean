module

public import FollowUp.PeriodSlots
public import FollowUp.ThirdsTail

/-!
# A coprime pair needs sufficiently many selected terms per period

In particular no pair of coefficient sums three and four can have an
eventual period of three. The two forms can have arbitrary lengths.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Periods
open Several

variable {a : ℕ → ℤ} {F G : Form} {u H P s t n : ℕ} {x : ℤ}

theorem source_slot (h : Run F G a) (f : Rule F) (pp : 0 < P)
    (late : F.value a u < x) (hit : Output F a (x+(n:ℤ)*P)) (s : ℕ) :
    ∃ j ≥ u, slot x P s (F.value a j) = n%s := by
  obtain ⟨j,e⟩ := hit
  have pos : 0 ≤ (n:ℤ)*P := by positivity
  have lt : u < j := (f.ordered h.inc).lt_iff_lt.mp (by omega)
  exact ⟨j,lt.le,by rw [e,slot_at pp]⟩

theorem Shift.coprime_bound (period : Shift a u H P) (ph : 0 < H) (pp : 0 < P)
    (h : Run F G a) (f : Rule F) (g : Rule G)
    (fs : F.slope=s) (gt : G.slope=t) (co : s.Coprime t) : min s t ≤ H := by
  by_contra! small
  let b := max (a (u+H)) (max (F.value a u) (G.value a u))
  let x := F.value a b.toNat
  have high : b < x := by
    have p : a (b.toNat+F.d) < x := f.forward.above a h.pos b.toNat _ (h.pos _)
    have := h.growth (b.toNat+F.d)
    omega
  have above : a (u+H) < x := (le_max_left ..).trans_lt high
  have lf : F.value a u < x := ((le_max_left ..).trans (le_max_right ..)).trans_lt high
  have lg : G.value a u < x := ((le_max_right ..).trans (le_max_right ..)).trans_lt high
  have miss : ¬ Occurs a x := h.omit f.forward ⟨_,rfl⟩
  obtain ⟨r,hr,rf⟩ := period.absent ph pp fs x (by omega)
  obtain ⟨w,hw,wg⟩ := period.absent ph pp gt x (by omega)
  obtain ⟨n,nr,nw⟩ := Nat.chineseRemainder co r w
  change n%s=r%s at nr
  change n%t=w%t at nw
  rw [Nat.mod_eq_of_lt hr] at nr
  rw [Nat.mod_eq_of_lt hw] at nw
  have pos := (h.pos _).trans above
  have non : 0 ≤ (n:ℤ)*P := by positivity
  rcases h.cover f g (by omega) (period.omitted h above miss n) with j|j
  · obtain ⟨i,hi,e⟩ := source_slot h f pp lf j s
    exact rf i hi (e.trans nr)
  obtain ⟨i,hi,e⟩ := source_slot h.swap g pp lg j t
  exact wg i hi (e.trans nw)

end Greedy.Periods

namespace Greedy.Thirds
open Several Periods

variable {a : ℕ → ℤ} {F G : Form} {s t : ℕ}

theorem coprime_exclusion (h : Run F G a) (f : Rule F) (g : Rule G)
    (fs : F.slope=s) (gt : G.slope=t) (bs : 3 ≤ s) (bt : 3 ≤ t) (co : s.Coprime t) :
    ¬ PeriodThree a := by
  rintro ⟨b,p⟩
  obtain ⟨r,v⟩ := two_classes h f g (by omega) p
  have shift : Shift a b.toNat 2 3 := by
    intro i hi
    exact v.skip h (by have := h.growth i; omega)
  have := shift.coprime_bound (by decide) (by decide) h f g fs gt co
  omega

theorem sums34 (h : Run F G a) (f : Rule F) (g : Rule G)
    (fs : F.slope=3) (gt : G.slope=4) : ¬ PeriodThree a :=
  coprime_exclusion (s := 3) (t := 4) h f g fs gt (by decide) (by decide) (by decide)

end Greedy.Thirds
