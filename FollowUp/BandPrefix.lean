module

public import FollowUp.BandVector
public import FollowUp.BandRows

/-!
# Prefix cardinalities of periodic masks

The input word at bit i determines the increase in the cardinality
of the filtered range when its right endpoint moves from i to i+1.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

def tally (s : Band) (t : ℕ) : ℕ :=
  ((range t).filter fun x => s.w.testBit (x%s.p)).card

@[simp] theorem tally_zero (s : Band) : tally s 0 = 0 := by simp [tally]

theorem tally_bound (s : Band) (i : ℕ) : tally s i ≤ i :=
  le_trans (card_filter_le _ _) (card_range i).le

theorem tally_mono (s : Band) : Monotone (tally s) := by
  intro x y h
  apply card_le_card
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp h₁) h),h₂⟩

theorem tally_step (s : Band) (i : ℕ) :
    tally s (i+1) = tally s i + (if s.w.testBit (i%s.p) then 1 else 0) := by
  rw [tally,tally,range_add_one,filter_insert]
  split <;> simp_all

theorem digit_cycle {b p x u i : ℕ} (hp : 0 < p) (hx : x < bits (b*p))
    (hi : i < p*bits u) : digit b (grow (b*p) x u) i = digit b x (i%p) := by
  apply digit_eq_of_bits (digit_lt _ _ _)
  intro j hj
  have lm : b*(i%p)+j < b*p := by
    have := Nat.mul_le_mul_left b (Nat.mod_lt i hp)
    rw [Nat.mul_succ] at this
    omega
  have lt : b*i+j < b*p*bits u := by
    have := Nat.mul_le_mul_left b hi
    rw [Nat.mul_succ,← Nat.mul_assoc] at this
    omega
  have e : (b*i+j)%(b*p) = b*(i%p)+j := by
    have eq : b*i+j = (b*(i%p)+j) + (b*p)*(i/p) := by
      calc
        _ = b*(i%p+p*(i/p))+j := by rw [Nat.mod_add_div]
        _ = _ := by ring
    rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lm]
  apply Bool.eq_iff_iff.mpr
  rw [grow_mem hx,e,digit_bit]
  simp [lt,hj]

theorem digit_dilate {b g p w i : ℕ} (hb : 0 < b) (hg : p ≤ bits g) (hi : i < p) :
    digit b (dilate b g p w) i = if w.testBit i then 1 else 0 := by
  have hb' : 1 < bits b := by rw [bits_eq]; exact Nat.one_lt_two_pow hb.ne'
  apply digit_eq_of_bits (by split <;> omega)
  intro j hj
  by_cases zero : j = 0
  · subst j
    apply Bool.eq_iff_iff.mpr
    rw [Nat.add_zero,dilate_bit hb hg]
    cases w.testBit i <;> simp [hi]
  have h1 : (1 : ℕ).testBit j = false := by
    exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow zero)
  have e : (if w.testBit i then 1 else 0 : ℕ).testBit j = false := by
    split <;> simp [h1]
  rw [e]
  by_contra! ne
  have h := (cutBits_mem _ _ _).mp (Bool.eq_true_of_not_eq_false ne)
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  have eq := ((grow_mem hb' g).mp h.2.2).2
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hj,h1] at eq
  contradiction

def running (b f g u : ℕ) (s : Band) : ℕ :=
  spread b (grow (b*s.p) (dilate b g s.p s.w) u) f

theorem running_digit {b f g u n i : ℕ} {s : Band}
    (hb : 0 < b) (hn : n < bits b) (hf : n ≤ bits f)
    (hp : 0 < s.p) (hg : s.p ≤ bits g) (hu : n ≤ s.p*bits u) (hi : i < n) :
    digit b (running b f g u s) i = tally s (i+1) := by
  apply prefix_digit hi hn hf (tally_mono s) (tally_bound s)
  intro j hj
  have hw : dilate b g s.p s.w < bits (b*s.p) := cutBits_lt _ _
  rw [digit_cycle hp hw (lt_of_lt_of_le hj hu),digit_dilate hb hg (Nat.mod_lt j hp)]
  exact tally_step s j

def ramp (b f : ℕ) : ℕ := spread b (grow b 1 f) f

theorem ramp_digit {b f n i : ℕ} (hb : 0 < b) (hn : n < bits b) (hf : n ≤ bits f)
    (hi : i < n) : digit b (ramp b f) i = i+1 := by
  apply prefix_digit (s := fun j => j) hi hn hf (fun _ _ h => h) (fun j => le_rfl)
  intro j hj
  rw [digit_grow (show 1 < bits b by rw [bits_eq]; exact Nat.one_lt_two_pow hb.ne')
    (lt_of_lt_of_le hj hf)]

end Greedy.Bands
