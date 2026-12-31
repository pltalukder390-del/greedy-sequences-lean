module

public import FollowUp.SpacingEquality
public import FollowUp.SpacingRun

/-!
# Counting separated marks in half-open intervals
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

noncomputable def sites (F : Form) (a : ℕ → ℤ) (x y : ℤ) : Finset ℤ := by
  classical
  exact (Ico x y).filter (Output F a)

variable {F : Form} {a : ℕ → ℤ} {x y z t : ℤ}

theorem site_iff : z ∈ sites F a x y ↔ x ≤ z ∧ z < y ∧ Output F a z := by
  classical
  simp [sites,and_assoc]

theorem split_count (F : Form) (a : ℕ → ℤ) (l : x ≤ t) (r : t ≤ y) :
    (sites F a x y).card = (sites F a x t).card + (sites F a t y).card := by
  have eq : sites F a x y = sites F a x t ∪ sites F a t y := by
    ext z
    simp only [mem_union,site_iff]
    rcases lt_or_ge z t with s|s
    · have u := s.trans_le r
      simp [s,u,s.not_ge]
    have u := l.trans s
    simp [s,u,s.not_gt]
  rw [eq]
  apply card_union_of_disjoint
  rw [disjoint_left]
  intro z p q
  exact (site_iff.mp p).2.1.not_ge (site_iff.mp q).1

theorem single (p : Positive F) (inc : StrictMono a) (x : ℤ) :
    (sites F a x (x+F.slope)).card ≤ 1 := by
  rw [card_le_one]
  intro u hu v hv
  obtain ⟨l,r,m⟩ := site_iff.mp hu
  obtain ⟨s,t,n⟩ := site_iff.mp hv
  rcases lt_trichotomy u v with lo|eq|hi
  · have := separation p inc m n lo; omega
  · exact eq
  have := separation p inc n m hi
  omega

theorem capacity (p : Positive F) (inc : StrictMono a) (x : ℤ) (q : ℕ) :
    (sites F a x (x+q*F.slope)).card ≤ q := by
  induction q with
  | zero => simp [sites]
  | succ q ih =>
    have u := p.large
    have b : 0 ≤ (q : ℤ)*F.slope := mul_nonneg (by omega) (by omega)
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,
      split_count F a (t := x+q*F.slope) (by omega) (by omega)]
    have := single p inc (x+q*F.slope)
    omega

theorem block_hit (p : Positive F) (inc : StrictMono a) (q : ℕ)
    (full : (sites F a x (x+q*F.slope)).card = q)
    (lo : x ≤ t) (hi : t < x+q*F.slope) (step : F.slope ∣ t-x) :
    ∃ z, t ≤ z ∧ z < t+F.slope ∧ Output F a z := by
  induction q generalizing x with
  | zero => simp at hi; omega
  | succ q ih =>
    have u := p.large
    have b : 0 ≤ (q : ℤ)*F.slope := mul_nonneg (by omega) (by omega)
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((q:ℤ)*_),← add_assoc] at full hi
    rw [split_count F a (t := x+F.slope) (by omega) (by omega)] at full
    have one := single p inc x
    have rest := capacity p inc (x+F.slope) q
    by_cases e : t = x
    · subst t
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (sites F a x (x+F.slope)).card by omega)
      exact ⟨z,site_iff.mp hz⟩
    have next := Int.le_of_dvd (show 0 < t-x by omega) step
    apply ih (x := x+F.slope) (by omega) (by omega) hi
    rw [← sub_sub]
    exact dvd_sub step (dvd_refl _)

end Greedy.Saturation
