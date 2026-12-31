module

public import FollowUp.CoincidenceAheadPair

/-!
# The unique genuine sum-one coincidences for unrestricted nonnegative partners
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Coincidence
open Finset Several Mirror

/-- The signed sum-one rule with first coefficient k. -/
def signed (k : ℤ) (ok : k ≠ 0 ∧ k ≠ 1) : Form :=
  if lo : k < 0 then front (-k) (by omega) else back (k-1) (by omega)

theorem signed_coeff (k : ℤ) (ok : k ≠ 0 ∧ k ≠ 1) :
    (signed k ok).d = 1 ∧ (signed k ok).c 0 = k ∧ (signed k ok).last = 1-k := by
  unfold signed
  split <;> simp [front,back]
  omega

def Joint (F G T : Form) : Prop :=
  ∃ a, Several.Run F G a ∧ T.Run a ∧ ¬F.Run a ∧ ¬G.Run a

variable {F : Form} {k t : ℤ}
    {hk : k ≠ 0 ∧ k ≠ 1} {ht : t ≠ 0 ∧ t ≠ 1}

section
variable {h : ℕ} {hh : 0 < h} {c : ℤ} {hc : 0 < c}

theorem no_forward_front (p : Positive F) : ¬Joint F (front c hc) (Ahead h hh) := by
  rintro ⟨a,r,s,nf,ng⟩
  by_cases one : h = 1
  · subst h
    have eq := s.unique three_front
    exact not_three_front p ⟨a,r,eq.symm ▸ three_back,nf,ng⟩
  have e := front_same p s (by omega) r
  subst c
  exact ng s

theorem no_backward_front (p : Positive F) : ¬Joint F (back c hc) (Ahead h hh) := by
  rintro ⟨a,r,s,nf,ng⟩
  by_cases one : h = 1
  · subst h
    have eq := s.unique three_front
    exact not_three_back p ⟨a,r,eq.symm ▸ three_back,nf,ng⟩
  exact no_backward_ahead p s (by omega) r

end

theorem signed_neg (neg : t < 0) : signed t ht = Ahead (-t).toNat (by omega) := by
  rw [signed,dite_eq_left neg,Ahead]
  congr 1
  omega

theorem signed_pos (pos : 1 < t) : signed t ht = Target (t-1).toNat (by omega) := by
  rw [signed,dite_eq_right (by omega),Target]
  congr 1
  omega

/-- The nonnegative rule has arbitrary length and unbounded integer coefficients.
Both other rules range over all two-entry sum-one forms with nonzero endpoints. -/
theorem inverse (p : Positive F) :
    Joint F (signed k hk) (signed t ht) ↔ k = -4 ∧ t = 3 ∧ Partners F := by
  by_cases nt : t < 0
  · rw [signed_neg (t := t) nt]
    unfold signed
    split
    · exact iff_of_false (no_forward_front (c := -k) (h := (-t).toNat) (hh := by omega) (hc := by omega) p) (by omega)
    exact iff_of_false (no_backward_front (c := k-1) (h := (-t).toNat) (hh := by omega) (hc := by omega) p) (by omega)
  rw [signed_pos (t := t) (by omega)]
  unfold signed
  split
  · change Genuine F (front (-k) (by omega)) (t-1).toNat (by omega) ↔ _
    rw [genuine_front p]
    constructor
    · rintro ⟨ht',hk',part⟩
      exact ⟨by omega,by omega,part⟩
    rintro ⟨rfl,rfl,part⟩
    exact ⟨rfl,rfl,part⟩
  exact iff_of_false (not_genuine_back (c := k-1) (h := (t-1).toNat) (hh := by omega) (hc := by omega) p) (by omega)

theorem seven_periods (d : ℤ) (hd : 0 < d) :
    (∃ b, Repeats (Occurs seven) b d) ↔ 7 ∣ d := by
  have tail (x : ℤ) (hx : 1 ≤ x) : Occurs seven x ↔ kept (x%7) := by
    rw [seven_spec]
    simp only [kept,Int.emod_emod]
    omega
  constructor
  · rintro ⟨b,rep⟩
    exact forced_period (by decide) primitive_seven tail hd rep
  intro div
  refine ⟨1,?_⟩
  intro x hx
  rw [tail x hx,tail (x+d) (by omega),Int.add_emod,Int.emod_eq_zero_of_dvd div,
    add_zero,Int.emod_emod]

/-- The period and enumeration follow from the inverse theorem, with no periodicity
assumption in the hypotheses. -/
theorem seven_forced (p : Positive F) (e : Joint F (signed k hk) (signed t ht))
    {a : ℕ → ℤ} (r : Several.Run F (signed k hk) a) :
    a = seven ∧ (∀ x, Occurs a x ↔ 0 < x ∧ kept x) ∧
    ∀ d : ℤ, 0 < d → ((∃ b, Repeats (Occurs a) b d) ↔ 7 ∣ d) := by
  obtain ⟨rfl,rfl,part⟩ := (inverse p).mp e
  have eq : a = seven := r.unique (seven_pair p part)
  rw [eq]
  exact ⟨rfl,seven_spec,seven_periods⟩

end Greedy.Coincidence
