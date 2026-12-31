module

public import FollowUp.CoincidenceWeight

/-!
# Two holes force both coefficient vectors
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Coincidence
open Finset Several Mirror

variable {h : ℕ} {hh : 0 < h} {F : Form} {c z : ℤ} {hc : 0 < c} {a : ℕ → ℤ}

theorem outward (hc : 0 < c) : Mixed.Outward (front c hc) := by
  refine ⟨by change 0 < (1 : ℕ); omega,?_,?_,?_⟩
  · simp [Form.slope,front]
  · change -c < 0; omega
  intro j hj
  change j < 1 at hj
  rw [show j = 0 by omega]
  simp [Mixed.pref,front]
  omega

theorem positive_forward (p : Positive F) : Forward F :=
  ⟨p.wide,fun _ t _ _ b => p.above t _ b⟩

theorem missing (p : Positive F) (r : Several.Run F (front c hc) a) (i : ℕ)
    (l : a i < z) (u : z < a (i+1)) :
    (∃ j, F.value a j = z) ∨ ∃ j, (front c hc).value a j = z := by
  by_contra! no
  apply u.not_ge
  exact r.least i z l
    (((positive_forward p).allowed r.inc r.pos l).mpr fun j _ => no.1 j)
    (((outward hc).allowed r.inc l).mpr fun j _ => no.2 j)

theorem front_min (r : Several.Run F (front c hc) a) (i : ℕ) :
    c+2 ≤ (front c hc).value a i := by
  rw [front_value]
  have l := r.pos i
  have u := r.inc (show i < i+1 by omega)
  have := le_mul_of_one_le_right hc.le (show 1 ≤ a (i+1)-a i by omega)
  omega

theorem initial_images (s : (Target h hh).Run a) (two : 2 ≤ h) (hc : 0 < c) :
    (front c hc).value a 0 = c+2 ∧ (front c hc).value a 1 = c+3 := by
  have a1 : a 1 = 2 := by simpa using initial s (i := 1) (by omega)
  have a2 : a 2 = 3 := by simpa using initial s (i := 2) two
  simp only [front_value,back_start s,a1,show (1:ℕ)+1=2 by rfl,a2,Nat.zero_add]
  constructor <;> ring

theorem force_lower (s : (Target h hh).Run a) (two : 2 ≤ h)
    (r : Several.Run F (front c hc) a) : (h : ℤ)+2 ≤ c := by
  obtain ⟨e,f⟩ := initial_images s two hc
  have out := r.swap.avoids (by change 0 < (1 : ℕ); omega)
  by_cases lt : c < (h : ℤ)
  · have eq := initial s (i := (c+1).toNat) (by omega)
    have := out 0 (c+1).toNat
    omega
  have x := first_jump s
  have := out 0 (h+1)
  have := out 1 (h+1)
  omega

theorem force_first (p : Positive F) (s : (Target h hh).Run a) (two : 2 ≤ h)
    (r : Several.Run F (front c hc) a) : F.value a 0 = (h : ℤ)+2 := by
  have hlo := force_lower s two r
  have fst := initial s (le_refl h)
  have jump := first_jump s
  rcases missing (z := (h : ℤ)+2) p r h (by omega) (by omega) with ⟨i,e⟩|⟨i,e⟩
  · by_cases eq : i = 0
    · rwa [eq] at e
    have := Mixed.separated p s.inc (show 0 < i by omega)
    have pos := (s.pos (0+F.d)).trans (p.above s.pos 0 (s.pos (0+F.d)))
    change 0 < F.value a 0 at pos
    let t := F.value a 0
    have ini := initial s (i := (t-1).toNat) (by unfold t; omega)
    have := r.avoids p.wide 0 (t-1).toNat
    unfold t at *
    omega
  have := front_min r i
  omega

theorem force_front (p : Positive F) (s : (Target h hh).Run a) (two : 2 ≤ h)
    (r : Several.Run F (front c hc) a) : c = (h : ℤ)+2 := by
  have fst := force_first p s two r
  have j := first_jump s
  have b := second_hole s two
  rcases missing (z := (h : ℤ)+4) p r (h+1) (by omega)
      (by simpa only [show h+1+1 = h+2 by omega] using b) with ⟨i,e⟩|⟨i,e⟩
  · by_cases hi : i = 0
    · subst i; omega
    have := stride_three p s fst (show 0 < i by omega)
    omega
  have := front_min r i
  have := force_lower s two r
  omega

/-- The inverse theorem is uniform in the length and mass of the positive rule. -/
theorem rigidity (p : Positive F) (s : (Target h hh).Run a) (two : 2 ≤ h)
    (r : Several.Run F (front c hc) a) : h = 2 ∧ c = 4 ∧ Partners F := by
  have e := force_front p s two r
  by_cases eq : h = 2
  · subst h
    exact ⟨rfl,by omega,identify p s (force_first p s two r)⟩
  have := second_jump s (by omega)
  have := (initial_images s two hc).2
  have := r.swap.avoids (by change 0 < (1 : ℕ); omega) 1 (h+2)
  omega

end Greedy.Coincidence
