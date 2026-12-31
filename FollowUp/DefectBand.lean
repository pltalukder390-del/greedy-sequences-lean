module

public import FollowUp.DefectSeven

/-!
# All the extra marks on the test interval come from one input step
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

def Band (n : ℕ) (a : ℕ → ℤ) (i : ℕ) (x : ℤ) : Prop :=
  ∃ j : ℤ, 1 ≤ j ∧ j ≤ n+1 ∧ x = period n * a (i+1) - j*(a (i+1)-a i)

variable {n i k : ℕ} {a : ℕ → ℤ} {x y z t : ℤ}

theorem rest_band (h : Marked (rest n) a x) : ∃ i, Band n a i x := by
  obtain ⟨F,f,i,e⟩ := h
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp f
  have := List.mem_range.mp m
  refine ⟨i,j+1,by omega,by omega,?_⟩
  rw [extra,two_value,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega : j ≤ 3*n+4)] at e
  push_cast at e
  unfold period
  linarith only [e]

theorem Band.lower (inc : StrictMono a) (b : Band n a i x) :
    period n*a i + (2*(n:ℤ)+5) ≤ x := by
  obtain ⟨j,_,u,rfl⟩ := b
  have g := inc (show i < i+1 by omega)
  have h := mul_le_mul (show 2*(n:ℤ)+5 ≤ period n-j by unfold period; omega)
    (show (1:ℤ) ≤ a (i+1)-a i by omega) (by omega)
    (show 0 ≤ period n-j by unfold period; omega)
  linarith only [h]

theorem Band.upper (inc : StrictMono a) (b : Band n a i x) :
    x+1 ≤ period n*a (i+1) := by
  obtain ⟨j,l,_,rfl⟩ := b
  have g := inc (show i < i+1 by omega)
  have h := mul_le_mul l (show (1:ℤ) ≤ a (i+1)-a i by omega) (by omega) (by omega)
  linarith only [h]

theorem band_separation (inc : StrictMono a) (b : Band n a i x) (c : Band n a k y)
    (e : i < k) : x+2*(n:ℤ)+6 ≤ y := by
  have p := period_le n
  have u := b.upper inc
  have l := c.lower inc
  have := mul_le_mul_of_nonneg_left (inc.monotone (show i+1 ≤ k by omega))
    (show 0 ≤ period n by omega)
  omega

theorem one_band (p : 0 < n) (inc : StrictMono a) (b : Band n a i x) (c : Band n a k y)
    (l : x < y+n+7) (r : y < x+n+7) : i = k := by
  rcases lt_trichotomy i k with h|h|h
  · have := band_separation inc b c h; omega
  · exact h
  have := band_separation inc c b h; omega

theorem band_neighbors (inc : StrictMono a) (b : Band n a i x) (c : Band n a i (x+1)) :
    a (i+1) - a i = 1 := by
  obtain ⟨j,_,_,u⟩ := b
  obtain ⟨k,_,_,v⟩ := c
  have d : (a (i+1)-a i) ∣ 1 := ⟨j-k,by linarith only [u,v]⟩
  have h := inc (show i < i+1 by omega)
  have := Int.le_of_dvd (show (0:ℤ) < 1 by decide) d
  omega

theorem band_diameter (p : 0 < n) (inc : StrictMono a)
    (u : Marked (rest n) a t) (v : Marked (rest n) a (t+1))
    (b : Marked (rest n) a x) (c : Marked (rest n) a y)
    (l : t < x+n+7) (r : x < t+n+7) (l' : t < y+n+7) (r' : y < t+n+7) :
    y ≤ x+n := by
  obtain ⟨i,u⟩ := rest_band u
  obtain ⟨j,v⟩ := rest_band v
  obtain ⟨k,b⟩ := rest_band b
  obtain ⟨d,c⟩ := rest_band c
  have e := one_band p inc u v (by omega) (by omega)
  have g := one_band p inc u b l r
  have h := one_band p inc u c l' r'
  subst j k d
  have one := band_neighbors inc u v
  obtain ⟨s,_,m,b⟩ := b
  obtain ⟨z,k,_,c⟩ := c
  rw [one,mul_one] at b c
  omega

end Greedy.Defect
