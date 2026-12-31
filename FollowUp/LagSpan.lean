module

public import FollowUp.LagModel

/-!
# Reading the number of skipped sites when the lag is at most the base
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

variable {u v d i : ℕ} {a : ℕ → ℤ} {z : ℤ}

theorem Law.walk (p : Law u v d a) (i k : ℕ)
    (filled : ¬ Any a (a i + 1) (a i + k)) : a (i+k) = a i + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have good := ih (fun ⟨z,l,r,m⟩ => filled ⟨z,l,by omega,m⟩)
    have next : Occurs a (a i + ↑(k+1:ℕ)) := by
      by_contra bad
      exact filled ⟨_,by omega,le_rfl,bad⟩
    obtain ⟨j,e⟩ := next
    have lt : i+k < j := p.inc.lt_iff_lt.mp (by omega)
    have lo := p.step i (k+1)
    have hi := p.inc.monotone (show i+(k+1) ≤ j by omega)
    omega

theorem Law.jump (p : Law u v d a) (i : ℕ)
    (miss : Hole a (a i+1)) : a (i+1) = a i+2 := by
  have hx := p.pos i
  have l := p.left
  have r := p.right
  have next : Occurs a (a i+2) := by
    by_contra no
    have := p.far (by omega) (by omega) miss no
    omega
  obtain ⟨j,h⟩ := next
  have lt := p.inc.lt_iff_lt.mp (show a i < a j by omega)
  have x := p.inc.monotone (show i+1 ≤ j by omega)
  have y := p.inc (show i < i+1 by omega)
  have e : a (i+1) ≠ a i+1 := fun eq => miss ⟨i+1,eq⟩
  omega

theorem Law.second (p : Law u v d a) (small : d ≤ u+v)
    (l : a i+1 ≤ z) (r : z ≤ a i+d) (m : Hole a z)
    (endpt : Hole a (a i+d+1)) :
    d = u+v ∧ z=a i+1 ∧ a (i+d) = a i+d+2 := by
  have hx := p.pos i
  have far := p.far (by omega) (by omega) m endpt
  have l₀ := p.left
  have r₀ := p.right
  have e : z=a i+1 := by omega
  refine ⟨by omega,e,?_⟩
  subst z
  have first := p.jump _ m
  have walk := p.walk (i+1) (d-2) (by
    rintro ⟨w,lw,rw,g⟩
    have := p.far (by omega) (by omega) m g
    omega)
  rw [show i+1+(d-2)=i+d-1 by omega] at walk
  have last : a (i+d-1)=a i+d := by omega
  rw [← last] at endpt
  have skip := p.jump _ endpt
  rw [show i+d-1+1=i+d by omega] at skip
  omega

theorem Law.single (p : Law u v d a) (small : d ≤ u+v)
    (l : a i+1 ≤ z) (r : z ≤ a i+d) (m : Hole a z)
    (endpt : ¬ Hole a (a i+d+1)) : a (i+d) = a i+d+1 := by
  have hx := p.pos i
  let j := (z-a i-1).toNat
  have hj : (j:ℤ) = z-a i-1 := by unfold j; omega
  have walk := p.walk i j (by
    rintro ⟨w,lw,rw,g⟩
    have := p.far (by omega) (by omega) g m
    omega)
  have e : a (i+j)+1=z := by omega
  have first := p.jump (i+j) (e.symm ▸ m)
  have fin := p.walk (i+j+1) (d-j-1) (by
    rintro ⟨w,lw,rw,g⟩
    have := p.far (by omega) (by omega) m g
    exact endpt ((show w=a i+d+1 by omega) ▸ g))
  rw [show i+j+1+(d-j-1)=i+d by omega] at fin
  omega

theorem Law.cases_step (p : Law u v d a) (small : d ≤ u+v) (i : ℕ) :
    (a (i+d)=a i+d ∧ ¬ Any a (a i+1) (a i+d)) ∨
    (a (i+d)=a i+d+1 ∧ Any a (a i+1) (a i+d) ∧ ¬ Hole a (a i+d+1)) ∨
    (a (i+d)=a i+d+2 ∧ d=u+v ∧ Hole a (a i+1) ∧ Hole a (a i+d+1)) := by
  by_cases h : Any a (a i+1) (a i+d)
  · obtain ⟨x,l,r,e⟩ := h
    by_cases g : Hole a (a i+d+1)
    · obtain ⟨d₀,rfl,t⟩ := p.second small l r e g
      exact Or.inr (Or.inr ⟨t,d₀,e,g⟩)
    exact Or.inr (Or.inl ⟨p.single small l r e g,⟨x,l,r,e⟩,g⟩)
  · exact Or.inl ⟨p.walk i d h,h⟩

end Greedy.Lag
