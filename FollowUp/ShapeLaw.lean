module

public import FollowUp.ShapeParams

/-!
# The two possible tracks of forbidden values
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

def Clear (p : Shape) (a : ℕ → ℤ) (x : ℤ) :=
  0<x ∧ ¬ Any a x (x+p.d)

def Shifted (p : Shape) (a : ℕ → ℤ) (x : ℤ) :=
  0<x ∧ Any a (x+1) (x+p.d)

structure Realizes (p : Shape) (a : ℕ → ℤ) : Prop where
  zero : Hole a 0
  far : ∀ {x y}, 0<x → x<y → Hole a x → Hole a y → x+p.s ≤ y
  test : ∀ y : ℤ, 0<y → (Hole a y ↔
    (∃ x, Clear p a x ∧ y=p.s*x+p.v*p.d) ∨
    (∃ x, Shifted p a x ∧ y=p.s*x+p.v*p.d+p.v))

variable {p : Shape} {a : ℕ → ℤ} {u v d : ℕ} {x y : ℤ}

def fromLaw (h : Law u v d a) (hd : d<u+v) : Shape :=
  shape (u+v : ℤ) v d (by have := h.right; omega) (by have := h.left; omega)
    (by have := h.lag; omega) (by omega)

theorem realize (h : Law u v d a) (hd : d<u+v) : Realizes (fromLaw h hd) a := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,f⟩
    have := h.pos i
    omega
  · intro x y px l mx my
    have := h.far px l mx my
    change x+((u:ℤ)+v) ≤ y
    omega
  intro z hz
  rw [h.triple hd.le hz]
  change _ ↔ (∃ x, (0<x ∧ ¬ Any a x (x+d)) ∧ z=(↑u+↑v)*x+v*d) ∨
    (∃ x, (0<x ∧ Any a (x+1) (x+d)) ∧ z=(↑u+↑v)*x+v*d+v)
  constructor
  · rintro (⟨x,c,rfl⟩|⟨x,s,rfl⟩|⟨bad,_⟩)
    · exact Or.inl ⟨x,⟨h.positive c.left,c⟩,by ring⟩
    · exact Or.inr ⟨x,(h.simple hd).mp s,by ring⟩
    · omega
  · rintro (⟨x,⟨_,c⟩,rfl⟩|⟨x,r,rfl⟩)
    · exact Or.inl ⟨x,c,by ring⟩
    · exact Or.inr (Or.inl ⟨x,(h.simple hd).mpr r,by ring⟩)

theorem Realizes.before (h : Realizes p a) (l : 0<x) (u : x<p.firstHole) : ¬Hole a x := by
  intro m
  have b := p.base
  have g (z : ℤ) (pz : 0<z) : p.s ≤ p.s*z := by
    simpa using mul_le_mul_of_nonneg_left (show 1≤z by omega) (show 0 ≤ p.s by omega)
  unfold Shape.firstHole at u
  rcases (h.test _ l).mp m with ⟨z,r,e⟩|⟨z,r,e⟩
  · have := g z r.1; omega
  · have := g z r.1; have := p.vpos; omega

theorem Realizes.first (h : Realizes p a) : Hole a p.firstHole := by
  have b := p.base
  have v := p.first_lower
  have := p.dpos
  apply (h.test _ (by omega)).mpr
  refine Or.inl ⟨1,⟨by decide,?_⟩,by simp [Shape.firstHole]⟩
  rintro ⟨z,l,u,m⟩
  exact h.before (by omega) (by omega) m

theorem Shape.res (p : Shape) {w : ℤ} (lo : -p.s<w) (hi : w<p.s)
    (e : p.s*x=p.s*y+w) : x=y ∧ w=0 := by
  have b := p.base
  have f : x=y := by
    rcases lt_trichotomy x y with l|r|u
    · have g := mul_le_mul_of_nonneg_left (show x+1≤y by omega) (show 0≤p.s by omega)
      rw [mul_add,mul_one] at g
      omega
    · exact r
    · have g := mul_le_mul_of_nonneg_left (show y+1≤x by omega) (show 0≤p.s by omega)
      rw [mul_add,mul_one] at g
      omega
  subst y
  exact ⟨rfl,by omega⟩

theorem Realizes.clean_test (h : Realizes p a) (l : 0<x) :
    Hole a (p.s*x+p.v*p.d) ↔ Clear p a x := by
  have := p.base
  have v := p.vpos
  have s := p.vsmall
  have := mul_pos (show 0<p.s by omega) l
  have := mul_pos v p.dpos
  rw [h.test _ (by omega)]
  constructor
  · rintro (⟨z,g,e⟩|⟨z,g,e⟩)
    · have u := p.res (x := x) (y := z) (w := 0) (by omega) (by omega) (by omega)
      rwa [u.1]
    · have u := p.res (x := x) (y := z) (w := p.v) (by omega) s (by omega)
      omega
  · exact fun c => Or.inl ⟨x,c,rfl⟩

end Greedy.Lag.Below
