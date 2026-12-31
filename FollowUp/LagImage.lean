module

public import FollowUp.LagSpan

/-!
# Three forms of the reflected membership test
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

def Clean (a : ℕ → ℤ) (d : ℕ) (x : ℤ) := ¬ Any a x (x+d)
def Single (a : ℕ → ℤ) (d : ℕ) (x : ℤ) :=
  ¬ Hole a x ∧ Any a (x+1) (x+d) ∧ ¬ Hole a (x+d+1)
def Double (a : ℕ → ℤ) (d : ℕ) (x : ℤ) := 0 < x ∧ Hole a (x+1) ∧ Hole a (x+d+1)

variable {a : ℕ → ℤ} {u v d t : ℕ} {x y : ℤ}

theorem real_site (h : ¬ Hole a x) : Occurs a x := not_not.mp h

theorem Law.positive (p : Law u v d a) (h : ¬ Hole a x) : 0 < x := by
  obtain ⟨i,rfl⟩ := real_site h
  exact p.pos i

theorem Clean.left (h : Clean a d x) : ¬ Hole a x :=
  fun m => h ⟨x,le_rfl,by omega,m⟩

theorem Law.triple (p : Law u v d a) (small : d ≤ u+v) (hy : 0 < y) :
    Hole a y ↔
      (∃ z : ℤ, Clean a d z ∧ (u:ℤ)*z+v*(z+d) = y) ∨
      (∃ z : ℤ, Single a d z ∧ (u:ℤ)*z+v*(z+d+1) = y) ∨
      (d=u+v ∧ ∃ z : ℤ, Double a d z ∧ (u:ℤ)*z+v*(z+d+2) = y) := by
  rw [p.mark _ hy]
  constructor
  · rintro ⟨i,rfl⟩
    rcases p.cases_step small i with ⟨e,w⟩|⟨e,w,f⟩|⟨e,g,w,f⟩
    · refine Or.inl ⟨a i,?_,by rw [e]⟩
      rintro ⟨z,l,r,m⟩
      have : a i ≠ z := fun t => m ⟨i,t⟩
      exact w ⟨z,by omega,r,m⟩
    · exact Or.inr (Or.inl ⟨a i,⟨fun m => m ⟨i,rfl⟩,w,f⟩,by rw [e]⟩)
    · exact Or.inr (Or.inr ⟨g,a i,⟨p.pos i,w,f⟩,by rw [e]⟩)
  rintro (⟨z,c,e⟩|⟨z,⟨present,⟨w,l,r,m⟩,endpt⟩,e⟩|⟨_,z,⟨pos,h,g⟩,e⟩)
  · obtain ⟨i,rfl⟩ := real_site c.left
    refine ⟨i,?_⟩
    rw [p.walk i d (fun ⟨z,l,r,m⟩ => c ⟨z,by omega,r,m⟩)]
    exact e
  · obtain ⟨i,rfl⟩ := real_site present
    exact ⟨i,by rw [p.single small l r m endpt]; exact e⟩
  · have pres : ¬ Hole a z := by
      intro no
      have l := p.left
      have r := p.right
      have := p.far pos (by omega) no h
      omega
    obtain ⟨i,rfl⟩ := real_site pres
    have rank := p.second small (le_refl (a i+1)) (by have := p.lag; omega) h g
    exact ⟨i,by rw [rank.2.2]; exact e⟩

theorem Law.simple (p : Law u v d a) (short : d < u+v) :
    Single a d x ↔ 0 < x ∧ Any a (x+1) (x+d) := by
  constructor
  · exact fun h => ⟨p.positive h.1,h.2.1⟩
  · rintro ⟨l,⟨w,lo,hi,m⟩⟩
    refine ⟨?_,⟨w,lo,hi,m⟩,?_⟩
    · intro h
      have := p.far l (by omega) h m
      omega
    · intro h
      have := p.far (by omega) (by omega) m h
      omega

theorem Law.scale (p : Law t t d a) (small : d ≤ 2*t) (hy : 0 < y) :
    Hole a (t*y) ↔
      (∃ z : ℤ, Clean a d z ∧ 2*z+d = y) ∨
      (∃ z : ℤ, Single a d z ∧ 2*z+d+1 = y) ∨
      (d=2*t ∧ ∃ z : ℤ, Double a d z ∧ 2*z+d+2 = y) := by
  have pt : (0:ℤ) < t := by exact_mod_cast p.left
  rw [p.triple (by omega) (mul_pos pt hy)]
  have cancel (z e : ℤ) : (t:ℤ)*z+t*e=t*y ↔ z+e=y := by
    rw [← mul_add,mul_right_inj' pt.ne']
  simp only [cancel,two_mul,← add_assoc]

theorem Law.grid (p : Law t t d a) (hx : 0 < x) (miss : Hole a x) : (t:ℤ) ∣ x := by
  obtain ⟨i,rfl⟩ := (p.mark x hx).mp miss
  exact ⟨a i + a (i+d),by ring⟩

end Greedy.Lag
