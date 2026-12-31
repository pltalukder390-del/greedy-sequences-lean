module

public import FollowUp.MirrorFinite

/-!
# A bounded Boolean checker with a proof of soundness
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

/-- Universal search over [1,n]. -/
def everyTo (f : ℤ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f (n+1 : ℕ) && everyTo f n

/-- Existential search, short-circuiting at the first success. -/
def someTo (f : ℤ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => someTo f n || f (n+1 : ℕ)

theorem every_sound {f : ℤ → Bool} {n : ℕ} (h : everyTo f n = true) :
    ∀ z, 0 < z → z ≤ (n : ℤ) → f z = true := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    rw [everyTo,Bool.and_eq_true] at h
    intro z lo hi
    by_cases hz : z = (↑(n+1 : ℕ) : ℤ)
    · exact hz ▸ h.1
    exact ih h.2 _ lo (by omega)

theorem some_sound {f : ℤ → Bool} {n : ℕ} (h : someTo f n = true) :
    ∃ z, 0 < z ∧ z ≤ (n : ℤ) ∧ f z = true := by
  induction n with
  | zero => simp [someTo] at h
  | succ n ih =>
    rw [someTo,Bool.or_eq_true] at h
    rcases h with prev|last
    · obtain ⟨z,l,r,e⟩ := ih prev
      exact ⟨_,l,by omega,e⟩
    exact ⟨↑(n+1 : ℕ),by omega,le_rfl,last⟩

def edgeTest (f : ℤ → Bool) (u d : ℤ) :=
  f u && f (u+d) && everyTo (fun k => !f (u+k)) (d-1).toNat

def blockTest (p g : ℤ) (f : ℤ → Bool) (x z : ℤ) :=
  f (x-p*(z-x)) || someTo (fun d => edgeTest f (z-(p+1)*d) d) g.toNat

def stepTest (p g : ℤ) (f : ℤ → Bool) (x d : ℤ) :=
  f (x+d) && !f (x-p*d) && !f (x+(p+1)*d) &&
  everyTo (fun k => !f (x+k) && blockTest p g f x (x+k)) (d-1).toNat

def verify (p g b m : ℤ) (f : ℤ → Bool) :=
  f 1 && everyTo (fun x => !f x || someTo (stepTest p g f x) g.toNat) (b+(p+1)*g+m).toNat

def setOfBits (f : ℤ → Bool) (x : ℤ) : Prop := f x = true

variable {f : ℤ → Bool} {p g b m x z u d : ℤ}

theorem edge_sound (hd : 0 < d) (h : edgeTest f u d = true) : Edge (setOfBits f) u (u+d) := by
  simp only [edgeTest,Bool.and_eq_true] at h
  refine ⟨h.1.1,h.1.2,by omega,?_⟩
  intro t l r
  have a := every_sound h.2 (t-u) (by omega) (by omega)
  rw [show u+(t-u) = t by omega] at a
  simpa [setOfBits] using a

theorem block_sound (h : blockTest p g f x z = true) :
    ShortBlock p g (setOfBits f) x z := by
  rw [blockTest,Bool.or_eq_true] at h
  rcases h with a|a
  · exact Or.inl a
  obtain ⟨s,l,r,e⟩ := some_sound a
  refine Or.inr ⟨_,_,edge_sound l e,?_,by omega⟩
  ring

theorem step_sound (hg : 0 < g) (hx : setOfBits f x)
    (h : someTo (stepTest p g f x) g.toNat = true) : ∃ y, Local p g (setOfBits f) x y := by
  obtain ⟨d,l,r,e⟩ := some_sound h
  simp only [stepTest,Bool.and_eq_true] at e
  have holes (z : ℤ) (l : x < z) (r : z < x+d) :
      ¬setOfBits f z ∧ ShortBlock p g (setOfBits f) x z := by
    have a := every_sound e.2 (z-x) (by omega) (by omega)
    rw [show x+(z-x) = z by omega,Bool.and_eq_true] at a
    exact ⟨by simpa [setOfBits] using a.1,block_sound a.2⟩
  refine ⟨x+d,⟨⟨hx,e.1.1.1,by omega,fun z a b => (holes z a b).1⟩,
    by omega,?_,?_,fun z a b => (holes z a b).2⟩⟩
  · rw [show x+d-x = d by omega]
    simpa [setOfBits] using e.1.1.2
  rw [show x+d+p*(x+d-x) = x+(p+1)*d by ring]
  simpa [setOfBits] using e.1.2

theorem verify_sound (hp : 0 < p) (hm : 0 < m) (hg : 0 < g)
    (positive : ∀ x, setOfBits f x → 0 < x) (rep : Repeats (setOfBits f) b m)
    (v : verify p g b m f = true) :
    Valid p (setOfBits f) ∧ ∀ x, setOfBits f x → ∃ y, Local p g (setOfBits f) x y := by
  rw [verify,Bool.and_eq_true] at v
  apply finite_valid hp hm hg v.1 positive rep
  intro x lo hi hx
  have h := every_sound v.2 x lo (by omega)
  unfold setOfBits at hx
  simp only [hx,Bool.not_true,Bool.false_or] at h
  exact step_sound hg hx h

end Greedy.Mirror
