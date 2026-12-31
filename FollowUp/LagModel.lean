module

public import Conjectures.Positive.Model
public import Conjectures.Greedy.Automatic

/-!
# A single forbidden value from two terms at index distance d
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

/-- Only positions zero and d have nonzero coefficients. -/
def form (u v d : ℕ) (hv : 0 < v) : Form where
  d := d
  c j := if j=0 then (u:ℤ) else 0
  last := v
  last_ne := by omega

abbrev Hole (a : ℕ → ℤ) (x : ℤ) := ¬ Occurs a x

def Any (a : ℕ → ℤ) (l r : ℤ) := ∃ z, l ≤ z ∧ z ≤ r ∧ Hole a z

structure Law (u v d : ℕ) (a : ℕ → ℤ) : Prop where
  left : 0 < u
  right : 0 < v
  lag : 0 < d
  pos : ∀ i, 0 < a i
  inc : StrictMono a
  mark : ∀ x : ℤ, 0 < x → (Hole a x ↔ ∃ i, (u:ℤ)*a i + (v:ℤ)*a (i+d) = x)
  far : ∀ {x y : ℤ}, 0 < x → x < y → Hole a x → Hole a y → x + (u:ℤ) + v ≤ y

variable {u v d i j : ℕ} {a : ℕ → ℤ} {x y : ℤ}

theorem positive (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) : Positive (form u v d hv) := by
  refine ⟨hd,?_,?_,?_⟩
  · simp [form,hu]
  · simp [form,hv]
  · intro i _
    simp only [form]
    split <;> omega

theorem value (hv : 0 < v) (hd : 0 < d) (u : ℕ) (a : ℕ → ℤ) (i : ℕ) :
    (form u v d hv).value a i = (u:ℤ)*a i + (v:ℤ)*a (i+d) := by
  simp [Form.value,Form.trial,form,ite_mul,hd]

theorem rule (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (h : (form u v d hv).Run a) :
    Law u v d a := by
  have p := positive hu hv hd
  refine ⟨hu,hv,hd,h.pos,h.inc,?_,?_⟩
  · intro z hz
    rw [Hole,p.holes h hz]
    simp only [Occurs,value hv hd]
  · intro x y hx lt m n
    obtain ⟨i,rfl⟩ := (p.holes h hx).mp m
    obtain ⟨j,rfl⟩ := (p.holes h (hx.trans lt)).mp n
    have g := p.separated h ((p.ordered h).lt_iff_lt.mp lt)
    have s : (form u v d hv).slope = (u:ℤ)+v := by simp [Form.slope,form,hd]
    rw [s] at g
    omega

theorem existence (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) :
    ∃! a, (form u v d hv).Run a := by
  have h := (positive hu hv hd).survives
  exact ⟨_,h,fun _ g => g.unique h⟩

theorem Law.near (p : Law u v d a) (hx : 0 < x) (hy : 0 < y)
    (l : x < y + (u:ℤ) + v) (r : y < x + (u:ℤ) + v)
    (mx : Hole a x) (my : Hole a y) : x = y := by
  rcases lt_trichotomy x y with e|e|e
  · exact (r.not_ge (p.far hx e mx my)).elim
  · exact e
  · exact (l.not_ge (p.far hy e my mx)).elim

theorem Law.step (p : Law u v d a) (i k : ℕ) : a i + k ≤ a (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := p.inc (show i+k < i+(k+1) by omega)
    omega

theorem Law.initial (p : Law u v d a) (hx : 0 < x) (small : x < (u:ℤ)+v*((d:ℤ)+1)) :
    Occurs a x := by
  by_contra no
  obtain ⟨i,e⟩ := (p.mark x hx).mp no
  have h := p.pos i
  have g := p.step i d
  have q := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ a i by omega) (Int.natCast_nonneg u)
  have w := mul_le_mul_of_nonneg_left (show (d:ℤ)+1 ≤ a (i+d) by omega) (Int.natCast_nonneg v)
  rw [mul_one] at q
  omega

end Greedy.Lag
