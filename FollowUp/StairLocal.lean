module

public import FollowUp.StairTranslate

/-!
# Transporting staircase membership to a child window
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {a b : ℕ → ℕ} {s d c B X R p q r x y : ℕ}

theorem Shape.transport (h : Shape s d b) (inc : StrictMono a) (zone : Zone a B X)
    (room : 2*((d+1)*B) ≤ R) (l : R ≤ q) (v : r < s)
    (u : Same a R p q) (cl : Close R (s*p+r) x)
    (e : x+s*q = y+s*p) (valid : x ≤ X)
    (m : Hit (holes s b a) x) : Hit (holes s b a) y := by
  obtain ⟨f,m⟩ := m
  let i := f/s
  let t := f%s
  change row s b a i t = x at m
  have ok := m.le.trans valid
  obtain ⟨lo,hi⟩ := h.between inc zone ok
  obtain ⟨near,far⟩ := fit h.size room v cl (lo.trans m.le) (m.ge.trans hi)
  obtain ⟨j,g⟩ := u.start (i := i) l ⟨near,by omega⟩
  have eq (w : ℕ) (bnd : w < s) :
      a (i+shift b t w)+q = a (j+shift b t w)+p :=
    u.points inc g near ((h.close_row inc zone ok bnd).trans far)
  have tr := sum_translate eq
  refine ⟨s*j+t,?_⟩
  rw [h.at_row a j (Nat.mod_lt f h.pos).le]
  change row s b a j t = y
  omega

theorem center_high (sz : 2 ≤ s) (m : c < R) (p0 : R ≤ p) :
    c+R < s*p+r := by
  have := Nat.mul_le_mul sz p0
  omega

theorem Run.child (h : Run s d c b a) (zone : Zone a B X)
    (room : 2*((d+1)*B) ≤ R) (init : c < R) (v : r < s)
    (l : R ≤ p) (t : R ≤ q)
    (left : s*p+r+R ≤ X) (right : s*q+r+R ≤ X)
    (u : Same a R p q) : Same a R (s*p+r) (s*q+r) := by
  intro x y ax e
  have ay : Close R (s*q+r) y := by unfold Close at *; omega
  have px := center_high (r := r) h.size init l
  have py := center_high (r := r) h.size init t
  have d : x+s*q=y+s*p := by omega
  have lo := ax.1
  have hi := ax.2
  have lo' := ay.1
  have hi' := ay.2
  rw [h.full x (by omega),h.full y (by omega)]
  exact not_congr ⟨h.toShape.transport h.inc zone room t v u ax d (by omega),
    h.toShape.transport h.inc zone room l v u.symm ay d.symm (by omega)⟩

end Greedy.Stair
