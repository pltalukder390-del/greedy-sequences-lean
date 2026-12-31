module

public import FollowUp.ShapeStep

/-!
# Recovering an enlarged interval from tests on the next scale
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

variable {p : Shape} {a : ℕ → ℤ} {x y D l r i t : ℤ}

theorem Realizes.infer_one (h : Realizes p a) (px : 0<x+t) (py : 0<y+t)
    (il : t≤i) (ir : i≤t+p.d)
    (f : Clear p a (x+t) → Clear p a (y+t))
    (eq : ∀ j, t≤j → j≤t+p.d → j≠i → (Hole a (x+j) → Hole a (y+j)))
    (z : Hole a (y+i)) : Hole a (x+i) := by
  intro no
  have hi := p.dsmall
  have c : Clear p a (x+t) := by
    refine ⟨px,?_⟩
    rintro ⟨w,u,v,e⟩
    have ne : w-x ≠ i := fun bad => e (by rwa [show w=x+i by omega])
    have g := eq (w-x) (by omega) (by omega) ne (by rwa [show x+(w-x)=w by omega])
    rcases lt_or_gt_of_ne ne with q|q
    · have := h.far (by omega) (by omega) g z
      omega
    · have := h.far (by omega) (by omega) z g
      omega
  exact (f c).2 ⟨y+i,by omega,by omega,z⟩

theorem Realizes.infer_both (h : Realizes p a) (px : 0<x+t) (py : 0<y+t)
    (il : t≤i) (ir : i≤t+p.d)
    (f : Clear p a (x+t) ↔ Clear p a (y+t))
    (eq : ∀ j, t≤j → j≤t+p.d → j≠i → (Hole a (x+j) ↔ Hole a (y+j))) :
    Hole a (x+i) ↔ Hole a (y+i) :=
  ⟨h.infer_one py px il ir f.mpr (fun j u v e => (eq j u v e).mpr),
   h.infer_one px py il ir f.mp (fun j u v e => (eq j u v e).mp)⟩

theorem Realizes.extend (h : Realizes p a) (len : p.d ≤ D)
    (ll : l ≤ 0) (rr : D ≤ r) (px : 0<x+l) (py : 0<y+l)
    (base : Same a x y 0 D)
    (tests : ∀ t, l≤t → t+p.d<r → (Clear p a (x+t) ↔ Clear p a (y+t))) :
    Same a x y l r := by
  have d := p.dpos
  have step (k : ℕ) : Same a x y (max l (-k)) (min r (D+k)) := by
    induction k with
    | zero =>
      simpa [max_eq_right ll,min_eq_right rr] using base
    | succ k ih =>
      intro i b c
      by_cases low : i < -(k:ℤ)
      · apply h.infer_both (t:=i) (by omega) (by omega) le_rfl (by omega)
          (tests i (by omega) (by omega))
        intro j u v e
        exact ih _ (by omega) (by omega)
      by_cases high : D+k ≤ i
      · apply h.infer_both (t:=i-p.d) (by omega) (by omega) (by omega) (by omega)
          (tests _ (by omega) (by omega))
        intro j u v e
        exact ih _ (by omega) (by omega)
      exact ih _ (by omega) (by omega)
  let k := (r-l).toNat
  have u : max l (-(k:ℤ)) = l := by unfold k; omega
  have v : min r (D+k) = r := by unfold k; omega
  simpa only [u,v] using step k

theorem Realizes.enlarge (h : Realizes p a) (len : p.d ≤ D)
    (ll : l ≤ 0) (rr : D ≤ r) (px : 0<x+l) (py : 0<y+l)
    (base : Same a x y 0 D) {m n : ℤ}
    (far : Same a (p.s*x) (p.s*y) m n)
    (lo : m≤p.s*l+p.v*p.d) (hi : p.s*(r-p.d-1)+p.v*p.d<n) :
    Same a x y l r := by
  apply h.extend len ll rr px py base
  intro t u v
  rw [← h.clean_test (by omega : 0<x+t),← h.clean_test (by omega : 0<y+t),
    mul_add,mul_add p.s y,add_assoc,add_assoc]
  have s : 0≤p.s := by have := p.base; omega
  have g := mul_le_mul_of_nonneg_left u s
  have j := mul_le_mul_of_nonneg_left (show t ≤ r-p.d-1 by omega) s
  exact far _ (by omega) (by omega)

end Greedy.Lag.Below
