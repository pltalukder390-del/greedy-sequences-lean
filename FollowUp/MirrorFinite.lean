module

public import FollowUp.MirrorPeriod

/-!
# Propagation of a bounded witness check across a periodic tail
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

/-- No rejected point needs a forward image of length more than g. -/
def ShortBlock (p g : ℤ) (A : ℤ → Prop) (x z : ℤ) :=
  A (x-p*(z-x)) ∨ ∃ u v, Edge A u v ∧ v+p*(v-u) = z ∧ v-u ≤ g

structure Local (p g : ℤ) (A : ℤ → Prop) (x y : ℤ) : Prop extends Edge A x y where
  bound : y-x ≤ g
  backFree : ¬ A (x-p*(y-x))
  frontFree : ¬ A (y+p*(y-x))
  fill : ∀ z, x < z → z < y → ShortBlock p g A x z

variable {p g x y z m b : ℤ} {A : ℤ → Prop}

theorem Local.step (s : Local p g A x y) : Step p A x y := by
  refine ⟨s.toEdge,s.backFree,s.frontFree,?_⟩
  intro z l r
  rcases s.fill _ l r with a|⟨u,v,e,h,_⟩
  · exact Or.inl a
  exact Or.inr ⟨u,v,e,h⟩

theorem Edge.shift (h : Edge A x y) (rep : Repeats A b m) (hx : b ≤ x) :
    Edge A (x+m) (y+m) := by
  have lt := h.lt
  refine ⟨(rep _ hx).mp h.left,(rep _ (show b ≤ y by omega)).mp h.right,by omega,?_⟩
  intro z l r a
  apply h.empty (z-m) (by omega) (by omega)
  exact (rep (z-m) (by omega)).mpr (by rwa [sub_add_cancel])

theorem Local.shift (hp : 0 < p) (s : Local p g A x y)
    (rep : Repeats A b m) (hx : b+(p+1)*g ≤ x) : Local p g A (x+m) (y+m) := by
  have lt := s.lt
  have bd := s.bound
  have pp := mul_pos hp (sub_pos.mpr lt)
  have full := mul_le_mul_of_nonneg_left bd hp.le
  rw [add_mul,one_mul] at hx
  refine ⟨s.toEdge.shift rep (by omega),by omega,?_,?_,?_⟩
  · rw [show x+m-p*(y+m-(x+m)) = x-p*(y-x)+m by ring]
    exact (rep _ (by omega : b ≤ x-p*(y-x))).not.mp s.backFree
  · rw [show y+m+p*(y+m-(x+m)) = y+p*(y-x)+m by ring]
    exact (rep _ (by omega : b ≤ y+p*(y-x))).not.mp s.frontFree
  intro z l r
  rcases s.fill (z-m) (by omega) (by omega) with a|⟨u,v,e,hit,hg⟩
  · left
    have := mul_le_mul_of_nonneg_left (show z-m-x ≤ g by omega) hp.le
    rw [show x+m-p*(z-(x+m)) = x-p*(z-m-x)+m by ring]
    exact (rep _ (by omega)).mp a
  have := mul_le_mul_of_nonneg_left hg hp.le
  refine Or.inr ⟨u+m,v+m,e.shift rep (by omega),?_,by omega⟩
  rw [show v+m-(u+m) = v-u by ring]
  omega

/-- One finite check suffices in the presence of a periodic tail. -/
theorem finite_valid (hp : 0 < p) (hm : 0 < m) (hg : 0 < g)
    (one : A 1) (positive : ∀ x, A x → 0 < x) (rep : Repeats A b m)
    (check : ∀ x, 0 < x → x ≤ b+(p+1)*g+m → A x → ∃ y, Local p g A x y) :
    Valid p A ∧ ∀ x, A x → ∃ y, Local p g A x y := by
  have all : ∀ x, A x → ∃ y, Local p g A x y := by
    suffices h : ∀ n : ℕ, ∀ x : ℤ, x ≤ n → A x → ∃ y, Local p g A x y by
      exact fun x => h x.toNat x (by omega)
    intro n
    induction n with
    | zero =>
      intro x hx ax
      have := positive _ ax
      omega
    | succ n ih =>
      intro x hx ax
      by_cases lo : x ≤ b+(p+1)*g+m
      · exact check x (positive _ ax) lo ax
      have pp := mul_pos (by omega : 0 < p+1) hg
      have lt : b ≤ x-m := by omega
      obtain ⟨y,s⟩ := ih (x-m) (by omega) ((rep _ lt).mpr (by rwa [sub_add_cancel]))
      refine ⟨y+m,?_⟩
      simpa only [sub_add_cancel] using s.shift hp rep (by omega)
  refine ⟨⟨one,positive,?_⟩,all⟩
  intro x ax
  obtain ⟨y,s⟩ := all _ ax
  exact ⟨_,s.step⟩

end Greedy.Mirror
