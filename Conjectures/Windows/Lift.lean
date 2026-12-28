module

public import Conjectures.Windows.Paths

/-!
# Windows cannot split a final class

Use the same interior suffix on both sides of a projected equality.
All bits of a larger window now occur among descendants of the small
window. No mixing assumption or bound on the number of vertices is needed.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Strip
variable {b H K k l d r : ℕ} {S : Strip b} {x y : ℤ}

theorem Exact.interior (e : S.Exact H) (hx : S.dom x) (hy : S.dom y)
    (h : S.Same H x y) (left : K ≤ r) (right : r+K < b^l) :
    S.Same K (loc b l r x) (loc b l r y) := by
  intro j hj
  obtain ⟨lo,hi⟩ := abs_le.mp hj
  have bound : ((r:ℤ)+j).toNat < b^l := by omega
  have eq := e.suffix hx hy h bound 0 (by simp)
  have rewrite (u : ℤ) : loc b l ((r:ℤ)+j).toNat u + 0 = loc b l r u + j := by
    unfold loc
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  rwa [rewrite,rewrite] at eq

/-- The same suffix upgrades any path to any desired radius. -/
theorem Path.lift (p : S.Path H x k y) (e : S.Exact H) (left : K ≤ r)
    (right : r+K < b^l) : S.Path K x (k+l) (loc b l r y) := by
  obtain ⟨hx,hy,s,hs,h⟩ := p
  have hr : r < b^l := by omega
  refine ⟨hx,inside hy hr,_,concat_lt hs hr,?_⟩
  rw [loc_add]
  exact e.interior (inside hx hs) hy h left right

theorem room (hb : 2 ≤ b) (K : ℕ) : K+K < b^(K+K) :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb _)

/-- For a terminal class this is a surjection. Only the small rule
needs to be deterministic in this direction. -/
theorem Final.lift (f : S.Final H x) (e : S.Exact H) (le : H ≤ K)
    (left : K ≤ r) (right : r+K < b^l) :
    S.Final K (loc b l r x) ∧ S.Reach H x (loc b l r x) ∧ S.Reach H (loc b l r x) x := by
  have small : r < b^l := by omega
  have toChild : S.Reach H x (loc b l r x) := ⟨l,path_loc H f.1 small⟩
  refine ⟨⟨inside f.1 small,?_⟩,toChild,f.2 _ toChild⟩
  intro y p
  obtain ⟨k,hk⟩ := f.2 _ (toChild.trans e (p.proj le))
  exact ⟨_,hk.lift e left right⟩

theorem Final.proj (f : S.Final K x) (e : S.Exact H) (le : H ≤ K) :
    S.Final H x := by
  refine ⟨f.1,?_⟩
  rintro y ⟨k,p⟩
  have h := room S.hb K
  have ret := f.2 _ ⟨_,p.lift e le_rfl h⟩
  have step : S.Reach H y (loc b (K+K) K y) := ⟨_,path_loc H p.2.1 (by omega)⟩
  exact step.trans e (ret.proj le)

/-- Two terminal classes with the same image already coincide.
A path to any representative of the target class suffices. -/
theorem Final.reflect (fy : S.Final K y) (e : S.Exact H) (e' : S.Exact K)
    (p : S.Reach H x y) : S.Reach K x y := by
  obtain ⟨k,p⟩ := p
  have h := room S.hb K
  have step : S.Reach K y (loc b (K+K) K y) := ⟨_,path_loc K p.2.1 (by omega)⟩
  exact Reach.trans ⟨_,p.lift e le_rfl h⟩ e' (fy.2 _ step)

/-- The common divisors of all positive return lengths are unchanged.
Append a fixed excursion to the empty walk and to an arbitrary short-window
return. Both enlarged walks close, so their difference is divisible. -/
theorem Final.period (f : S.Final K x) (e : S.Exact H) (e' : S.Exact K) (le : H ≤ K) :
    S.DividesPeriod H x d ↔ S.DividesPeriod K x d := by
  refine ⟨fun h k p => h k (p.proj le),?_⟩
  intro h k p
  have width := room S.hb K
  have step : S.Path K x (K+K) (loc b (K+K) K x) := path_loc K f.1 (by omega)
  obtain ⟨j,q⟩ := f.2 _ ⟨_,step⟩
  have h₀ := h _ (step.concat e' q)
  have h₁ := h _ ((p.lift e le_rfl width).concat e' q)
  rw [Nat.add_assoc k] at h₁
  exact (Nat.dvd_add_iff_left h₀).mpr h₁

/-- Appendix A.2, question 5. A single terminal class stays single.
The same construction preserves a common path length when it exists. -/
theorem single_iff (e : S.Exact H) (le : H ≤ K) :
    S.Single H ↔ S.Single K := by
  constructor
  · have h := room S.hb K
    rintro ⟨y,hy,g⟩
    refine ⟨loc b (K+K) K y,inside hy (by omega),?_⟩
    intro x hx
    obtain ⟨k,p⟩ := g x hx
    exact ⟨_,p.lift e le_rfl h⟩
  · rintro ⟨y,hy,g⟩
    exact ⟨y,hy,fun x hx => (g x hx).proj le⟩

theorem mixing_iff (e : S.Exact H) (le : H ≤ K) :
    S.Mixing H ↔ S.Mixing K := by
  constructor
  · have h := room S.hb K
    rintro ⟨k,y,hy,g⟩
    exact ⟨k+(K+K),loc b (K+K) K y,inside hy (by omega),
      fun x hx => (g x hx).lift e le_rfl h⟩
  · rintro ⟨k,y,hy,g⟩
    exact ⟨k,y,hy,fun x hx => (g x hx).proj le⟩

end Greedy.Strip
