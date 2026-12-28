module

public import Conjectures.Windows.Lift

/-!
# Exactness of enlarged windows after moving the boundary

If the original rule works on two tails, discarding bounded initial segments
gives a valid large-window rule. Every old state reaches this smaller domain
by the same suffix. This handles the boundary without guessing new seeds.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Strip

variable {b H K m k r : ℕ} {S : Strip b} {x y : ℤ}

private theorem split_digit (hb : 2 ≤ b) {u : ℤ} (hu : |u| ≤ m) (hr : r < b) :
    ∃ i : ℤ, |i| ≤ m ∧ ∃ s : ℕ, s < b ∧ (r:ℤ)+u = b*i+s := by
  have hp : 0 < (b:ℤ) := by omega
  obtain ⟨lo,hi⟩ := abs_le.mp hu
  let i := ((r:ℤ)+u)/b
  let v := ((r:ℤ)+u)%b
  have hv : 0 ≤ v := Int.emod_nonneg _ (by omega)
  have hv' : v < b := Int.emod_lt_of_pos _ hp
  have eq : (r:ℤ)+u = b*i+v := by
    unfold i v
    rw [add_comm ((b:ℤ)*_),Int.emod_add_mul_ediv]
  refine ⟨i,?_,v.toNat,by omega,by omega⟩
  have big : (m:ℤ) ≤ (b:ℤ)*m := by nlinarith
  apply abs_le.mpr
  constructor
  · by_contra! bad
    have small := mul_le_mul_of_nonneg_left (show i ≤ -(m:ℤ)-1 by omega) hp.le
    linarith
  · by_contra! bad
    have high := mul_le_mul_of_nonneg_left (show (m:ℤ)+1 ≤ i by omega) hp.le
    linarith

/-- On a union of tails this simply cuts off m additional centers at each end. -/
def core (S : Strip b) (m : ℕ) : Strip b where
  hb := S.hb
  bit := S.bit
  dom x := ∀ i : ℤ, |i| ≤ m → S.dom (x+i)
  step x h r hr j hj := by
    obtain ⟨i,hi,s,hs,he⟩ := split_digit S.hb hj hr
    rw [show (b:ℤ)*x+r+j = (b:ℤ)*(x+i)+s by linarith]
    exact S.step _ (h i hi) _ hs

theorem core_dom (hx : (S.core m).dom x) : S.dom x := by
  simpa using hx 0 (by simp)

theorem inside_core (hx : S.dom x) (left : m ≤ r) (right : r+m < b^k) :
    (S.core m).dom (loc b k r x) := by
  intro j hj
  obtain ⟨lo,hi⟩ := abs_le.mp hj
  have t := inside hx (show ((r:ℤ)+j).toNat < b^k by omega)
  unfold loc at *
  rw [Int.toNat_of_nonneg (by omega),← add_assoc] at t
  exact t

/-- A valid local rule for H automatically gives a valid rule for H+m. -/
theorem Exact.enlarge (e : S.Exact H) (m : ℕ) : (S.core m).Exact (H+m) := by
  intro x y hx hy eq r hr j hj
  obtain ⟨lo,hi⟩ := abs_le.mp hj
  let v := max (-(H:ℤ)) (min (H:ℤ) j)
  have hv : |v| ≤ H := abs_le.mpr (by unfold v; omega)
  have hu : |j-v| ≤ m := abs_le.mpr (by unfold v; omega)
  obtain ⟨i,hi,s,hs,he⟩ := split_digit S.hb hu hr
  have same : S.Same H (x+i) (y+i) := by
    intro t ht
    have sum := (abs_add_le i t).trans (add_le_add hi ht)
    simpa only [add_assoc,core] using eq (i+t) (by omega)
  have child := e _ _ (hx i hi) (hy i hi) same s hs v hv
  have changeCenter (u : ℤ) : (b:ℤ)*(u+i)+s+v = b*u+r+j := by linarith
  rw [changeCenter,changeCenter] at child
  exact child

theorem Path.core (p : S.Path H x k y) (hx : (S.core m).dom x) (hy : (S.core m).dom y) :
    (S.core m).Path H x k y := ⟨hx,hy,p.2.2⟩

theorem Path.original (p : (S.core m).Path H x k y) : S.Path H x k y :=
  ⟨core_dom p.1,core_dom p.2.1,p.2.2⟩

theorem single_core (e : S.Exact H) (m : ℕ) : S.Single H ↔ (S.core m).Single (H+m) := by
  have big := room S.hb (H+m)
  have sm := room S.hb m
  constructor
  · rintro ⟨y,hy,g⟩
    have inner := inside_core hy (show m ≤ H+m by omega) (show H+m+m < b^(H+m+(H+m)) by omega)
    refine ⟨_,inner,?_⟩
    intro x hx
    obtain ⟨k,p⟩ := g x (core_dom hx)
    exact ⟨_,(p.lift e le_rfl big).core hx inner⟩
  · rintro ⟨y,hy,g⟩
    refine ⟨y,core_dom hy,?_⟩
    intro x hx
    have inner := inside_core hx le_rfl sm
    obtain ⟨k,p⟩ := g _ inner
    have step : S.Path H x (m+m) (loc b (m+m) m x) := path_loc H hx (by omega)
    exact ⟨_,step.concat e (p.original.proj (by omega))⟩

theorem mixing_core (e : S.Exact H) (m : ℕ) : S.Mixing H ↔ (S.core m).Mixing (H+m) := by
  have big := room S.hb (H+m)
  have sm := room S.hb m
  constructor
  · rintro ⟨k,y,hy,g⟩
    have inner := inside_core hy (show m ≤ H+m by omega) (show H+m+m < b^(H+m+(H+m)) by omega)
    refine ⟨k+(H+m+(H+m)),_,inner,?_⟩
    intro x hx
    exact ((g x (core_dom hx)).lift e le_rfl big).core hx inner
  · rintro ⟨k,y,hy,g⟩
    refine ⟨m+m+k,y,core_dom hy,?_⟩
    intro x hx
    have inner := inside_core hx le_rfl sm
    have step : S.Path H x (m+m) (loc b (m+m) m x) := path_loc H hx (by omega)
    exact step.concat e ((g _ inner).original.proj (by omega))

end Greedy.Strip
