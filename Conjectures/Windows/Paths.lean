module

public import Conjectures.Greedy.Model

/-!
# Reachable windows on one or both integer rays

A vertex is represented by an actual center, with equality of vertices
meaning equality of windows. The domain may contain negative centers,
as in the reflected union automaton of Thanh, Sections 4.2 and 5.1.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy

/-- The observed bits may be specified arbitrarily outside the domain of centers.
They are used when a window straddles the boundary. -/
structure Strip (b : ℕ) where
  hb : 2 ≤ b
  bit : ℤ → Prop
  dom : ℤ → Prop
  step : ∀ x, dom x → ∀ r : ℕ, r < b → dom ((b:ℤ)*x+r)

namespace Strip

variable {b : ℕ} (S : Strip b)

/-- Centers after reading a suffix of length k whose base-b value is r. -/
def loc (b k r : ℕ) (x : ℤ) : ℤ := (b:ℤ)^k * x + r

theorem loc_add (b k l r s : ℕ) (x : ℤ) :
    loc b (k+l) (b^l*r+s) x = loc b l s (loc b k r x) := by
  simp only [loc,pow_add,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  ring

theorem loc_digit (b k r : ℕ) (x : ℤ) :
    loc b (k+1) r x = (b:ℤ)*loc b k (r/b) x + ↑(r%b) := by
  have eq : (r:ℤ) = (b:ℤ)*(r/b : ℕ)+(r%b : ℕ) := by exact_mod_cast (Nat.div_add_mod r b).symm
  unfold loc
  rw [eq,pow_succ]
  ring

variable {S} {H K k l r : ℕ} {x y z : ℤ}

theorem inside (hx : S.dom x) (hr : r < b^k) : S.dom (loc b k r x) := by
  have hb : 0 < b := by have := S.hb; omega
  induction k generalizing r with
  | zero =>
    rw [pow_zero] at hr
    simpa [loc,show r = 0 by omega] using hx
  | succ k ih =>
    rw [pow_succ] at hr
    rw [loc_digit b k r x]
    exact S.step _ (ih ((Nat.div_lt_iff_lt_mul hb).mpr hr)) _ (Nat.mod_lt _ hb)

variable (S)

/-- Equality of radius-H windows, including the central bit. -/
def Same (H : ℕ) (x y : ℤ) : Prop :=
  ∀ j : ℤ, |j| ≤ H → (S.bit (x+j) ↔ S.bit (y+j))

/-- Determinism is required only on the observed domain of centers. -/
def Exact (H : ℕ) : Prop :=
  ∀ x y, S.dom x → S.dom y → S.Same H x y → ∀ r : ℕ, r < b →
    S.Same H ((b:ℤ)*x+r) ((b:ℤ)*y+r)

def Path (H : ℕ) (x : ℤ) (k : ℕ) (y : ℤ) : Prop :=
  S.dom x ∧ S.dom y ∧ ∃ r : ℕ, r < b^k ∧ S.Same H (loc b k r x) y

def Reach (H : ℕ) (x y : ℤ) : Prop := ∃ k, S.Path H x k y

/-- Membership of a terminal strongly connected component. -/
def Final (H : ℕ) (x : ℤ) : Prop :=
  S.dom x ∧ ∀ y, S.Reach H x y → S.Reach H y x

/-- The common divisors of the lengths of all return walks determine the period. -/
def DividesPeriod (H : ℕ) (x : ℤ) (d : ℕ) : Prop :=
  ∀ k, S.Path H x k x → d ∣ k

/-- A common reachable vertex characterizes a unique terminal class in a
nonempty finite transition graph. -/
def Single (H : ℕ) : Prop :=
  ∃ y, S.dom y ∧ ∀ x, S.dom x → S.Reach H x y

/-- At some fixed length every state can reach the same vertex. -/
def Mixing (H : ℕ) : Prop :=
  ∃ k y, S.dom y ∧ ∀ x, S.dom x → S.Path H x k y

variable {S}

theorem Same.refl (S : Strip b) (H : ℕ) (x : ℤ) : S.Same H x x := fun _ _ => Iff.rfl

theorem Same.trans (h : S.Same H x y) (g : S.Same H y z) : S.Same H x z :=
  fun _ hj => (h _ hj).trans (g _ hj)

theorem Same.restrict (h : S.Same K x y) (le : H ≤ K) : S.Same H x y :=
  fun j hj => h j (by omega)

theorem Exact.suffix (e : S.Exact H) (hx : S.dom x) (hy : S.dom y)
    (h : S.Same H x y) (hr : r < b^k) :
    S.Same H (loc b k r x) (loc b k r y) := by
  have hb : 0 < b := by have := S.hb; omega
  induction k generalizing r with
  | zero =>
    rw [pow_zero] at hr
    simpa [loc,show r = 0 by omega] using h
  | succ k ih =>
    rw [pow_succ] at hr
    have sm := (Nat.div_lt_iff_lt_mul hb).mpr hr
    rw [loc_digit b k r x, loc_digit b k r y]
    exact e _ _ (inside hx sm) (inside hy sm) (ih sm) _ (Nat.mod_lt _ hb)

theorem Path.proj (p : S.Path K x k y) (le : H ≤ K) : S.Path H x k y := by
  obtain ⟨hx,hy,r,hr,h⟩ := p
  exact ⟨hx,hy,r,hr,h.restrict le⟩

theorem Reach.proj (p : S.Reach K x y) (le : H ≤ K) : S.Reach H x y :=
  p.imp fun _ h => h.proj le

theorem concat_lt {s : ℕ} (hr : r < b^k) (hs : s < b^l) :
    b^l*r+s < b^(k+l) := by
  rw [pow_add,mul_comm (b^k)]
  have hi := Nat.mul_le_mul_left (b^l) (Nat.succ_le_of_lt hr)
  rw [Nat.mul_succ] at hi
  omega

theorem Path.concat (p : S.Path H x k y) (e : S.Exact H) (q : S.Path H y l z) :
    S.Path H x (k+l) z := by
  obtain ⟨hx,hy,r,hr,h⟩ := p
  obtain ⟨_,hz,s,hs,g⟩ := q
  refine ⟨hx,hz,_,concat_lt hr hs,?_⟩
  rw [loc_add]
  exact (e.suffix (inside hx hr) hy h hs).trans g

theorem Reach.trans (p : S.Reach H x y) (e : S.Exact H) (q : S.Reach H y z) :
    S.Reach H x z := by
  obtain ⟨k,p⟩ := p
  obtain ⟨l,q⟩ := q
  exact ⟨k+l,p.concat e q⟩

theorem path_loc (H : ℕ) (hx : S.dom x) (hr : r < b^k) :
    S.Path H x k (loc b k r x) := ⟨hx,inside hx hr,r,hr,Same.refl S H _⟩

end Strip
end Greedy
