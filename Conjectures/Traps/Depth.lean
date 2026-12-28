module

public import Conjectures.Greedy.Automatic

/-!
# A shortest or last possible accepting depth is smaller than the state count

The variable X may represent a convenient infinite cover of a finite
system. Only equality of the depth languages uses a finite state key.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Trap

variable {X σ : Type} {R : X → ℕ → Prop} {key : X → σ} {x : X} {n k : ℕ}

structure DepthModel (key : X → σ) (R : X → ℕ → Prop) : Prop where
  same : ∀ x y, key x = key y → ∀ k, R x k ↔ R y k
  peel : ∀ x k, R x (k+1) → ∃ y, R y k ∧ ∀ j, R y j → R x (j+1)

def Extreme (R : X → ℕ → Prop) (last : Bool) (x : X) (n : ℕ) : Prop :=
  R x n ∧ ∀ j, R x j → if last then j ≤ n else n ≤ j

theorem Extreme.down {last : Bool} (e : Extreme R last x n) (h : DepthModel key R)
    (le : k ≤ n) : ∃ y, Extreme R last y k := by
  induction n generalizing x with
  | zero =>
    rw [show k = 0 by omega]
    exact ⟨x,e⟩
  | succ n ih =>
    by_cases eq : k = n+1
    · rw [eq]
      exact ⟨x,e⟩
    obtain ⟨y,ry,lift⟩ := h.peel x n e.1
    apply ih (x := y) _ (by omega)
    refine ⟨ry,fun j rj => ?_⟩
    have bnd := e.2 _ (lift j rj)
    cases last <;> simpa using bnd

theorem DepthModel.bound [Fintype σ] (h : DepthModel key R) {last : Bool}
    (e : Extreme R last x n) : n < Fintype.card σ := by
  choose y hy using fun i : Fin (n+1) => e.down h (Nat.le_of_lt_succ i.isLt)
  have inj : Function.Injective (fun i => key (y i)) := by
    intro i j eq
    have h₁ := (hy i).2 _ ((h.same _ _ eq _).mpr (hy j).1)
    have h₂ := (hy j).2 _ ((h.same _ _ eq _).mp (hy i).1)
    apply Fin.ext
    cases last <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h₁ h₂ <;> omega
  have card := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at card
  omega

theorem DepthModel.first [Fintype σ] (h : DepthModel key R) (e : ∃ n, R x n) :
    ∃ n < Fintype.card σ, R x n := by
  classical
  exact ⟨Nat.find e,h.bound (last := false) (x := x)
    ⟨Nat.find_spec e,fun _ hj => Nat.find_min' e hj⟩,Nat.find_spec e⟩

theorem DepthModel.last [Fintype σ] (h : DepthModel key R)
    (e : R x n) (limited : ∃ K, ∀ j ≥ K, ¬ R x j) : n < Fintype.card σ := by
  classical
  obtain ⟨K,cap⟩ := limited
  have hn : n ≤ K := le_of_not_gt fun lt => cap _ lt.le e
  let m := Nat.findGreatest (R x) K
  have big (j : ℕ) (r : R x j) : j ≤ m := by
    have le : j ≤ K := le_of_not_gt fun lt => cap _ lt.le r
    exact le_of_not_gt fun gt => Nat.findGreatest_is_greatest gt le r
  have ext : Extreme R true x m := ⟨Nat.findGreatest_spec hn e,big⟩
  exact (big _ e).trans_lt (h.bound ext)

variable {b : ℕ}

/-- A deterministic state map on numbers, including leading zeros. -/
structure Reads (b : ℕ) (key : ℕ → σ) (P : ℕ → Prop) : Prop where
  radix : 2 ≤ b
  step : ∀ n m, key n = key m → ∀ r < b, key (b*n+r) = key (b*m+r)
  out : ∀ n m, key n = key m → (P n ↔ P m)

variable {key : ℕ → σ} {P : ℕ → Prop}

theorem Reads.block (h : Reads b key P) {x y : ℕ} (e : key x = key y)
    {k r : ℕ} (hr : r < b^k) : key (b^k*x+r) = key (b^k*y+r) := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero] at hr
    simpa [show r = 0 by omega] using e
  | succ k ih =>
    have hb : 0 < b := by have := h.radix; omega
    rw [pow_succ] at hr
    have prev := ih ((Nat.div_lt_iff_lt_mul hb).mpr hr)
    have eq (z : ℕ) : b*(b^k*z+r/b)+r%b = b^(k+1)*z+r := by
      rw [mul_add,add_assoc,Nat.div_add_mod,pow_succ',mul_assoc]
    simpa only [eq] using h.step _ _ prev _ (Nat.mod_lt r hb)

theorem decompose {r : ℕ} (hb : 2 ≤ b) (hr : r < b^(k+1)) :
    ∃ i < b, ∃ s < b^k, ∀ z : ℕ, b^k*(b*z+i)+s = b^(k+1)*z+r := by
  have pos : 0 < b^k := pow_pos (by omega) _
  rw [pow_succ'] at hr
  refine ⟨r/b^k,(Nat.div_lt_iff_lt_mul pos).mpr hr,r%b^k,Nat.mod_lt _ pos,fun z => ?_⟩
  rw [mul_add,add_assoc,Nat.div_add_mod,pow_succ,mul_assoc]

theorem append_digit {r s : ℕ} (hr : r < b) (hs : s < b^k) :
    b^k*r+s < b^(k+1) ∧ ∀ z : ℕ, b^k*(b*z+r)+s = b^(k+1)*z+(b^k*r+s) := by
  have big := Nat.mul_le_mul_left (b^k) hr
  rw [Nat.mul_succ] at big
  rw [pow_succ]
  exact ⟨by omega,fun _ => by ring⟩

end Greedy.Trap
