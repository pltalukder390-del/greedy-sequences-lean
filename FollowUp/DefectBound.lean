module

public import FollowUp.DefectClash

/-!
# Explicit bounds at critical density and on an open supercritical range
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

def margin (L : List Form) (M C B : ℤ) : ℤ :=
  M-C*B*((load M L:ℤ)-M)

def initial (L : List Form) (M C : ℤ) : ℤ :=
  C*(M*L.length-(load M L:ℤ))

def steps (L : List Form) (M C B : ℤ) : ℕ :=
  (initial L M C / margin L M C B).toNat+1

variable {F G : Form} {L : List Form} {B M C : ℤ}

theorem budget_iff (L : List Form) (M B C k : ℤ) :
    C*(allowance L M (k*B)-M*(k*B)) < M*k ↔
    initial L M C < margin L M C B*k := by
  unfold initial margin allowance
  constructor <;> intro h <;> linarith only [h]

theorem advance_bound {x y : ℤ} (p : 0 < y) : x < y*((((x/y).toNat+1 : ℕ):ℤ)) := by
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  have a := Int.emod_add_mul_ediv x y
  have r := Int.emod_lt_of_pos x p
  have b := mul_le_mul_of_nonneg_left (show x/y ≤ ((x/y).toNat:ℤ) by omega) p.le
  omega

theorem Clash.general (h : Clash F G B) (m : 0 < M) (c : Common (F::G::L) M)
    (f : F.slope ≤ C) (g : G.slope ≤ C) (room : 0 < margin (F::G::L) M C B) :
    Uniform (F::G::L) ((steps (F::G::L) M C B : ℤ)*B) := by
  apply h.bound m c f g
  rw [budget_iff]
  exact advance_bound room

theorem Clash.critical (h : Clash F G B) (c : Critical (F::G::L) M)
    (f : F.slope ≤ C) (g : G.slope ≤ C) :
    Uniform (F::G::L) ((C*((F::G::L).length-1:ℤ)+1)*B) := by
  have s := (c.rules F List.mem_cons_self).1.large
  have m := c.pos
  let k := C*((F::G::L).length-1:ℤ)+1
  have nn : 0 ≤ k := by
    have u : 0 ≤ ((F::G::L).length-1:ℤ) := by simp; omega
    unfold k
    exact add_nonneg (mul_nonneg (by omega) u) (by omega)
  change Uniform _ (k*B)
  rw [← Int.toNat_of_nonneg nn]
  apply h.bound c.pos c.rules f g
  rw [budget_iff,Int.toNat_of_nonneg nn]
  unfold initial margin k
  rw [c.total,Int.toNat_of_nonneg m.le]
  linarith only [m]

theorem Clash.greedy (h : Clash F G B) (m : 0 < M) (c : Common (F::G::L) M)
    (f : F.slope ≤ C) (g : G.slope ≤ C) (room : 0 < margin (F::G::L) M C B) :
    ∃! a, Generates {T | T ∈ F::G::L} a ∧
      ∀ i, a (i+1)-a i ≤ (steps (F::G::L) M C B : ℤ)*B := by
  have p := fun T t => (c T t).1
  have r := terms_valid p
  exact ⟨_,⟨r,(h.general m c f g room).gap p r⟩,fun _ t => t.1.unique r⟩

end Greedy.Defect
