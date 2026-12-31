module

public import FollowUp.CenterTest

/-!
# Extending a hypothetical periodic tail to integer indices

The terms are centred at an omitted multiple C of a period. Index zero
is the first selected term after C. The translated tail has a unique
extension backwards with the same shift of indices and values.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral
open Several Centers

structure Extension (a : ℕ → ℤ) (b : ℤ → ℤ) where
  u : ℕ
  h : ℕ
  c : ℤ
  hp : 0 < h
  cp : 0 < c
  left : b (-1) < 0
  right : 0 < b 0
  later : ∀ j : ℕ, b j = a (u+j)-c
  shift : ∀ j : ℤ, b (j+h) = b j+c

variable {a : ℕ → ℤ} {b : ℤ → ℤ} {F G : Form}

theorem extend (h : Run F G a) (f : Rule F) (head : 0 < F.c 0)
    (fs : F.slope=2) (ev : Trap.Eventual (fun n => Occurs a n)) :
    ∃ b, Nonempty (Extension a b) := by
  obtain ⟨v⟩ := exists_frame h f head fs ev (show 0 < 1 by decide)
  have ph : 0 < v.h := by
    have p := v.shift v.u le_rfl
    have := v.pos
    by_contra! bad
    rw [show v.h=0 by omega,Nat.add_zero] at p
    omega
  let u := v.u+1
  let b (i : ℤ) := a (u+(i%v.h).toNat)-v.c+v.c*(i/v.h)
  have step (i : ℤ) : b (i+v.h) = b i+v.c := by
    unfold b
    rw [Int.add_emod_right,Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self (by omega)]
    ring
  have term (j : ℕ) : b j = a (u+j)-v.c := by
    have p := v.shift.iterate (show v.u ≤ u+j%v.h by unfold u; omega) (j/v.h)
    rw [Nat.add_assoc,Nat.mod_add_div] at p
    unfold b
    rw [← Int.natCast_emod,Int.toNat_natCast,← Int.natCast_ediv,p]
    ring
  refine ⟨b,⟨u,v.h,v.c,ph,v.pos,?_,?_,term,step⟩⟩
  · have eq := step (-1)
    rw [show -1+(v.h:ℤ)=↑(v.h-1:ℕ) by omega,term,
      show u+(v.h-1)=v.u+v.h by unfold u; omega,v.shift _ le_rfl] at eq
    have lo : a v.u < v.c := v.left
    omega
  have eq := term 0
  have hi : v.c < a u := v.right
  simpa using (show 0 < b ((0:ℕ):ℤ) by rw [eq,Nat.add_zero]; omega)

namespace Extension

variable (p : Extension a b)
include p

theorem move (j : ℤ) (k : ℕ) : b (j+p.h*(k:ℤ)) = b j + p.c*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc,p.shift,ih]
    ring

theorem long (z : ℤ) : ∃ k : ℕ, z ≤ p.c*k := by
  refine ⟨z.toNat,?_⟩
  have := mul_le_mul_of_nonneg_right (show 1 ≤ p.c by have := p.cp; omega)
    (Int.natCast_nonneg z.toNat)
  omega

theorem term (j : ℤ) (hj : 0 ≤ j) : b j = a (p.u+j.toNat)-p.c := by
  have v := p.later j.toNat
  rwa [Int.toNat_of_nonneg hj] at v

theorem large (x : ℤ) : ∃ k : ℕ, 0 ≤ x+p.h*(k:ℤ) := by
  refine ⟨(-x).toNat,?_⟩
  have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ p.h by have := p.hp; omega)
    (Int.natCast_nonneg (-x).toNat)
  omega

theorem up (h : Run F G a) : StrictMono b := by
  intro i j lt
  obtain ⟨k,hk⟩ := p.large i
  have v := h.inc (show p.u+(i+p.h*(k:ℤ)).toNat < p.u+(j+p.h*(k:ℤ)).toNat by omega)
  have l := p.term _ hk
  have r := p.term (j+p.h*(k:ℤ)) (by omega)
  rw [p.move] at l r
  omega

theorem gap (gaps : ∀ i, a (i+1)-a i ≤ 4) (i : ℤ) : b (i+1)-b i ≤ 4 := by
  obtain ⟨k,hk⟩ := p.large i
  have v := gaps (p.u+(i+p.h*(k:ℤ)).toNat)
  have l := p.term _ hk
  have r := p.term (i+1+p.h*(k:ℤ)) (by omega)
  rw [show p.u+(i+1+p.h*(k:ℤ)).toNat=p.u+(i+p.h*(k:ℤ)).toNat+1 by omega] at r
  rw [p.move] at l r
  omega

end Extension
end Greedy.Bilateral
