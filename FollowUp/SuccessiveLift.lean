module

public import FollowUp.SuccessiveSums

/-!
# Periodic extension without a preferred centre

The index shift of a tail determines a periodic extension to negative
indices. The new origin need not be an omitted integer.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Successive
open Several Finset

structure Lift (a : ℕ → ℤ) (b : ℤ → ℤ) where
  u : ℕ
  H : ℕ
  P : ℤ
  terms : 0 < H
  pos : 0 < P
  same : ∀ i : ℕ, b i = a (u+i)
  step : ∀ k : ℤ, b (k+H)=b k+P

variable {a : ℕ → ℤ} {b : ℤ → ℤ} {r : ℕ} {i k x : ℤ}

theorem lift_tail {F G : Form} (h : Run F G a) (ev : Trap.Eventual (fun n => Occurs a n)) :
    ∃ b, Nonempty (Lift a b) := by
  obtain ⟨u,H,P,hh,hp,shift⟩ := Centers.term_period h ev
  let b (i : ℤ) := a (u+(i%H).toNat)+P*(i/H)
  refine ⟨b,⟨u,H,P,hh,hp,?_,?_⟩⟩
  · intro i
    have v := shift.iterate (show u ≤ u+i%H by omega) (i/H)
    rw [Nat.add_assoc,Nat.mod_add_div] at v
    unfold b
    rw [← Int.natCast_emod,Int.toNat_natCast,← Int.natCast_ediv,v]
  intro i
  unfold b
  rw [Int.add_emod_right,Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self (by omega)]
  ring

namespace Lift

variable (p : Lift a b)
include p

theorem move (k : ℤ) (n : ℕ) : b (k+p.H*(n:ℤ))=b k+p.P*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc,p.step,ih]
    ring

theorem shift_window (r : ℕ) (i : ℤ) (n : ℕ) :
    win r b (i+p.H*(n:ℤ)) = win r b i + r*(p.P*n) := by
  unfold win
  simp_rw [add_right_comm i (p.H*(n:ℤ)),p.move]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]

theorem later (hi : 0 ≤ i) : b i=a (p.u+i.toNat) := by
  simpa [Int.toNat_of_nonneg hi] using p.same i.toNat

theorem distance (k : ℤ) : ∃ n : ℕ, 0 ≤ k+p.H*(n:ℤ) := by
  refine ⟨(-k).toNat,?_⟩
  have := mul_le_mul_of_nonneg_right (show 1 ≤ (p.H:ℤ) by have := p.terms; omega)
    (Int.natCast_nonneg (-k).toNat)
  omega

theorem inc (u : StrictMono a) : StrictMono b := by
  intro i j lt
  obtain ⟨n,hi⟩ := p.distance i
  have v := u (show p.u+(i+p.H*(n:ℤ)).toNat < p.u+(j+p.H*(n:ℤ)).toNat by omega)
  have l := p.later hi
  have t := p.later (show 0 ≤ j+p.H*(n:ℤ) by omega)
  rw [p.move] at l t
  omega

theorem value (hr : 0 < r) (hi : 0 ≤ i) :
    win r b i=(consecutive r).value a (p.u+i.toNat) := by
  rw [eval hr,win]
  refine sum_congr rfl ?_
  intro j _
  rw [p.later (by omega),show p.u+(i+(j:ℤ)).toNat=p.u+i.toNat+j by omega]

theorem excludes (hr : 0 < r) (no : ∀ t u, (consecutive r).value a t ≠ a u)
    (k i : ℤ) : win r b k ≠ b i := by
  intro eq
  obtain ⟨n,hk⟩ := p.distance (min k i)
  have rise := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ r by omega) (Int.natCast_nonneg n)
  have hi : 0 ≤ i+p.H*(↑(r*n:ℕ):ℤ) := by
    rw [Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left (show (n:ℤ) ≤ r*(n:ℤ) by omega)
      (Int.natCast_nonneg p.H)
    omega
  have v := p.value hr (show 0 ≤ k+p.H*(n:ℤ) by omega)
  rw [p.shift_window,eq] at v
  apply no (p.u+(k+p.H*(n:ℤ)).toNat) (p.u+(i+p.H*(↑(r*n:ℕ):ℤ)).toNat)
  rw [← v,← p.later hi,p.move,Nat.cast_mul]
  ring

theorem pulls (hr : 2 ≤ r) (inc : StrictMono a) (n : ℕ)
    (hi : (consecutive r).value a p.u < x+r*(p.P*n))
    (out : Output (consecutive r) a (x+r*(p.P*n))) : Generated r b x := by
  obtain ⟨k,eq⟩ := out
  have late := ((is_rule hr).ordered inc).lt_iff_lt.mp (hi.trans_eq eq.symm)
  let t : ℤ := k-p.u
  have v := p.value (show 0 < r by omega) (show 0 ≤ t by unfold t; omega)
  rw [show p.u+t.toNat=k by unfold t; omega,eq] at v
  refine ⟨t-p.H*n,?_⟩
  have q := p.shift_window r (t-p.H*n) n
  rw [sub_add_cancel,v] at q
  exact add_right_cancel q.symm

end Lift
end Greedy.Successive
